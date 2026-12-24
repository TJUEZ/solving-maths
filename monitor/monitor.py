"""Daily monitor: what changed on the problem boards, and which targets nobody has formalized yet.

Reads public pages only; writes monitor/state.json, monitor/candidates.md and (on change) monitor/log.md.
Usage: python monitor/monitor.py
"""
import concurrent.futures as cf
import datetime
import json
import pathlib
import re
import urllib.error
import urllib.request

HERE = pathlib.Path(__file__).parent
STATE, LOG, CAND = HERE / "state.json", HERE / "log.md", HERE / "candidates.md"
SOURCES = {
    "erdos": "https://cdn.jsdelivr.net/gh/teorth/erdosproblems@main/data/problems.yaml",
    "brainchain": "https://usebrainchain.com/problems.json",
    "plby": "https://cdn.jsdelivr.net/gh/plby/lean-proofs@main/data/sources.yaml",
}


def get(url):
    req = urllib.request.Request(url, headers={"User-Agent": "math-monitor"})
    with urllib.request.urlopen(req, timeout=40) as r:
        return r.read().decode("utf-8")


def fetch_all():
    ok, failed = {}, {}
    with cf.ThreadPoolExecutor(6) as ex:
        jobs = {ex.submit(get, u): k for k, u in SOURCES.items()}
        for j in cf.as_completed(jobs):
            try:
                ok[jobs[j]] = j.result()
            except Exception as e:  # reported below, never silently treated as "no change"
                failed[jobs[j]] = repr(e)
    return ok, failed


def parse_erdos(text):
    out = {}
    for block in re.split(r"\n(?=- number)", text):
        num = re.search(r'number: "?(\w+)', block)
        state = re.search(r'\n  status:\s*\n\s*state: "?([^"\n]+)', block)
        tags = re.search(r"tags: \[([^\]]*)\]", block)
        if num and state:
            out[num[1]] = {"state": state[1], "tags": tags[1].replace('"', "") if tags else ""}
    return out


def plby_file(n):
    """True if plby/lean-proofs has a sorry-free file for problem n that its index does not list."""
    try:
        text = get("https://cdn.jsdelivr.net/gh/plby/lean-proofs@main/"
                   f"src/latest/ErdosProblems/Erdos{n}.lean")
    except urllib.error.HTTPError as e:
        if e.code == 404:
            return False
        raise
    return not re.search(r"\bsorry\b", text)


def search_upstream(n):
    """Open upstream issues/PRs whose title names Erdős problem n."""
    d = json.loads(get("https://api.github.com/search/issues?per_page=100&q="
                       f"repo:google-deepmind/formal-conjectures+is:open+{n}+in:title"))
    hits = [i["number"] for i in d["items"]
            if re.search(r"erd[oő]s", i["title"], re.I) and re.search(rf"(?<!\d){n}(?!\d)", re.sub(r"(?i)lean ?4", "", i["title"]))]
    if not hits and (d.get("incomplete_results") or d["total_count"] > 100):
        raise RuntimeError("incomplete search results")
    return hits


def main():
    ok, failed = fetch_all()
    old = json.loads(STATE.read_text("utf-8")) if STATE.exists() else {}
    new = dict(old)
    changes = []

    if "erdos" in ok:
        cur = parse_erdos(ok["erdos"])
        if len(cur) < 1000:
            failed["erdos"] = f"only {len(cur)} problems parsed"
        else:
            prev = old.get("erdos", {})
            if prev:
                changes += [f"Erdős #{n}: {prev.get(n, {}).get('state', 'new')} → {v['state']}"
                            for n, v in cur.items() if prev.get(n, {}).get("state") != v["state"]]
            new["erdos"] = cur
    if "brainchain" in ok:
        d = json.loads(ok["brainchain"])
        cur = {x["problem"]: bool(x["claim"]) for x in d["problems"] + d["lean"]}
        prev = old.get("brainchain", {})
        if prev:
            changes += [f"BrainChain {k}: {'claimed' if c else 'new/open'}"
                        for k, c in cur.items() if prev.get(k) != c]
        new["brainchain"] = cur
    if "plby" in ok:
        # Registered proofs only: a file in the tree is not necessarily a finished proof.
        nums = set(re.findall(r"^- key: ErdosProblems\.Erdos0*(\d+)", ok["plby"], re.M))
        if len(nums) < 300:
            failed["plby"] = f"only {len(nums)} problem numbers found"
        else:
            new["plby"] = sorted(nums, key=int)

    today = datetime.date.today().isoformat()
    solved = {n: v for n, v in new.get("erdos", {}).items()
              if v["state"] in ("proved", "disproved", "solved")}
    rest = sorted(set(solved) - set(new.get("plby", [])), key=int)
    claims = new.setdefault("upstream", {})
    with cf.ThreadPoolExecutor(6) as ex:
        jobs = {n: ex.submit(plby_file, n) for n in rest}
    unlisted = set()
    for n, j in jobs.items():
        if j.exception() is None and j.result():
            unlisted.add(n)
        elif j.exception() is not None and not claims.get(n):
            failed[f"plby file {n}"] = repr(j.exception())
    rest = [n for n in rest if n not in unlisted]
    # GitHub search allows 10 anonymous requests a minute. Look up every unclaimed number, and
    # re-check a rotating few of the claimed ones in case their issue/PR was closed.
    unclaimed = [n for n in rest if not claims.get(n)]
    known = [n for n in rest if claims.get(n)]
    k = datetime.date.today().toordinal() * 3 % max(len(known), 1)
    lookup = unclaimed[:7] + (known[k:] + known[:k])[:2]
    if len(unclaimed) > 7:
        failed["search"] = f"{len(unclaimed) - 7} unclaimed numbers not searched this run; run again"
    for n in lookup:
        try:
            claims[n] = search_upstream(n)
        except Exception as e:
            failed[f"search {n}"] = repr(e)
    free = {n: solved[n] for n in rest if not claims.get(n)}
    if not failed:
        lines = [f"# 已解决、但未找到 Lean 证明的 Erdős 问题({today})", "",
                 f"数据库标为已解决且无 Lean 证明:{len(solved)};其中在 plby/lean-proofs 或 "
                 f"formal-conjectures 的 open issue/PR 中已有人涉及:{len(solved) - len(free)};"
                 f"剩余候选:{len(free)}。", "",
                 "自动查重只看标题和文件名,动手前仍须人工搜索确认。", "",
                 "| # | 状态 | 领域 |", "|---|---|---|"]
        lines += [f"| [{n}](https://www.erdosproblems.com/{n}) | {v['state']} | {v['tags']} |"
                  for n, v in sorted(free.items(), key=lambda x: int(x[0]))]
        CAND.write_text("\n".join(lines) + "\n", "utf-8", newline="\n")
    STATE.write_text(json.dumps(new, ensure_ascii=False, indent=0, sort_keys=True), "utf-8", newline="\n")
    if changes or failed:
        with LOG.open("a", encoding="utf-8", newline="\n") as f:
            f.write(f"\n## {today}\n\n" + "".join(f"- {c}\n" for c in changes)
                    + "".join(f"- 抓取失败 {k}: {e}\n" for k, e in sorted(failed.items())))
    print(f"changes={len(changes)} failed={failed} solved={len(solved)} candidates={len(free)}")
    print("\n".join(changes[:40]))
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
