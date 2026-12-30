import json, html, re, os
d = json.load(open('data/mo_all.json'))
def strip(s):
    s = re.sub(r'<pre><code>', '\n', s); s = re.sub(r'</code></pre>', '\n', s)
    s = re.sub(r'<br\s*/?>', '\n', s); s = re.sub(r'</p>', '\n', s)
    s = re.sub(r'<li>', '\n * ', s)
    s = re.sub(r'<a href="([^"]*)"[^>]*>', r'[\1] ', s)
    s = re.sub(r'<[^>]+>', '', s)
    return html.unescape(s).strip()
qs = {str(q['question_id']): q for q in d['questions']}
ans = {}
for a in d['answers']: ans.setdefault(str(a['question_id']), []).append(a)
qc = {}
for c in d['qcomments']: qc.setdefault(str(c['post_id']), []).append(c)
ac = {}
for c in d['acomments']: ac.setdefault(str(c['post_id']), []).append(c)
summary = []
for qid, q in qs.items():
    lines = []
    lines.append(f"Q {qid}: {html.unescape(q['title'])}")
    lines.append(f"score {q['score']} answers {q['answer_count']} accepted {q.get('accepted_answer_id')} closed {q.get('closed_reason')} created {q['creation_date']} tags {q['tags']}")
    lines.append(strip(q['body']))
    lines.append('---- question comments')
    for c in sorted(qc.get(qid, []), key=lambda c: c['creation_date']):
        lines.append(f"[{c['score']}] {c.get('owner',{}).get('display_name')}: {strip(c['body'])}")
    for a in sorted(ans.get(qid, []), key=lambda a: -a['score']):
        lines.append(f"==== ANSWER {a['answer_id']} score {a['score']} accepted {a['is_accepted']} by {a.get('owner',{}).get('display_name')}")
        lines.append(strip(a['body']))
        for c in sorted(ac.get(str(a['answer_id']), []), key=lambda c: c['creation_date']):
            lines.append(f"  [{c['score']}] {c.get('owner',{}).get('display_name')}: {strip(c['body'])}")
    open(f'data/{qid}.txt', 'w', encoding='utf-8').write('\n'.join(lines))
    summary.append((qid, q['answer_count'], q.get('accepted_answer_id') is not None, len(qc.get(qid, [])), html.unescape(q['title'])[:80]))
for s in sorted(summary, key=lambda s: int(s[0])): print(*s, sep=' | ')
