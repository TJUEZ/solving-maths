import json, sys, time, gzip, urllib.request, urllib.parse, os
ids = [l.strip() for l in open('ids.txt') if l.strip()]
base = 'https://api.stackexchange.com/2.3'
def get(path, params):
    params = dict(params); params['site'] = 'mathoverflow'
    url = base + path + '?' + urllib.parse.urlencode(params)
    for attempt in range(5):
        try:
            req = urllib.request.Request(url, headers={'Accept-Encoding': 'gzip'})
            with urllib.request.urlopen(req, timeout=60) as r:
                data = r.read()
                try: data = gzip.decompress(data)
                except Exception: pass
                j = json.loads(data)
                if 'backoff' in j: time.sleep(j['backoff'])
                return j
        except Exception as e:
            print('retry', e, file=sys.stderr); time.sleep(3)
    raise SystemExit('failed ' + url)
def allpages(path, params):
    items = []; page = 1
    while True:
        p = dict(params); p['page'] = page; p['pagesize'] = 100
        j = get(path, p)
        items += j.get('items', [])
        print(path[:60], page, len(items), 'quota', j.get('quota_remaining'), file=sys.stderr)
        if not j.get('has_more'): break
        page += 1; time.sleep(0.5)
    return items
out = {}
chunks = [ids[i:i+30] for i in range(0, len(ids), 30)]
qs, ans, qc, ac = [], [], [], []
for ch in chunks:
    s = ';'.join(ch)
    qs += allpages('/questions/' + s, {'filter': 'withbody'})
    ans += allpages('/questions/' + s + '/answers', {'filter': 'withbody'})
    qc += allpages('/questions/' + s + '/comments', {'filter': 'withbody'})
aids = [str(a['answer_id']) for a in ans]
for i in range(0, len(aids), 90):
    ac += allpages('/answers/' + ';'.join(aids[i:i+90]) + '/comments', {'filter': 'withbody'})
json.dump({'questions': qs, 'answers': ans, 'qcomments': qc, 'acomments': ac}, open('data/mo_all.json', 'w'))
print(len(qs), len(ans), len(qc), len(ac))
