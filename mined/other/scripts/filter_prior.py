import json,glob,re,urllib.request,urllib.parse,os,time,sys
from concurrent.futures import ThreadPoolExecutor
sys.stdout.reconfigure(encoding='utf8')
"""Drop candidates of crosscheck_oma.py that Palomar or lean-aportes already has; list open PRs touching the rest.
usage: python -I filter_prior.py DIR   (DIR/free.json, DIR/prs/*.jsonl with n,t,b, DIR/la/ = lean-aportes)
"""
B=sys.argv[1].rstrip('/')+'/'
free=json.load(open(B+'free.json',encoding='utf8'))
prs=[json.loads(l) for f in glob.glob(B+'prs/*.jsonl') for l in open(f,encoding='utf8') if l.strip()]
prt=[(p['n'],p['t'],(p['t'] or '')+' '+(p['b'] or '')) for p in prs]
la=''.join(open(f,encoding='utf8',errors='ignore').read() for f in glob.glob(B+'la/**/*.lean',recursive=True))
ns=sorted({o['name'].split('.')[0] if not o['name'].startswith(('Arxiv','Kourovka','WrittenOnTheWallII')) else '.'.join(o['name'].split('.')[:-1])[-60:] for o in free})
def q(s):
    for t in range(4):
        try:
            d=json.load(urllib.request.urlopen(urllib.request.Request('https://data.palomar-registry.org/api/v1/results?'+urllib.parse.urlencode({'q':s}),headers={'User-Agent':'curl/8.0'}),timeout=20))
            return s,[(e['id'],e.get('formalization',{}).get('theorem_names',[])) for e in d['entries']]
        except Exception as e: time.sleep(1.5)
    return s,None
pal={};fail=[]
names=set()
with ThreadPoolExecutor(6) as ex:
    for s,r in ex.map(q,ns):
        if r is None: fail.append(s)
        else:
            for i,t in r:
                for x in t: names.add(x)
print('ns',len(ns),'fail',fail,'palomar names',len(names))
left=[]
for o in free:
    n=o['name'].replace('«','').replace('»','')
    if n in {x.replace('«','').replace('»','') for x in names}: continue
    if n.split('.',1)[-1] in la: continue
    f=os.path.basename(o['file'])[:-5]
    suf=n.split('.variants.')[-1]
    key=f if not f.isdigit() else None
    hit=[(a,t) for a,t,b in prt if n in b or ((f in b if key else re.search(r'(?i)(erdos|erdős|problem|green)\D{0,14}\b%s\b'%f,t or '')))]
    left.append((o,hit))
json.dump([dict(o,hits=h) for o,h in left],open(B+'left.json','w',encoding='utf8'),ensure_ascii=False,indent=1)
print(len(left))
for o,h in left: print(o['file'].replace('ErdosProblems','E').replace('Wikipedia','W'),o['name'].split('.',1)[-1][:60],[a for a,_ in h][:4])
