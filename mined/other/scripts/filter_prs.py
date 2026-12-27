"""Drop statements that Palomar or an upstream PR already covers (matched by name only).

usage: python -I filter_prs.py DIR PALOMAR.jsonl
DIR/free.json, DIR/fc/: from crosscheck_oma.py;  PALOMAR.jsonl: from palomar_dump.py
DIR/prb/*.jsonl: one line [number, state, title, body] per upstream PR (newest 4500, 100 per API page)
Writes DIR/clean.json. This is a hint, not a prior-work check: most survivors are still taken elsewhere.
"""
import json,glob,re,sys
sys.stdout.reconfigure(encoding='utf8')
b=sys.argv[1].rstrip('/')+'/'
free=json.load(open(b+'free.json',encoding='utf8'))
prs=[json.loads(l) for f in glob.glob(b+'prb/*.jsonl') for l in open(f)]
pal=set()
for l in open(sys.argv[2],encoding='utf8'):
    for n in json.loads(l)['names'] or []: pal.add(n.replace('«','').replace('»',''))
left=[]
for o in free:
    full=o['name'].replace('«','').replace('»','').replace('.{u}','')
    leaf='.'.join(full.split('.')[1:]) or full
    if full in pal or any(full.endswith(p) or p.endswith('.'+leaf) for p in pal if len(p)>8 and p.split('.')[-1]==full.split('.')[-1] and ('_' in p) and leaf.split('.')[0] in p): continue
    last=leaf.split('.')[-1]; num=re.match(r'Erdos(\d+)',full)
    stem=o['file'][:-5]
    hit=[]
    for n,s,t,bd in prs:
        x=t+' '+bd
        if leaf in x or full in x or ((stem in t or (num and re.search(r'\b%s\b'%num[1],t))) and re.search(r'\b(link|prove|proof)',t) and (last in x or leaf==last)):
            if re.match(r'(feat.*(add|formaliz|formalis|state)\b)',t) and not re.search('link|prove',t): continue
            hit.append(f'{n}:{t[:70]}')
    if hit: o['hit']=hit
    left.append(o)
clean=[o for o in left if 'hit' not in o]
print(len(free),'free;',len(left),'not palomar;',len(clean),'no PR')
json.dump(clean,open(b+'clean.json','w',encoding='utf8'),ensure_ascii=False,indent=1)
print(' | '.join(o['name'].replace('variants','v') for o in clean))
