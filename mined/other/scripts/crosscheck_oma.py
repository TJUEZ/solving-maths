"""List upstream statements that are solved, still `sorry`, unlinked, and absent from open-math-agents.

usage: python -I crosscheck_oma.py DIR
DIR/fc/<repo>/ = unpacked google-deepmind/formal-conjectures tarball
DIR/proofs.json = `gh api repos/lefttosolve2/open-math-agents/git/trees/<sha of proofs/>`
GitHub truncates that tree at 100,000 files: on 2026-12-28 everything after oeis-a246452 was missing (opg-*, wp-*).
Absence is only a hint: search other repositories, their reductions/ folder, PRs and Palomar too.
"""
import os,re,sys,json
sys.stdout.reconfigure(encoding='utf8')
base=sys.argv[1]
root=[os.path.join(base,'fc',d) for d in os.listdir(base+'/fc')][0]+'/FormalConjectures'
_t=json.load(open(base+'/proofs.json'))
if _t.get('truncated'): print('WARNING: proofs.json is truncated after',_t['tree'][-1]['path'],file=sys.stderr)
proofs={t['path'][:-5] for t in _t['tree'] if t['path'].endswith('.lean')}
out=[]
for dp,_,fn in os.walk(root):
    for f in fn:
        if not f.endswith('.lean'): continue
        p=os.path.join(dp,f); s=open(p,encoding='utf8').read()
        for m in re.finditer(r'@\[category research solved[^\]]*\]',s):
            rest=s[m.end():].lstrip()
            nx=re.search(r'\n(?=(/--|@\[|def |end |namespace |section |open |theorem |lemma |/-! ))',rest)
            b=rest[:nx.start()] if nx else rest
            n=re.search(r'(?:theorem|lemma)\s+(\S+)',b)
            if not n or 'sorry' not in b or 'formal_proof' in m.group(0): continue
            n=n.group(1)
            ns=[]
            for t in re.finditer(r'(?m)^(namespace|end) +(\S+)',s[:m.start()]):
                if t[1]=='namespace': ns.append(t[2])
                elif ns and ns[-1]==t[2]: ns.pop()
            full='.'.join(ns+[n])
            k=s.rfind('/--',0,m.start())
            out.append(dict(file=os.path.relpath(p,root).replace('\\','/'),name=full,taken=full.replace('«','').replace('»','') in proofs,doc=s[k:m.start()].strip(),stmt=b.strip()))
free=[o for o in out if not o['taken']]
json.dump(free,open(base+'/free.json','w',encoding='utf8'),indent=1,ensure_ascii=False)
print(len(out),'unlinked;',len(free),'also not in open-math-agents')
from collections import Counter
print(Counter(o['file'].split('/')[0] for o in free))
for o in sorted(free,key=lambda o:len(o['stmt'])): print(o['file'],o['name'],len(o['stmt']))
