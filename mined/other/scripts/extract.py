import os,re,sys,json
root=sys.argv[1]
out=[]
for dp,dn,fn in os.walk(root):
    if 'ErdosProblems' in dp: continue
    for f in fn:
        if not f.endswith('.lean'): continue
        p=os.path.join(dp,f); s=open(p,encoding='utf8').read()
        for m in re.finditer(r'@\[category research solved[^\]]*\]', s):
            # find declaration following
            rest=s[m.end():].lstrip("\n")
            # body until next blank line followed by non-indented or next @[ / theorem / end of file
            nxt=re.search(r'\n(?=(/--|@\[|def |end |namespace |section |open |variable |noncomputable |abbrev |structure |instance |-- ))', rest)
            block=rest[:nxt.start()] if nxt else rest
            name=re.search(r'(theorem|lemma)\s+(\S+)',block)
            has_sorry='sorry' in block
            out.append(dict(file=os.path.relpath(p,root),name=name.group(2) if name else '?',sorry=has_sorry,attr=m.group(0),block=block.strip()[:1500]))
json.dump(out,open(sys.argv[2],'w'),indent=1)
print(len(out), sum(o['sorry'] for o in out))
