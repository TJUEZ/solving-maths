import re,glob,os
out=[];n=0
for f in sorted(glob.glob('OEIS/*.lean'),key=lambda s:(len(s),s)):
    t=open(f,encoding='utf8').read()
    if 'research open' not in t: continue
    t=re.sub(r'/-\s*Copyright.*?-/','',t,count=1,flags=re.S)
    # split in blocks
    blocks=re.split(r'\n\s*\n',t)
    # merge docstrings: simple block concat for unclosed comments
    m=[];cur=''
    for b in blocks:
        cur=cur+('\n' if cur else '')+b
        if cur.count('/-')<=cur.count('-/'): m.append(cur);cur=''
    if cur:m.append(cur)
    keep=[]
    for b in m:
        if re.search(r'category (test|API|textbook|research solved|research formally)',b): continue
        if b.strip().startswith(('import','public import','end ','module')) : continue
        b=re.sub(r'^\s*\*?References?:?\*?.*$','',b,flags=re.M)
        b=re.sub(r'^\s*[-*] \[A\d+\]\(.*$','',b,flags=re.M)
        b=re.sub(r'@\[category research open, AMS ([^\]]*)\]',r'@OPEN',b)
        b=re.sub(r'^\s*(open|namespace|end|section|noncomputable section|public section|@\[expose\].*)( .*)?$','',b,flags=re.M)
        b=re.sub(r'https?://\S+','',b)
        b=re.sub(r'\n\s*\n+','\n',b).strip()
        if b:keep.append(b)
    n+=1
    out.append('##'+os.path.basename(f)[:-5]+'\n'+'\n'.join(keep))
s='\n'.join(out);open('all.txt','w',encoding='utf8').write(s);print(n,len(s))
