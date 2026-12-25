import re,os,sys
root='D:/mathwork/mine_graph/fc/FormalConjectures'
for d in sys.argv[1:]:
  for r,_,fs in os.walk(root+'/'+d):
    for f in sorted(fs):
      p=r+'/'+f;t=open(p,encoding='utf8').read()
      t2=t
      if 'category research open' not in t: continue
      print('#####',os.path.relpath(p,root))
      # blocks: docstring + attr + decl
      for m in re.finditer(r'(/--(?:(?!-/).)*-/\s*)?((?:open [^\n]*in\s*)?@\[[^\]]*category research open[^\]]*\]\s*)(.*?)(?=\n\n|\n/--|\Z)',t,re.S):
        print((m.group(1) or '').strip());print(m.group(3).strip());print('--')
