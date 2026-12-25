import re,os,subprocess,json,time
root='D:/mathwork/mine_graph/fc/FormalConjectures'
out=open('D:/mathwork/mine_graph/prior.tsv','a',encoding='utf8')
done={l.split('\t')[0] for l in open('D:/mathwork/mine_graph/prior.tsv',encoding='utf8')}
for d in ['WrittenOnTheWallII','Arxiv','Paper','Other','Kourovka','Mathoverflow','OpenQuantumProblems','Books','Subsets','GreensOpenProblems','LittProblems','OptimizationConstants','Wikipedia']:
  for r,_,fs in os.walk(root+'/'+d):
    for f in sorted(fs):
      p=os.path.relpath(r+'/'+f,root).replace('\\','/')
      if p in done or 'category research open' not in open(r+'/'+f,encoding='utf8').read(): continue
      q=f[:-5]
      if q.isdigit(): q=p[:-5]
      for t in range(4):
        x=subprocess.run(['gh','api','-X','GET','search/issues','-f',f'q=repo:google-deepmind/formal-conjectures "{q}"','-f','per_page=30','-q','.items[]|"\\(.number)|\\(.state)|\\(.title)"'],capture_output=True,text=True,encoding='utf8')
        if x.returncode==0:break
        time.sleep(30)
      out.write(p+'\t'+' ;; '.join(x.stdout.strip().split('\n'))+'\n');out.flush();time.sleep(2)
