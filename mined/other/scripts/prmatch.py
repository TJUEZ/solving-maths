import json,glob,re,sys,collections
prs=[]
for f in glob.glob('D:/mathwork/prs/open_*.json'):
    for p in json.load(open(f,encoding='utf8')):
        prs.append((p['number'],(p['title'] or '')+'\n'+(p['body'] or '')))
d=json.load(open('solved_main.json',encoding='utf8'))
s=[x for x in d if x['sorry'] and 'formal_proof' not in x['attr']]
out=[]
for x in s:
    f=x['file'].replace('\\','/').replace('.lean','')
    short=x['name'].split('.')[-1]
    stem=f.split('/')[-1]
    hits_name=[n for n,t in prs if re.search(r'\b'+re.escape(short)+r'\b',t) and (stem in t)]
    hits_file=[n for n,t in prs if (f in t or (stem in t and f.split('/')[0] in t))]
    out.append((f,x['name'],hits_name,hits_file))
json.dump(out,open('prmatch.json','w'),indent=0)
free=[o for o in out if not o[2]]
print(len(out),len(free))
g=collections.defaultdict(list)
for f,n,h,hf in free: g[f].append((n.split('.')[-1],len(hf)))
for f in sorted(g): print(f,':',' '.join(f'{a}' for a,b in g[f]),'| filePRs:',g[f][0][1])
