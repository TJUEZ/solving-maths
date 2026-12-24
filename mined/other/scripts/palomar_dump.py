import json,urllib.request,urllib.parse,time,sys
out=open('D:/mathwork/palomar/all_names.jsonl','w',encoding='utf8')
cur=None;n=0
while True:
    q={'order':'registered'}
    if cur: q['cursor']=cur
    url='https://data.palomar-registry.org/api/v1/results?'+urllib.parse.urlencode(q)
    for t in range(5):
        try:
            d=json.load(urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'curl/8.0'}),timeout=60));break
        except Exception as e:
            print('err',e,file=sys.stderr);time.sleep(5)
    for e in d['entries']:
        out.write(json.dumps({'id':e['id'],'title':e.get('title'),'names':e.get('formalization',{}).get('theorem_names',[]),'repo':e.get('source',{}).get('repository')})+'\n');n+=1
    cur=d.get('next')
    if not cur: break
    time.sleep(0.3)
print('done',n)
