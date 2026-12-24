"""Check that statements and copied definitions are verbatim from upstream (whitespace-normalised),
and that the proof files contain no forbidden words. Usage: python -I check_verbatim.py UPSTREAM_DIR LOCAL_DIR"""
import re,sys,pathlib
up=pathlib.Path(sys.argv[1]); loc=pathlib.Path(sys.argv[2])
n=lambda s:re.sub(r'\s+',' ',s).strip()
def decl(src,kw,name,stmt):
    m=re.search(r'^(?:noncomputable )?'+kw+' '+re.escape(name)+r'(?![\w.]).*?(?=^\s*$)',src,re.S|re.M)
    assert m,(kw,name)
    t=m.group(0)
    if stmt: t=re.split(r':=\s*(?:by\b)?|$',t[::-1][::-1]) and t[:t.rindex(':=')] if t.rstrip().endswith(('sorry',)) else t
    return t
def doc(src,name):
    m=re.search(r'(/--(?:(?!-/).)*-/)\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable )?def '+re.escape(name)+r'\b',src,re.S)
    return m.group(1)
ok=True
def rep(l,b):
    global ok; ok&=b; print('OK  ' if b else 'FAIL',l)
J=[('Other/SandsSauerWoodrow.lean','SSW2.lean',['MonoReachable'],'sands_sauer_woodrow.variants.two_colours'),
   ('Other/SandsSauerWoodrow.lean','SSW3.lean',['MonoReachable','HasRainbowTriangle'],'sands_sauer_woodrow.variants.two_colours_at_each_vertex'),
   ('Wikipedia/SelfAvoidingWalk.lean','SAWLimit.lean',['integerLattice','numSAWFrom','cN','connectiveConstant'],'tendsto_connectiveConstant_integerLattice'),
   ('WrittenOnTheWallII/GraphConjecture326.lean','WOWII326.lean',[],'conjecture326')]
for u,l,defs,thm in J:
    U=(up/u).read_text(encoding='utf8'); L=(loc/l).read_text(encoding='utf8')
    for d in defs:
        rep(f'{l} def {d}', n(decl(U,'def',d,0))==n(decl(L,'def',d,0)) and n(doc(U,d))==n(doc(L,d)))
    s=decl(U,'theorem',thm,1); 
    i=L.index('theorem '+thm); rep(f'{l} theorem {thm}', n(L[i:]).startswith(n(s)+' :=')); print('    ',n(s))
    pre=lambda S:[n(x) for x in re.findall(r'^(?:namespace|open|variable)\b.*$',S,re.M)]
    print('     upstream context:',pre(U[:U.index('theorem '+thm)])); print('     local context   :',pre(L[:i]))
    code=re.sub(r'/-.*?-/|--.*','',L,flags=re.S if 0 else 0); code=re.sub(r'/-.*?-/','',L,flags=re.S)
    rep(f'{l} no sorry/native_decide/axiom/admit', not re.search(r'\b(sorry|native_decide|admit|axiom)\b',code))
print('ALL OK' if ok else 'PROBLEM'); sys.exit(not ok)
