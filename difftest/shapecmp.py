import subprocess,sys,re,os,json
import xml.etree.ElementTree as ET
SHAPE=os.environ.get('TLA_SHAPE','target/debug/shape')
def sany_shape(path):
    name=os.path.basename(path)[:-4]
    src=open(path).read()
    if 'EXTENDS' not in src: src=src.replace(f'---- MODULE {name} ----\n',f'---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\n',1)
    open(f'x/{name}.tla','w').write(src)
    r=subprocess.run(['java','-cp','/home/claude/tla2tools.jar','tla2sany.xml.XMLExporter','-o',f'x/{name}.tla'],capture_output=True,text=True,timeout=60)
    out=r.stdout
    i=out.find('<?xml')
    if i<0 or 'failed for node' in out: return None
    try: root=ET.fromstring(out[i:])
    except Exception: return None
    for d in root.iter('UserDefinedOpKind'):
        n=d.find('uniquename'); loc=d.find('location/filename')
        if n is not None and n.text=='Def' and loc is not None and loc.text==name:
            body=d.find('body')
            def sh(e):
                if e.tag in ('NumeralNode','StringNode','DecimalNode'): return 'a'
                if e.tag=='OpApplNode':
                    if e.find('boundSymbols') is not None: raise ValueError
                    ops=e.find('operands'); kids=list(ops) if ops is not None else []
                    return 'a' if not kids else '('+' '.join(sh(k) for k in kids)+')'
                raise ValueError(e.tag)
            try: return sh(list(body)[0])
            except ValueError: return None
    return None
if __name__=='__main__':
    lst=[l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
    lo,hi=int(sys.argv[2]),int(sys.argv[3]); res=[]
    for f,mine in lst[lo:hi]:
        theirs=sany_shape(f)
        res.append((f,mine,theirs))
    json.dump(res,open(sys.argv[4],'w'))
    ok=sum(1 for _,m,t in res if t==m); skip=sum(1 for _,m,t in res if t is None); bad=[(f,m,t) for f,m,t in res if t is not None and t!=m]
    print(f'{lo}-{hi}: compared {len(res)-skip}, agree {ok}, differ {len(bad)}, skipped(SANY semantic/unsupported) {skip}')
    for f,m,t in bad: print('DIFF',f,'ours',m,'sany',t)
