import re,sys
def parse(path):
    d={}
    done=None
    for ln in open(path):
        if ln.startswith('ROW '):
            m=re.match(r'ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)',ln)
            if not m: raise Exception(ln)
            idx=int(m.group(1)); d[idx]=(int(m.group(2)),int(m.group(3)),int(m.group(4)),int(m.group(5)),int(m.group(6)),int(m.group(7)))
        elif ln.startswith('DONE '):
            mm=re.search(r'rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)',ln)
            done=tuple(map(int,mm.groups()))
    return d,done
a,da=parse(sys.argv[1]); b,db=parse(sys.argv[2])
# rows with valid are in d; rows with valid=0 absent; compare valid/found for all appearing
keys=set(a)|set(b)
bad=[]
for k in keys:
    va=a.get(k,(None,None,None,None,0,0))[4:]; vb=b.get(k,(None,None,None,None,0,0))[4:]
    if va!=vb: bad.append((k,a.get(k),b.get(k)))
print('DONE',da,db,'equal_valid_found',da[3]==db[3] and da[4]==db[4],'perrow_bad',len(bad))
if bad[:3]: print(bad[:3])
