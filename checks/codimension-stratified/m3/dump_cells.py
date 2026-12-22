import sys
from cells import gen_ideals, enumerate_cells
D=int(sys.argv[1])
out=open(f'cells_D{D}.txt','w')
for W in gen_ideals(D):
    for e in enumerate_cells(W):
        out.write(repr(W)+' '+repr(e)+'\n')
out.close()
print('D',D,'done')
