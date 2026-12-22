import sys, time
sys.path.insert(0, '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxy17dm3/m2')
from scan_pq1_hits import partition_hits
from collections import Counter
D=int(sys.argv[1])
t0=time.time()
pc,hits=partition_hits(9,D)
print("Delta",D,"partitions",pc,"hits",len(hits),"time",time.time()-t0)
print("m_dist", sorted(Counter(h['m'] for h in hits).items()))
print("h_dist", sorted(Counter(h['h'] for h in hits).items()))
print("alpha_dist", sorted(Counter(h['alpha_q'] for h in hits).items()))
print("n_dist", sorted(Counter(h['n'] for h in hits).items()))
print("sum_rho", sum(h['rho'][1]-h['rho'][0]+1 for h in hits))
