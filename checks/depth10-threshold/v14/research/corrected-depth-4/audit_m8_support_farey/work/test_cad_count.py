import sys, time
sys.path.insert(0, '../../../.ultramath/smxy1oera/m2/code')
import cad_support
Q = int(sys.argv[1]); prof = int(sys.argv[2]); amax = int(sys.argv[3])
setup, run = cad_support.make_cad(Q, amax)
t0=time.time()
S = setup(prof)
print('lines', len(S['lines']), 'H', len(S['H']), 'setup time', round(time.time()-t0,2))
# count cells graph via base_cells_graph inaccessible; replicate by calling run_profile? It computes cells then evaluates. Let's time run_profile with no queries.
t0=time.time()
res = run(prof, queries=())
print('done', round(time.time()-t0,2), 'cells', res['cells'], 'samples', res['samples'], 'minC', res['minC'], 'arg', res['arg'])
