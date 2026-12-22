#!/usr/bin/env python3
"""MILP (binary z) check of q=8 LP+(C) for profiles supported on levels {1,2}."""
import sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from fractions import Fraction as F
from q8model import *

def solve_milp(model, time_limit=60):
    c = np.array([float(x) for x in model['c']])
    N = len(c); M = len(model['rows'])
    A = np.zeros((M, N)); b = np.zeros(M)
    for i, (d, ub) in enumerate(model['rows']):
        for k, v in d.items(): A[i, k] = float(v)
        b[i] = float(ub)
    integ = np.zeros(N)
    integ[model['N']:] = 1
    res = milp(c, integrality=integ,
               bounds=Bounds(np.zeros(N), np.array([np.inf]*model['N'] + [1.0]*model['P'])),
               constraints=LinearConstraint(A, -np.inf*np.ones(M), b),
               options={'time_limit': time_limit, 'mip_rel_gap': 0.0})
    return res

profiles_bad = [(5,0,0,0,0,0),(4,0,0,0,0,0),(6,0,0,0,0,0),(3,0,0,0,0,0),
                (4,1,0,0,0,0),(5,1,0,0,0,0),(3,1,0,0,0,0),(1,3,0,0,0,0),
                (1,2,0,0,0,0),(3,2,0,0,0,0),(2,2,0,0,0,0),(2,1,0,0,0,0),
                (6,1,0,0,0,0)]
cells = cell_list()
t0 = time.time(); bad = []
for p in profiles_bad:
    mn = None
    for lam, mu, op in cells:
        m = build_model(p, lam, mu, op, with_C=True)
        res = solve_milp(m)
        val = float(m['const']) + (res.fun if res.fun is not None else 1e9)
        if res.status != 0:
            print('MILP nonoptimal', p, lam, mu, op, res.status, res.message, flush=True)
        if mn is None or val < mn[0]:
            mn = (val, lam, mu, op)
        if val <= -1 + 1e-6:
            bad.append((val, p, str(lam), str(mu), op, res.status))
            print('STILL BAD', bad[-1], flush=True)
    print('profile', p, 'min', mn, 'elapsed %.1f' % (time.time()-t0), flush=True)
print('DONE bad', len(bad), 'time', time.time()-t0)
for x in bad: print(x)
