#!/usr/bin/env python3
"""Exact experiments for top-layer deletion, including the full Wilf value."""
import argparse, random, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(REPO / 'results/verification'))
sys.path.insert(0, str(REPO / 'research/recursion-depth/m4'))
import semilib as sl
from analyze_elim import sample, elimination_data


def brief(d):
    z, u = d['z'], d['u']
    return dict(A=z['A'], c=z['c'], m=z['m'], rho=z['rho'], q=z['q'],
                profile=z['profile'], primitive_n=z['PcapL'], ell=z['n'],
                pq=z['pq'], pqU=u['pq'], delta_d=d['delta_d'],
                W=z['W'], WU=u['W'], dW=z['W']-u['W'],
                W0=z['W0'], W0U=u['W0'], dW0=d['delta'])


def run(iters, seed, maxm, qvalues):
    rng = random.Random(seed)
    count = 0
    worst = []
    negative = []
    for _ in range(iters):
        q = rng.choice(qvalues)
        m = rng.randint(4, maxm)
        rho = rng.randrange(m)
        ps = [rng.choice([0.005, .01, .02, .04, .08, .15, .3, .55])
              for _ in range(q-1)]
        ps[-1] = rng.choice([.04, .08, .15, .3, .55])
        z = sample(m, rho, q, ps, rng)
        if z is None or not z['profile'][-1]:
            continue
        d = elimination_data(z)
        u = d['u']
        assert d['delta_d'] == u['pq'] - z['pq']
        expected = d['s'] * (z['n'] + d['k'] + u['pq']) - z['n'] * d['delta_d']
        assert z['W'] - u['W'] == expected
        count += 1
        if z['W'] < u['W']:
            negative.append(d)
        worst.append(d)
        worst.sort(key=lambda x: x['z']['W'] - x['u']['W'])
        del worst[20:]
    print('valid eliminations', count, 'with dW<0', len(negative))
    for d in worst:
        print(brief(d))

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--iters', type=int, default=10000)
    ap.add_argument('--seed', type=int, default=6142026)
    ap.add_argument('--maxm', type=int, default=35)
    ap.add_argument('-q', type=int, nargs='+', default=[4,5,6,7,8])
    a = ap.parse_args()
    run(a.iters, a.seed, a.maxm, a.q)
