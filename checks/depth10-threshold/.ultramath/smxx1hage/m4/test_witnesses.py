from audit_lib import *
from math import comb

def check_family_support12(b):
    m = 2*(3*4**(b-1)+1)
    gens = [m] + [2*m + m//2 + 4**(t-1) for t in range(1,b+1)]
    inv = invariants_from_gens(m, gens, 7*m)
    assert inv['q']==7 and inv['rho']==0 and inv['n']==b+1
    assert inv['p'][1:7]==[1,b,0,0,0,0], inv['p']
    assert inv['alpha'][2]==b and inv['alpha'][5]==comb(b+1,2)
    assert inv['alpha'][7]==m-1-b-comb(b+1,2), (m,inv['alpha'])
    assert inv['W0']==-comb(b+1,3), inv['W0']
    return inv

if __name__=='__main__':
    for b in range(2,7):
        inv=check_family_support12(b)
        print('family b',b,'m',inv['m'],'W0',inv['W0'],'W',inv['W'],'alpha',inv['alpha'])
    # other support12 witnesses
    for m,gens,c,expW0 in [
        (80,[80,215,216],800,-3),
        (36,[36,85,86],396,-3),
        (41,[41,103,106],492,-3),
        (44,[44,106,107],600,-1),
    ]:
        inv=invariants_from_gens(m,gens,c)
        print('supp12',m,'q',inv['q'],'n',inv['n'],'p',inv['p'][1:inv['q']],'alpha',inv['alpha'],'L',inv['L'],'W0',inv['W0'],'W',inv['W'])
        assert inv['W0']==expW0
    # q=4 sharp witness
    inv=invariants_from_gens(7,[7,15,17],28)
    print('sharp 7,15,17:',{k:inv[k] for k in ['m','c','q','rho','n','alpha','L','d_q','p_q','W0','W']})
    assert inv['W0']==0 and inv['W']==4 and inv['alpha']==[1,0,2,0,3]
