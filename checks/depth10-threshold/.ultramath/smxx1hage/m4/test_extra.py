from audit_lib import *
from math import comb

def show(name, inv, keys=('m','c','q','rho','n','p','alpha','L','d_q','p_q','W0','W')):
    print(name, {k:inv[k] for k in keys if k in inv})

if __name__=='__main__':
    # q=12 strong-form failure
    inv=invariants_from_gens(4677,[4677,5681,5682,5737,5747],52794)
    print('q12 strong:', {k:inv[k] for k in ['m','c','q','rho','n','L','W0','W']}, 'W0-rho',inv['W0']-inv['rho'],'Phi12(5)',Phi_q(12,5))
    assert inv['W0']-inv['rho']==-1347 and Phi_q(12,5)==-1340 and inv['rho']==3330
    # q=8 n=3 strong failure
    inv=invariants_from_gens(59,[59,62,67],419)
    print('q8 strong:', {k:inv[k] for k in ['m','c','q','rho','n','L','W0','W']}, 'W0-rho',inv['W0']-inv['rho'],'Phi8(3)',Phi_q(8,3))
    assert inv['rho']==53 and inv['W0']==23 and inv['W0']-inv['rho']-Phi_q(8,3)==-3 and Phi_q(8,3)==-27
    # q=20 n=3 strong failure
    inv=invariants_from_gens(436,[436,486,487],8338)
    print('q20 strong:', {k:inv[k] for k in ['m','c','q','rho','n','L','W0','W']}, 'W0-rho',inv['W0']-inv['rho'],'Phi20(3)',Phi_q(20,3))
    assert inv['rho']==382 and inv['W0']==176 and inv['W0']-inv['rho']-Phi_q(20,3)==-5 and Phi_q(20,3)==-201
    # R_7 example q=7 <10,36,37> U [65,inf)
    inv=invariants_from_gens(10,[10,36,37],65)
    print('q7 R7 example:', {k:inv[k] for k in ['m','c','q','rho','n','p','alpha','L','W0','W']})
    C=sum(inv['alpha'][:-1]); aq=inv['alpha'][inv['q']]
    Rq=(inv['n']-1)*C - inv['q']*aq + comb(inv['n']+inv['q']-3,inv['q']-1)
    print('  C',C,'alpha_q',aq,'R_q',Rq)
    # q=4 concentrated K=3 near miss m=30,rho=2,Delta=(14,18,19)
    inv=invariants_concentrated(30,2,(14,18,19))
    print('K3 near miss:', {k:inv[k] for k in ['m','c','q','rho','n','alpha','L','d_q','p_q','W0','W']})
    assert inv['W0']==-2
    # K=4 witness and second
    for m,rho,D,claim in [(74,37,(9,28,30,33),dict(alpha=(1,4,1,10,20),L=28,d_q=36,p_q=38,W0=33,W=945)),
                          (75,46,(7,22,23,27),dict(alpha=(1,4,1,10,20),L=28,d_q=36,p_q=38,W0=42,W=978))]:
        inv=invariants_concentrated(m,rho,D)
        print('K4',m,{k:inv[k] for k in ['alpha','L','d_q','p_q','W0','W','n']})
        # second witness claims from report: W0=42,W=978; alpha same?
    # K=5 12 witnesses table
    K5=[((0,14,30),302,0,(152,157,174,182,238),33,252,-2,7306),
        ((0,15,31),382,3,(196,199,218,246,275),34,330,-1,9899),
        ((0,15,32),164,0,(84,85,97,100,111),34,111,-8,3322),
        ((0,15,33),409,9,(221,226,237,249,276),34,355,-3,10647),
        ((0,15,34),393,9,(205,211,242,250,261),34,338,-7,10133),
        ((1,14,32),237,0,(112,137,141,151,164),35,184,-2,5702),
        ((1,14,33),333,1,(156,183,194,196,230),35,279,-5,8644),
        ((1,14,34),235,5,(110,138,146,148,155),35,180,-5,5575),
        ((1,14,35),247,0,(122,140,157,159,164),35,191,-14,5907),
        ((2,13,34),354,1,(170,179,200,211,223),36,299,-3,9565),
        ((2,13,35),214,0,(95,117,129,130,133),36,158,-8,5048),
        ((3,12,35),309,0,(124,167,180,187,199),37,253,-2,8347)]
    for sig,m,rho,D,L,p4,W0,W in K5:
        inv=invariants_concentrated(m,rho,D)
        got=(inv['alpha'][2],inv['alpha'][3],inv['alpha'][4])
        assert got==sig, (sig,got,inv['alpha'])
        assert inv['L']==L and inv['alpha'][4]==sig[2] and inv['p_q']==p4 and inv['W0']==W0 and inv['W']==W, (sig,inv)
    print('K5 12 witnesses all match')
    # K=5 stable example (1,14,32) m=246 rho=205 Delta=(11,31,33,38,39)
    inv=invariants_concentrated(246,205,(11,31,33,38,39))
    print('K5 stable:', {k:inv[k] for k in ['alpha','n','L','W0','W','rho']})
    # Region B family witnesses
    inv=invariants_concentrated(856,0,(428,429,432,441,460,499,642))
    print('RegionB K7 m856:', {k:inv[k] for k in ['alpha','n','L','d_q','p_q','W0','W']})
    assert tuple(inv['alpha'])==(1,7,0,26,70) and inv['L']==51 and inv['d_q']==104 and inv['p_q']==752 and inv['W0']==-8 and inv['W']==35336
    inv=invariants_concentrated(572,0,(286,287,290,299,318,357,429))
    print('RegionB m572:', {k:inv[k] for k in ['alpha','n','L','d_q','p_q','W0','W']})
    assert tuple(inv['alpha'])==(1,7,0,26,69) and inv['L']==51 and inv['d_q']==103 and inv['p_q']==469 and inv['W0']==-4 and inv['W']==22039
    # duplication T_k
    for k in range(2,61):
        inv=invariants_from_gens(4*k,[4*k,4*k+2,4*k+4,6*k+1,6*k+3],4*k*k+2*k)
        assert inv['m']==4*k and inv['e']==5 and inv['c']==4*k*k+2*k
        assert inv['L']==2*k*k and inv['q']==k+1 and inv['rho']==2*k and inv['n']==5 and inv['p_q']==0
        assert inv['W0']==inv['W']==6*k*k-2*k, (k,inv['W0'],inv['W'])
    print('T_k k=2..60 verified')
