"""Independent fixed point re-evaluation, directly from natural number certificates."""
from functools import lru_cache
from fractions import Fraction as F
from math import comb as C
import re

def up(x,y):
    assert x>=0 and y>0
    return (x+y-1)//y

def poly(Q,x,m,k):
    Q2=Q*Q
    if x*m*10**10<=Q2: return up(2*x*Q2,2*Q2-x*m)
    a=up(x,k); b=0
    for digit in bin(k)[2:]:
        b=2*b+up(b*b*m,Q2)
        if digit=='1': b+=a+up(b*a*m,Q2)
    return b

@lru_cache(None)
def log2lo(Q):
    return sum((2*Q)//((2*k+1)*3**(2*k+1)) for k in range(32))

@lru_cache(65536)
def lo(Q,x,y):
    assert x>=y>0
    k=(x//y).bit_length()-1
    y<<=k; a=(x-y)*Q//(x+y); r=a*a//Q
    result=k*log2lo(Q)
    for i in range(32):
        result+=2*a//(2*i+1)
        a=a*r//Q
    return result

def hi(Q,x):
    k=x.bit_length()
    return k*(log2lo(Q)+32+up(18*Q,8*65*3**65))-lo(Q,1<<k,x)

def ceil_log(Q,u,c):
    return max(hi(Q,Q*Q+u*c)-lo(Q,Q*Q,1),0)

def secant(Q,a,b,u):
    return b>0 and a*b<=Q*lo(Q,Q*Q+u*b,Q*Q)

@lru_cache(None)
def coeffs(widths):
    """Direct polynomial multiplication. Independent of radix packing and digit extraction."""
    j=len(widths); scale=1<<sum(widths)
    counts=[scale]+[0]*j
    for s in range(j):
        p=[1]
        for i,w in enumerate(widths):
            a=(1<<w) if i<s else int(s+w<=i); b=(1<<w)-a
            p=[a*x+b*y for x,y in zip(p+[0],[0]+p)]
        counts=[x+(y<<(j-s-1)) for x,y in zip(counts,p)]
    assert sum(counts)==(scale<<j)
    return counts,scale

def spectral(widths,n,h,L):
    counts,scale=coeffs(widths); j=len(widths)
    return sum(F(cnt,C(n-j,a))*sum(F(C(n-h,k)*C(h-j,a-k),C(L+k,k))
                   for k in range(a+1)) for a,cnt in enumerate(counts))/scale

def key(n,j,t,l): return (n-t)*t if l==0 else t+1 if l==1 else l*(t-j+1)

def run_batch(s,th,depths):
    proved={}
    for name,body in s.items():
        if not name.startswith('BatchPeak'): continue
        for dd,dd2,params,cut,above,below,ys in re.findall(
            r'theorem ready(\d+) : ∃ r, Recipe.ready r (\d+) = true :=\s*⟨⟨([\d,]+),'
            r'\(fun i => min \(i\+1\) \(if i < (\d+) then (\d+) else (\d+)\)\),\(fun k => (.+?)\)⟩,by decide \+kernel⟩',body):
            n,h,j,L,Q,delta,D,P,U,K=map(int,params.split(','))
            d=int(dd); g=n-h; T=h-7; start=n//4
            assert d==int(dd2)==h+1 and n==th[d]+1 and d not in proved
            widths=tuple(min(i+1,int(above if i<int(cut) else below)) for i in range(j))
            assert sum(2**q for q in widths)<=n and min(widths)>0
            terms=re.findall(r'if k=(\d+) then (\d+) else ',ys)
            assert [int(x) for x,_ in terms]==list(range(7))
            amounts=[int(x) for _,x in terms]+[int(ys.split(' ')[-1])]
            assert n>=375 and 229*n<=1000*g and 2*j<=start<=T and 3*L<=g and Q>0 and delta>0
            assert K>=1000 and K*C(n,d)<=1000*sum(C(n,i) for i in range(d,n+1))
            assert 15*Q<=amounts[0]*n and 220*Q<=amounts[7] and P>0 and U<=1000 and P*n<=1000*h<=U*n
            assert (start+1-j)*(1<<(start-j))*C(n-j,T-j)<=(T+1-j)*(1<<(T-j))*C(n-j,start-j)
            counts,scale=coeffs(widths)
            q=10**9; hit=smooth=q; budget=0
            for a,cnt in enumerate(counts):
                if a:
                    v=j+a-1
                    hit=up(hit*max(0,U*n-1000*v),U*(n-v))
                    smooth=up(L*P*hit+a*1000*smooth,P*(L+a))
                budget+=cnt*smooth*1000**(j-a)*P**a
            assert 1000*budget<=D*q*scale*(2*P)**j
            lengths=[0,15,3,2,2,2,2,1]
            margins=[]
            for offset,(length,x) in enumerate(zip(lengths,amounts)):
                t=h-offset; width=length or n-t; a=x
                assert x>0
                an=ad=1
                for i in range(T,t):
                    span=(n-i)*g
                    an*=span; ad*=span-max(0,lengths[h-i]-1)*(g+L)
                for v in range(1,t-j):
                    if v<=28:
                        exp=v+int(length>=2)
                        limit=up(Q*(g+L)**exp,g**exp)
                    elif t-v<=j+55:
                        i=t-v-j; A=C(n-j,i); B=C(h-j,i)
                        limit=Q+up(D*Q*Q*(A+B),2000*delta*B)
                    else: limit=Q+up(Q*Q*n**j,delta*h**j)
                    m=up(max(v*width,v+1)*(1<<v)*an*limit,ad*C(n-t+v,v))
                    if v<=4 or 2*Q*Q<=a*m: a=max(a,poly(Q,a,m,v+1),poly(Q,a,m,v+width))
                    else: a=max(a,up(2*a*Q*Q,2*Q*Q-a*m))
                rawN=(2*(t+1-j) if t==T else key(n,j,t,length))*(1<<(t-j))*an*(2*h)**j*(delta*1000+D*Q)
                rawD=C(n-j,t-j)*ad*n**j*1000
                loss=up(rawN*a,rawD*Q)
                count=10 if t==h else C(n,t+1) if length==1 else C(n,t)*C(n-t,length)
                en=K*g*g-2000*g if t==h else (n-t)*g if length==1 else length*((n-t)*g-(length+1)*(g+L))
                ed=2000 if t==h else 2*(g+L)
                log=lo(Q,Q*g+x*(g+L),Q*g) if length>=2 else lo(Q,Q+x,Q)
                reward=log*en//ed
                gap=reward-(loss+hi(Q,count)+hi(Q,n))
                assert gap>0,('batch',d,offset,gap)
                margins.append(gap)
            proved[d]={'n':n,'min_margin':min(margins),'Q':Q}
    assert sorted(proved)==depths,sorted(set(depths)-set(proved))
    return proved

def search(s,pattern): return re.search(pattern,s,re.M).group(1)

def decode(s,count):
    """Evaluate the actual binary decision tree for a dense list of numbers or rectangles."""
    tok=re.findall(r'\(if i [<=] \d+ then | else |\)|⟨\d+,\d+,\d+,\d+⟩|\d+',s)
    assert ''.join(tok)==s,s[:100]
    seq=iter(tok)
    def branch():
        t=next(seq)
        if t[0]!='(': return tuple(map(int,t[1:-1].split(','))) if t[0]=='⟨' else int(t)
        op=t[6]; x=int(t.split()[3])
        left=branch(); assert next(seq)==' else '; right=branch(); assert next(seq)==')'
        return (op,x,left,right)
    root=branch(); assert next(seq,None) is None
    vals=[]
    for i in range(count):
        t=root
        while isinstance(t,tuple) and isinstance(t[0],str):
            op,x,l,r=t
            t=l if (i<x if op=='<' else i==x) else r
        vals.append(t)
    return vals

def entries(data,field):
    return search(data,r'^  '+field+r' := fun \w+ => (.+)$')

def rectangles(cells,den):
    assert cells and den>0 and cells[0][0]==cells[0][2]==0 and den<=cells[-1][3]<=cells[-1][1]
    for (l,r,b,t),(L,R,B,T) in zip(cells,cells[1:]):
        assert (B<=b and T==t and L<=r) or (t<=r and B<=t and L==0)
    assert all(b<=den for l,r,b,t in cells)

def parse_cells(s,d):
    zones={}
    if d==60:
        for t,l,den,count,coords,amp in re.findall(r'^def page(\d+)_(\d+) : Page := ⟨⟨(\d+),(\d+),fun i => (.+)⟩,fun i => (.+)⟩$',s['Pages60'],re.M):
            den=int(den); count=int(count); cells=decode(coords,count); rectangles(cells,den)
            zones[int(t),int(l)]=(den,cells,decode(amp,count))
        den,count,coords=re.search(r'^  part := ⟨(\d+),(\d+),fun i => (.+)⟩$',s['Last60'],re.M).groups()
        den=int(den); cells=decode(coords,int(count)); rectangles(cells,den)
        zones[59,0]=(den,cells,None)
    elif d==63:
        for t,l,den,count,coords in re.findall(r'^def area(\d+)_(\d+) : Partition := ⟨(\d+),(\d+),fun i => (.+)⟩$',s['Cuts63'],re.M):
            den=int(den); cells=decode(coords,int(count)); rectangles(cells,den)
            zones[int(t),int(l)]=(den,cells,None)
    else:
        for t,l,count,den,coords in re.findall(r'^def cuts(\d+)_(\d+) : Cuts := ⟨(\d+),(\d+),fun i => (.+)⟩$',s[f'Cuts{d}'],re.M):
            den=int(den); count=int(count); ends=decode(coords,count+1)
            assert count>0 and den>0 and ends[0]==0 and ends[-1]>=den
            zones[int(t),int(l)]=(den,[(a,b,0,den) for a,b in zip(ends,ends[1:])],None)
    return zones

def fixed(s,d,th):
    data=s[f'Fixed{d}']; init=re.sub(r'\n +else ', ' else ',s[f'Init{d}']); proved=s[f'Proved{d}']
    n,j,h,L=(int(search(data,rf'^  {k} := (\d+)$')) for k in ('n','start','stop','ell'))
    assert n==th[d]+1 and h+1==d and '  Q := 10^80\n' in data
    Q=10**80
    def nums(expr,count): return decode(expr.replace('if t ','if i ').replace('if l ','if i '), count)
    slack,last,beta,lost=(nums(entries(data,k),d) for k in ('slack','last','beta','lost'))
    repair=int(search(data,r'^  repair := fun i => decide \((\d+) ≤ i\)$'))
    coeff={}
    for k,i,vals in re.findall(r'^def (moment|mass|rate|gain)(\d+) \(l : ℕ\) : ℕ := (.+)$',data,re.M):
        i=int(i); arr=nums(vals,last[i]+1)
        for l,x in enumerate(arr):
            if x: coeff[k,i,l]=x
    widths=tuple(nums(entries(init,'q'),j)); D=nums(entries(init,'D'),d)
    R=int(search(init,r'^  R0 := (\d+)$')); milli=int(search(init,r'^  milli := (\d+)$'))
    assert sum(1<<w for w in widths)<=n and all(0<w<=i+1 for i,w in enumerate(widths))
    assert 0<h and 0<L and 0<milli and 2*j<=n and 0<=j<h and n-h>=2 and lost[j]==0 and j<repair<=h
    bound=spectral(widths,n,h,L); M=F(2*h,n)**j; delta=F(milli,1000)
    assert Q*(bound+M*delta)<=R
    g=n-h; roomD=g+L
    room=[(n-i)*g+L*(h-i) for i in range(d)]
    for i in range(j,d):
        a=C(n-j,i-j); b=C(h-j,i-j)
        assert D[i]>0 and Q*min(F(1<<j),F(a+b,2*b)*bound)<=D[i]*M*delta
        if i<h:
            assert slack[i]*roomD<room[i]*10000 and beta[i]>0 and 2*(lost[i]+beta[i]-1)<=lost[i+1]
            assert (i>=repair or (lost[i]==0 and beta[i]==1)) and last[i]<=n-i
            assert (slack[i]==0 and 2*(i+1)*roomD<=room[i]) or slack[i]<last[i]*10000
    marked=[(i,l) for i in range(j,d) for l in range(last[i]+1)
            if (i>=repair if l==0 else i<h and slack[i]<l*10000)]
    assert set(coeff)=={(k,t,l) for t,l in marked for k in ('moment','mass','gain','rate')},('coefficients',d)
    assert last[j]==0 and (h,0) in marked
    for keyname in ('mass','gain','moment','rate'):
        body=search(data,rf'^def {keyname} \(t l : ℕ\) : ℕ := (.+)$')
        body=re.sub(rf'{keyname}(\d+) l',r'\1',body)
        idx=nums(body,d)
        assert all(idx[t]==t for t,l in marked)
    zones=parse_cells(s,d)
    # Confirm that every addressed data object is reached with the intended indices.
    source=s['Pages60' if d==60 else f'Cuts{d}']
    main,row,cell,empty=(
        ('pages','pages','page','⟨⟨1,0,fun _ => ⟨0,0,0,0⟩⟩,fun _ => 0⟩') if d==60 else
        ('cuts','at','area','⟨0,0,fun _ => ⟨0,0,0,0⟩⟩') if d==63 else
        ('cuts','at','cuts','(square 1)'))
    addr=search(source,rf'^def {main} \(t l : ℕ\) : \w+ := (.+)$').replace(empty,'0')
    idx=nums(re.sub(rf'{row}(\d+) l',r'\1',addr),d)
    reached=set()
    for t in sorted({t for t,l in zones if not (d==60 and t==h)}):
        assert idx[t]==t
        addr=search(source,rf'^def {row}{t} \(l : ℕ\) : \w+ := (.+)$').replace(empty,'0')
        addr=re.sub(rf'{cell}{t}_(\d+)',lambda m:str(int(m.group(1))+1),addr)
        for l,v in enumerate(nums(addr,last[t]+1)):
            if v:
                assert v==l+1
                reached.add((t,l))
    assert reached==set(zones)-({(h,0)} if d==60 else set())
    if d==60:
        assert [(int(x),int(y)) for x,y in re.findall(r'segment terminalCheck (\d+) (\d+)', ''.join(s[f'Last60At{i}'] for i in (0,10,20)))]==[(0,10),(10,20),(20,29)]
        assert list(map(int,re.findall(r'· exact regular(\d+)\b',s['Regular60'])))==list(range(24,59))
        assert (n,h,j,L,milli)==(80,59,11,9,830)
        DU,mu,J,rr=(int(search(s['Numbers60'],rf'^def {k} : ℕ := (\d+)$')) for k in ('dUpper','muUpper','jUpper','rr'))
        assert DU>0 and bound/M<=F(DU,Q) and R<=M*(delta*Q+DU)
        assert (1<<j)*C(n-j,h-j)*Q<=M*C(n,h)*mu
        assert F(n-h,8)+sum(((1<<w)-1)*max(F(1,1<<w)-F(1,8),0) for w in widths)<=F(27,8)
        assert F(rr,Q)<=F((1<<j)*7,2080)/M/delta
        P=decode(entries(s['Last60'],'P'),29); B=decode(entries(s['Last60'],'B'),29)
        assert len(zones[h,0][1])==29
    else:
        rows=[int(i) for i in re.findall(r'· exact row(\d+)\b',proved)]
        assert rows==list(range(rows[0],h+1))
        fileprefix=f'Grid{d}Row'
        found=sorted(int(z) for name,b in s.items() if name.startswith(fileprefix)
                     for z in re.findall(r'theorem row(\d+) : row data initData cuts \1 = true',b))
        assert found==rows,('row declarations',d,set(rows)-set(found))
    common='CommonBand.done' in proved
    if common:
        T,U0,F0=map(int,re.search(r'mass_ok (\d+) (\d+) (\d+)',proved).groups())
        assert j<T<h and rows[0]==T+1
        for t in range(j,T+1):
            assert slack[t]==0 and last[t]<=1 and t<repair and (t==T or D[t]<=D[t+1])
            assert last[t]==0 or (coeff['moment',t,1]==U0 and F0<=coeff['rate',t,1])
    else: T=j
    assert set(zones)=={(t,l) for t,l in marked if t>T},('cell coverage',d,set(marked)-set(zones))
    @lru_cache(None)
    def factors(t,e):
        sn=sd=dn=dd=1
        mult=[0]*d; direct=[0]*d; growth=[Q]*d
        for i in range(e-1,j-1,-1):
            dn*=(n-i)*roomD; dd*=room[i]
            direct[i]=up(Q*dn,dd)
            growth[i]=up(growth[i+1]*(n-i+L),n-i)
        for i in range(t-1,j-1,-1):
            sn*=2*room[i]*10000; sd*=room[i]*10000-slack[i]*roomD
            mult[i]=up(Q*(t-i+1)*sn,sd*C(n-i,t-i))
        return sn,sd*C(n-j,t-j),mult,direct,growth
    if common:
        _,_,mult,direct,_=factors(T,T)
        a=U0
        for i in range(T-1,j,-1):
            term=up(mult[i]*min(direct[i],Q+D[i]),Q)
            a=max(a,poly(Q,a,term,T-i+1))
        assert a<=F0
    @lru_cache(None)
    def clip(i,r):
        w=(h-i)*r
        return min(Q,up(Q*D[i]*(w+min(j,r)*g),D[i+1]*w)) if w else 0
    def cost(t,l,u,r,low,den):
        width=l or n-t
        _,_,mult,direct,growth=factors(t,t+int(l>=2))
        # Pairs of bounds at the two ends. Reach the first argument at level j,
        # applying a polynomial only for levels strictly above j.
        A=Z=u; I=Y=u
        for i in range(t-1,j-1,-1):
            v=t-i
            if i<=j+14:
                def interpolate(a,b,c):
                    return (a,a+up((b-a)*c,Q)) if c<Q else (b,b)
                A1,Z1=interpolate(A,Z,clip(i,v))
                I1,Y1=interpolate(I,Y,clip(i,v-1))
                I1=up(Z+(v-1)*I1,v); Y1=up(Z+(v-1)*Y1,v)
            else:
                A1=Z1=Z; I1=Y1=up(Z+(v-1)*Y,v)
            if i==j: return Z1 if l==1 else max(Z1,Y1)
            cut=up((Q+D[i])*r,den); cap=direct[i]
            if d in (60,63): cap=min(cap,up(growth[i]*(den-low)+Q*low,den))
            m=up(mult[i]*min(cut,cap),Q)
            z=up(m*v*width,v+1)
            Z=poly(Q,Z1,m,v+1); Y=poly(Q,Y1,z,v+width)
            if i>j+14: A=Z; I=Y
            else:
                a=up(mult[i]*up(Q*r,den),Q) if cut<=cap else m
                A=poly(Q,A1,a,v+1); I=poly(Q,I1,up(a*v*width,v+1),v+width)
                assert A<=Z and I<=Y
        raise ValueError('invalid start')
    budget=hall=nonempty=0
    for t,l in marked:
        u,K,rate,gain=(coeff[k,t,l] for k in ('moment','mass','rate','gain'))
        pop=C(n,t) if l==0 else C(n,t+1) if l==1 else C(n,t)*C(n-t,l)
        gap=gain-hi(Q,pop)-up(K*rate,Q)
        assert u>0 and pop>0 and gap>0,('fees',d,t,l)
        horner=Q
        for k in range(24,0,-1): horner=Q+horner*gap//(Q*k)
        budget+=up(Q**2,horner)
        if l:
            rank=max(l,up(room[t],roomD)) if l==last[t] else l
            W=(room[t]*10000-slack[t]*roomD)*rank; V=2*roomD*(rank*10000-slack[t])
            assert V>0 and (l==1 or V<=W)
            p=1+W//V if l==1 else l*(W-V)*(n-t)*roomD
            q=1 if l==1 else V*room[t]
            cap=Q if l==1 else up(Q*(n-t)*roomD,room[t])
            raw=lo(Q,Q*Q+u*cap,Q*Q)*p*Q//(q*cap)+lo(Q,beta[t],1)
            place=hi(Q,t+1) if l==1 and beta[t]!=1 else 0
            assert gain+place<=raw,('local',d,t,l)
        else:
            g0=n-t
            for x in range(g0,n+1):
                hall+=1
                A=C(x,g0-1)
                B0=sum(C(x,k) for k in range(g0)) if t==h else A
                num=B0*C(x-1,g0-1); den0=2*A
                if g0*B0<2*(x-g0+1)*A and num<(den0<<t):
                    nonempty+=1
                    after=num-lost[t]*den0; base=num*den0
                    penalty=g0*g0*B0*after-g0*base
                    assert after>=den0 and penalty>=0
                    assert gain<=lo(Q,after,den0)+lo(Q,Q+u,Q)*penalty//base,('Hall',d,t,l,x)
        sn,sd,*_=factors(t,t)
        assert key(n,j,t,l)*sn*R<=K*sd,('mass',d,t,l)
        if t<=T: continue
        den,cells,amps=zones[t,l]
        for index,(left,r,low,high) in enumerate(cells):
            a=amps[index] if amps else u
            if a<u:
                cap=Q*(n-t)*roomD//room[t]
                tight=Q+up(Q*L*(den-low),(n-t)*den)
                assert l>=2 and cap and secant(Q,up(Q*ceil_log(Q,u,cap),cap),tight,a)
            c=cost(t,l,a,r,low,den)
            if d==60 and t==h:
                y=P[index]; b=B[index]
                assert Q*high<=y*den+Q*left or 143*Q*den<=141*y*den+143*left*(Q+rr)
                if y:
                    assert 0<r<=den and 50000*r*r*DU*b<=J*den*83*(100*r*DU+332*(den-r)*Q)
                    assert secant(Q,up(K*c,Q),y,b),('terminal secant',index)
                assert Q*ceil_log(Q,mu,J)<=K*rate
            else:
                assert max(0,high-left)*c<=rate*den,('grid',d,t,l,index)
    assert budget<Q
    return dict(n=n,targets=len(marked),early=len(marked)-len(zones),pages=len(zones),cells=sum(len(v[1]) for v in zones.values()),
                hall_tests=hall,hall_selected=nonempty,budget=budget,denominator=Q)

def audit(s,th,grid,batch):
    b=run_batch(s,th,batch)
    print('All batch recipes passed.',flush=True)
    g={}
    for d in grid:
        g[d]=fixed(s,d,th)
        if len(g)%10==0 or len(g)==len(grid): print('Fixed grids',len(g),'of',len(grid),flush=True)
    totals={k:sum(x[k] for x in g.values()) for k in ('targets','early','pages','cells','hall_tests','hall_selected')}
    print(totals,flush=True)
    return {'fixed':g,'batch':b,'totals':totals}
