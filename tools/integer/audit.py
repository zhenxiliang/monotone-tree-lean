#!/usr/bin/env python3
"""Offline independent source and integer checks. No Lean process or package code is run."""
from collections import Counter
from array import array
from pathlib import Path
from math import comb as C
import re, json, csv, tempfile
import finite

ROOT = Path(__file__).resolve().parents[2]

def verify(b, issue):
    if not b: raise ValueError(issue)

def checkout():
    order = (ROOT/'verification/modules.txt').read_text().splitlines()
    verify(len(order) == len(set(order)) == 1351, 'unexpected module list')
    verify(order[-1] == 'TreeAudit.lean', 'missing audit root')
    return {x[:-5].replace('/','.'): (ROOT/x).read_text(encoding='utf-8') for x in order}

# Closed vocabulary at column 1 for this artifact, checked also inside indented text below.
ACTIONS=set('def theorem import set_option open end namespace noncomputable variable private structure include #print abbrev #check example omit | section attribute @[simp] run_cmd deriving instance inductive universe'.split())
RISK=r'\b(?:sorry|sorryAx|admit|axiom|axioms|constant|constants|unsafe|partial|opaque|implemented_by|extern|native_decide|native|skipKernelTC|trustLevel|reduceBool|reduceNat|ofReduceBool|ofReduceNat|unsafeCast|ofReduce|run_tac|run_elab|run_cmd|run_meta|initialize|builtin_initialize|addDecl|addAndCompile|setEnv|modifyEnv|evalConst|evalExpr|macro|macro_rules|elab|elab_rules|local_elab|notation|syntax|syntax_cat|declare_syntax_cat|infix|infixr|infixl|postfix|(?<!\.)prefix|meta|prelude|include_str|bypassCompiler|exact\?|bv_decide|implementedBy|csimp|implemented_by|nonrec|simproc|unseal|unhygienic|as_aux_lemma)\b|#(?:eval|reduce|guard_msgs|exit|synth|compile|check_failure)'
def inspect(sources, out):
    graph={}; outside=set(); topo={}; actions=Counter(); opts=Counter(); flags=[]; lines=decides=theorems=0
    special=[]
    for module,s in sources.items():
        lines+=len(s.splitlines())
        # This exact ZIP contains no nested comments, no embedded comment delimiters in strings.
        code=re.sub(r'/-[\s\S]*?-/|--[^\n]*','',s)
        verify('/-' not in code and '-/' not in code,('comment',module))
        verify(not re.search(r'[\x00-\x08\x0b-\x1f\x7f-\x9f\u00ad\u061c\u200b-\u200f\u2028-\u202e\u2060-\u206f\ufeff]',s),('controls',module))
        verify('"' not in code or module=='TreeAudit',('string',module))
        actions.update(re.findall(r'^(\S+)',code,re.M))
        opts.update(re.findall(r'\bset_option\s+(\S+)',code))
        decides+=code.count('decide +kernel')
        theorems+=len(re.findall(r'^(?:private |@\[simp\] )?theorem ',code,re.M))
        # Raw scan includes comments. Larger list of suspicious constructs checked on uncommented code.
        verify(not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by|extern|sorryAx|skipKernelTC|ofReduceBool|ofReduceNat)\b',s),('raw flag',module))
        for line in code.splitlines():
            if line.startswith(('attribute ','instance ','deriving ','run_cmd ','@[','set_option exponent')):
                special.append([module,line])
            if line.lstrip().startswith('#'):
                verify(module in ('Acceptance','TreeAudit') and re.fullmatch(r'#(?:print(?: axioms)?|check) TreeAudit\.[\w.]+',line), ('command',module,line))
        scan=code
        if module=='TreeAudit':
            verify(scan.count('run_cmd do')==1,'unexpected audit body')
            scan=scan[:scan.index('run_cmd do')]+scan[scan.index('#print TreeAudit.OneExtra'):]
        scan=re.sub(r'^#print axioms [^\n]+','',scan,flags=re.M)
        flags.extend((module,m.group()) for m in re.finditer(RISK,scan))
        im=re.findall(r'^import ([A-Za-z][\w.]*)$',code,re.M)
        verify(len(im)==len(re.findall(r'\bimport\b',code)),('nonstandard import',module))
        local=[a for a in im if a.startswith('TreeAudit')]
        verify(set(local)<=graph.keys(),('order',module,set(local)-graph.keys()))
        verify(all(a.startswith('Mathlib.') or a=='Lean.Util.CollectAxioms' or a in graph for a in im),('foreign',module))
        outside.update(set(im)-set(local))
        graph[module]=local
        topo[module]=1+max((topo[a] for a in local),default=0)
    verify(not flags,('risk tokens',flags[:40]))
    verify(set(actions)==ACTIONS,('commands',set(actions)^ACTIONS))
    verify(set(opts)=={'maxHeartbeats','maxRecDepth','exponentiation.threshold'},('unexpected options',opts))
    def closure(name):
        seen=set(); todo=[name]
        while todo:
            n=todo.pop()
            if n in seen: continue
            seen.add(n); todo+=graph[n]
        return seen
    verify(set(graph)-closure('TreeAudit')=={'Acceptance'},'orphan')
    verify(set(graph)==closure('TreeAudit')|closure('Acceptance'),'unused modules')
    (out/'imports.json').write_text(json.dumps(graph,indent=1,ensure_ascii=False)+'\n')
    return dict(files=len(graph),source_lines=lines,source_theorems=theorems,decide_kernel=decides,
                commands=actions,options=opts,special=special,local_edges=sum(map(len,graph.values())),
                external_imports=sorted(outside),max_import_chain=max(topo.values()),
                closures={key:len(closure(key)) for key in ('TreeAudit','Acceptance','TreeAudit.AllDepths','TreeAudit.LastThirteen')})

def direct(n,d):
    """G(n,d) by symmetry, terms from k=0 to n-d."""
    a=1; total=0
    for k in range(n-d+1):
        total+=a; a=a*(n-k)//(k+1)
    return total

def thresholds(s,out):
    # Track the first unsatisfied depth at each fixed n. No upper bound on a threshold increment is assumed.
    # b = C(n,d-1), tail=G(n,d). Increasing n adds tail+b and multiplies b by (n+1)/(n+2-d).
    n=0; d=1; b=1; tail=0
    data=[(0,1,1)]
    while d<=12701:
        if tail < (1<<d):
            n+=1; tail=2*tail+b
            b,rem=divmod(b*n,n+1-d); verify(rem==0,('n division',d,n))
        else:
            edge,rem=divmod(b*(n+1-d),d); verify(rem==0,('d division',d,n))
            data.append((n,edge,tail))
            d+=1; b=edge; tail-=b
    th=[r[0] for r in data]
    jumps=[i for i in range(12701) if th[i+1]>th[i]+1]
    verify(all(th[d+1]-th[d] in (1,2) for d in range(12701)),'jump size')
    ranges=[]; tested=0
    for d,(m,edge,tail) in enumerate(data):
        if d<=699 or d%251==0 or d in (700,1009,1010,1899,1900,12699,12700,12701):
            verify(edge==C(m,d) and tail==direct(m,d) and direct(m-1,d)<(1<<d)<=tail,('direct tail',d))
            tested+=1
        n=m+1
        prev=edge*d//(m-d+1)
        edge+=prev; tail=2*tail+prev
        if d<500: continue
        if d<=699: ok=650<=n<=910 and 768*n<1000*d<771*n and 1000*(1<<d)<325*edge and 1422*edge<1000*tail
        elif d<=1009: ok=900<=n<=1320 and 1533*n<2000*d and 500*d<387*n and 1000*(1<<d)<336*edge and 7*edge<5*tail
        elif d<=1899: ok=1300<=n<=2500 and 96*n<125*d and 500*d<387*n and 1000*(1<<d)<333*edge and 7*edge<5*tail
        elif d<=12699: ok=2450<=n<=16500 and 77*n<100*d and 500*d<387*n and 250*(1<<d)<82*edge and 7*edge<5*tail
        else: ok=16384<=n and 193*n<250*d and 500*d<387*n and 250*(1<<d)<81*edge and 7*edge<5*tail
        verify(ok,('asymptotic inequalities',d))
    for a,b in [(0,56),(57,286),(287,499),(500,699),(700,1009),(1010,1899),(1900,12699),(12700,12700)]:
        ranges.append([a,b,th[a],th[b],sum(a<=d<=b for d in jumps)])
    def items(file, name):
        match=re.search(r'def '+name+r' : List ℕ :=\s*\[([\d,\s]+)\]',s[file])
        return list(map(int,match.group(1).split(',')))
    groups=[items('Exhaustion',name+'Cases') for name in ('first','middle','last')]
    grid=sum(groups,[]); batch=items('BatchSelection','batchDepths')
    verify([50,53,56]+grid==[d for d in jumps if 50<=d<287], 'snapshot jumps')
    verify(items('LastThirteen','cases')==[70,73,76,79,80,83,86,87,90,93,97,100,107],'historical cases')
    verify(th[80]==th[79]+1 and th[87]==th[86]+1,'nonjump transfers')
    verify(grid==[d for d in jumps if 57<=d<287],'grid jumps')
    verify(batch==[d for d in jumps if 287<=d<500],'batch jumps')
    for name,group in zip(('FirstGroup','MiddleGroup','LastGroup'),groups):
        verify([int(k) for k in re.findall(r'exact Fixed(\d+)\.one\1\b',s[name])]==group,('cases',name))
    verify(list(map(int,re.findall(r'exact Batch\.ready(\d+)',s['BatchSelection'])))==batch,'batch cases')
    for d in grid:
        n=th[d]+1
        verify(f'theorem tree{d} : Embeds {d} {n} :=' in s[f'Proved{d}'],('tree',d))
        verify(f'theorem one{d} : dimension {d} ≤ threshold {d} + 1' in s[f'Proved{d}'],('one',d))
    boxes=re.findall(r'block box (\d+) \[([\d,]+)\]',s['LineBounds'])
    verify(len(boxes)==10 and [int(k) for k,_ in boxes]==list(range(500,700,20)),'boxes')
    for k,nums in boxes:
        verify(list(map(int,nums.split(',')))==[m+1 for m in th[int(k):int(k)+20]],('dimensions',k))
    cuts=0
    for name,source in s.items():
        for d,n in re.findall(r'\bthreshold (\d+) = (\d+)\b',source):
            verify(th[int(d)]==int(n),('literal',name,d,n)); cuts+=1
    exact={}
    for d in (14,87,97):
        n=th[d]; total=direct(n,d); missing=direct(n-2,d)+(direct(n-4,d-1) if d==97 else 0)
        verify(total-missing<1<<d,('exclusion',d))
        exact[d]=[n,total,missing,(1<<d)+missing-total]
    with (out/'thresholds.csv').open('w',newline='') as f:
        rows=csv.writer(f); rows.writerow(['d','threshold','threshold_d_plus_1_minus_threshold_d','jump'])
        for d in range(12701): rows.writerow([d,th[d],th[d+1]-th[d],int(th[d+1]>th[d]+1)])
    return th,grid,batch,dict(direct_checks=tested,literal_thresholds=cuts,ranges=ranges,jumps=len(jumps),
                                grid=grid,batch=batch,exclusions=exact,group_sizes=list(map(len,groups)))

def unpack(chunk,w,size):
    """Decode the little-endian packed words eight at a time."""
    value=int(chunk,16)
    verify(value.bit_length()<=size*w,'packed block exceeds width')
    buf=value.to_bytes((size*w+7)//8,'little')
    mask=(1<<w)-1
    out=array('I')
    for j in range(0,len(buf),w):
        k=int.from_bytes(buf[j:j+w],'little')
        for i in range(8):
            out.append(k&mask); k>>=w
    return out[:size]

def small_tables(s,th):
    results={}
    for mod,ds in [('Small',range(1,13)),('Extra13',[13]),('Pair7',[7]),('Pair10',[10]),('Pair13',[13])]:
        for d in ds:
            n=th[d]; tbl=1<<(d+1)
            def read(key): return re.search(r'def '+key+str(d)+r' : ℕ := (0x[0-9a-f]+)',s[mod]).group(1)
            labels=unpack(read('T'),n,tbl)
            inverse=unpack(read('J'),d+1,1<<n)
            verify(len(set(labels[1:]))==tbl-1,('collision',mod,d))
            for i in range(1,tbl):
                v=labels[i]; parent=labels[i//2]
                verify(inverse[v]==i and (i==1 or (v!=parent and v&parent==parent)),('edge',mod,d,i))
            if mod.startswith('Pair'):
                verify(list(labels[4:8])==[5,9,6,10],('pair',d))
            results[f'{mod}/{d}']=tbl-1
    # Independently derive a sufficient dimension for every d<=58 using just concatenation and two shifts.
    dims=list(th[:14])
    for d in range(14,59):
        candidates=[dims[k]+dims[d-k] for k in range(1,d)]
        if d>=16: candidates.append(dims[d-15]+20)
        if d>=19: candidates.append(dims[d-18]+24)
        dims.append(min(candidates))
        verify(dims[d]<=th[d]+1,('small depth',d))
    return dict(used_vertices=results,upper_0_58=dims)

def select_tree(leaves,bit):
    if len(leaves)==1: return leaves[0]
    half=len(leaves)//2
    return f'(if ((i >>> {bit}) % 2 == 0) then {select_tree(leaves[:half],bit-1)} else {select_tree(leaves[half:],bit-1)})'

def block_table(s,d,n):
    root='T'+str(d); raw=s[root+'Data']
    pieces=[raw] if d==16 else [v for k,v in s.items() if k.startswith(root+'Data') and k!=root+'Data']
    groups={}; widths={}
    for piece in pieces:
        for name,sw,expr in re.findall(r'def (\w+) \(i:ℕ\) : ℕ :=\s*get (\d+) (.+) \(i%1024\)',piece):
            key=name.rstrip('0123456789'); part=int(name[len(key):] or '0')
            words=re.findall(r'0x[\da-f]+',expr)
            h=len(words).bit_length()-1
            verify(len(words)==1<<h and expr==select_tree(words,h+9),('block selector',name))
            a=array('I'); w=int(sw)
            for chunk in words: a.extend(unpack(chunk,w,1024))
            groups.setdefault(key,{})[part]=a
            verify(widths.setdefault(key,w)==w,('width',key))
    data={}
    for key,sub in groups.items():
        if d==19:
            leaves=[f'({key}{i} i)' for i in range(len(sub))]
            expr=select_tree(leaves,17+(len(sub).bit_length()-1))
            verify(f'def {key} (i:ℕ) : ℕ := '+expr+'\n' in raw,('selector',key))
        a=array('I')
        for i in range(len(sub)): a.extend(sub[i])
        data[key]=a
    T,edge,E,H,S,J,Sx,Jx=(data[x] for x in ('T','edge','E','H','S','J','Sx','Jx'))
    size=1<<(d+1); chunks=size//1024
    verify(len(T)==len(edge)==size and len(E)==len(H)==size//2 and T[0]==T[1]==0,('size',root))
    checks=s['T16Checks'] if d==16 else '\n'.join(s[f'T19Part{i:02}'] for i in range(32))
    rows=re.findall(r'theorem c(\d+) : chunk (\d+) (\d+) raw (\d+) = true := by decide \+kernel',checks)
    verify([tuple(map(int,row)) for row in rows]==[(i,n,d,i) for i in range(chunks)],('coverage',root))
    verify([int(i) for i in re.findall(r'· exact c(\d+)\b',s[root])]==list(range(chunks)),('consumption',root))
    verify(f'apply chunks_suffice (k:={chunks})' in s[root],('chunk count',root))
    def mix(x):
        if d==16: u=(x*7714231)%8388608; return u^(u>>12)
        u=(x*78252413)%134217728; return u^(u>>14)
    def inv(x):
        if d==16: return J[((x>>15)+S[x%32768])%262144]
        x=mix(x); return J[((x>>18)+S[x%262144])%2097152]
    def back(x):
        x=mix(x)
        if d==16: return Jx[((x>>15)+Sx[x%32768])%131072]
        return Jx[((x>>17)+Sx[x%131072])%1048576]
    used=bytearray(1<<(n-3))
    for i in range(1,size):
        x=T[i]
        verify(x<(1<<n) and inv(x)==i and not (used[x>>3]&(1<<(x&7))),('vertex',root,i))
        used[x>>3]|=1<<(x&7)
        if i>1:
            y=T[i//2]; bit=edge[i]
            verify(bit<n and y!=x and y|(1<<bit)==x,('unit edge',root,i))
    fibers=Counter(); gains=Counter()
    for k,z in enumerate(E):
        i=k+size//2; x=T[i]
        verify(z<(1<<n) and z!=x and z&x==x and H[k]<=1 and back(2*z+H[k])==i,('extension',root,i))
        fibers[z]+=1; gains[bin(x^z).count('1')]+=1
    verify(max(fibers.values())<=2,'extension collision')
    return dict(depth=d,dimension=n,chunks=chunks,vertices=size-1,leaves=size//2,fiber_counts=Counter(fibers.values()),
                extension_gains=gains,widths=widths)

def main():
    if not __debug__:
        raise RuntimeError('Do not disable Python assertions')
    sources = checkout()
    with tempfile.TemporaryDirectory(prefix='tree-numeric-') as temp:
        tmp = Path(temp)
        inspect(sources, tmp)
        s = {k[10:]:v for k,v in sources.items() if k.startswith('TreeAudit.')}
        th, grid, batch, _ = thresholds(s, tmp)
        print('Source graph, thresholds and jumps passed.', flush=True)
        small_tables(s, th)
        for depth, n in [(16,22),(19,26)]:
            table = block_table(s, depth, n)
            print('Table',depth,table['vertices'],'vertices verified', flush=True)
        finite.audit(s, th, grid, batch)
    print('Independent integer checks passed. Lean was not invoked.')

if __name__ == '__main__':
    main()
