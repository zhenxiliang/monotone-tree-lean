"""Independent checks against the original public conjecture. Python standard library only."""
from pathlib import Path
from math import comb
import re

ROOT = Path(__file__).resolve().parents[1]


def check(test, msg):
    if not test:
        raise ValueError(msg)


def tail(n, d):
    return sum(comb(n, i) for i in range(d, n + 1))


def thresholds(last):
    # Read off every first passing n from complete binomial rows.
    # G(n,d) = G(n,d+1) + comb(n,d), independent of Lean's Sweep.scan.
    t = {}
    for n in range(2 * last + 1):
        total = 0
        for k in range(n, -1, -1):
            total += comb(n, k)
            if k <= last and total >= 1 << k:
                t.setdefault(k, n)
        if len(t) == last + 1:
            break
    check(len(t) == last + 1, 'missing threshold')
    return t


def lean_list(source, name):
    found = re.search(r'def\s+' + name + r'\s*:\s*List ℕ\s*:=\s*\[([\d,\s]+)\]', source)
    check(found, 'missing list ' + name)
    return list(map(int, found.group(1).split(',')))


def verify_tree(labels, d, n):
    last = 2 ** (d + 1)
    check(len(labels) == last, 'table length')
    check(all(0 <= x < 1 << n for x in labels[1:]), 'range')
    check(len(set(labels[1:])) == last - 1, 'global injection')
    for child in range(2, last):
        p, q = labels[child // 2], labels[child]
        check(p != q and (p & q) == p, 'bad edge at ' + str(child))
    print(f'T_{d} in C_{n}: {last - 1} distinct labels and {last - 2} strict edges')


def packed(source, d, n):
    value = int(re.search(r'def T' + str(d) + r' : ℕ := (0x[\da-fA-F]+)', source).group(1), 16)
    labels = [(value >> (n * i)) & ((1 << n) - 1) for i in range(2 ** (d + 1))]
    verify_tree(labels, d, n)
    return labels


def concatenate(labels, d, n):
    # Heap index is the word prefixed by a single leading 1.
    result = [None]
    for i in range(1, 2 ** (2 * d + 1)):
        r = max(0, i.bit_length() - 1 - d)
        head, suffix = i >> r, (1 << r) | (i & ((1 << r) - 1))
        result.append((labels[head] << n) | labels[suffix])
    return result


def check_appendix(groups, batch):
    """Compare both tables in Appendix A with the checked Lean declarations."""
    tex = (ROOT / 'paper' / 'proof-zh.tex').read_text(encoding='utf-8')
    appendix = tex.split(r'\label{indexpage}', 1)[1].split(r'\clearpage', 1)[0]
    tables = re.findall(r'\\begin\{tabular\}.*?\\end\{tabular\}', appendix, re.S)
    check(len(tables) == 2, 'expected two tables in Appendix A')
    fields = re.split(r'\\texttt\{(?:First|Middle|Last)Group\}', tables[0])[1:]
    check(len(fields) == len(groups), 'incorrect group count in Appendix A')
    for field, expected in zip(fields + [tables[1]], groups + [batch]):
        actual = [int(n) for row in re.findall(r'\$([^$]+)\$', field)
                  for n in re.findall(r'[0-9]+', row)]
        check(actual == expected, 'manuscript and formal depth tables differ')
    print('Appendix A agrees with both Lean lists and the independently computed jumps.')


def main():
    small, grid, batch = [(ROOT / 'TreeAudit' / (name + '.lean')).read_text(encoding='utf-8')
                          for name in ('Small', 'Exhaustion', 'BatchSelection')]
    t = thresholds(500)
    check(t[0] == 0 and t[2] == 3 and t[14] == 19, 'unexpected thresholds')
    print('Boundary pairs (d, threshold)', [(d, t[d]) for d in
          (0, 1, 2, 14, 56, 57, 58, 59, 60, 286, 287, 288, 289, 496, 499, 500)])
    groups = [lean_list(grid, name) for name in ('firstCases', 'middleCases', 'lastCases')]
    print('Grid group sizes', list(map(len, groups)))
    for a, b, depths in ((57, 287, sum(groups, [])), (287, 500, lean_list(batch, 'batchDepths'))):
        needed = [d for d in range(a, b) if t[d + 1] > t[d] + 1]
        check(needed == depths, f'missing or extra jump cases in [{a},{b})')
        print(f'[{a},{b}): all {len(needed)} jumps match, {b-a-len(needed)} transfers')
    check_appendix(groups, lean_list(batch, 'batchDepths'))
    for n in (17, 18, 19):
        print(f'G({n},14) = {tail(n, 14)}')
    avail = tail(19, 14) - tail(17, 14)
    check(avail < 2 ** 14, 'root obstruction')
    print(f'Root obstruction {avail} < {2 ** 14}')
    packed(small, 2, 3)
    tree7 = packed(small, 7, 10)
    verify_tree(concatenate(tree7, 7, 10), 14, 20)
    print('All independent checks passed.')


if __name__ == '__main__':
    main()
