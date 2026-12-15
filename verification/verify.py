#!/usr/bin/env python3
"""Exact replay from explicit prior, policies, and utility tables. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product

L, M, H = range(3)
ZERO, ONE = Q(0), Q(1)


def check_policy(p):
    for row in p:
        assert sum(row) == 1 and min(row) >= 0
        assert all(isinstance(x, Q) for x in row)


def build(n, clauses):
    # Rows 0, 1 and i+2 represent the reference, switch and variable i.
    T = 2*n + len(clauses) + 1
    w = [[ZERO]*T for _ in range(n+2)]
    w[0] = [ONE]*T
    w[1][0] = Q(2)
    for i in range(n):
        w[i+2][2*i+1:2*i+3] = [Q(2), ONE]
    for offset, triple in enumerate(clauses, 2*n+1):
        for i in triple:
            w[i+2][offset] += Q(1, 3)
        w[1][offset] = Q(1, 3)
    d = list(map(sum, w))
    D = sum(d)
    assert min(d) > 0 and D == 5*n + Q(7, 3)*len(clauses) + 3
    prior = [v/D for v in d]
    tester = [[v/b for v in row] for row, b in zip(w, d)]
    check_policy([prior, *tester])
    # receiver, first sender, second sender
    pay = [((19, 0, -21), (0, 1, 0), (0, 0, 0))]
    pay.extend([((-20, 0, 20), (0, 0, 0), (0, 1, 1))]*(n+1))
    return prior, tester, pay, D


def split(T, n, b=None, delta=ONE):
    def vector(a, z):
        row = [ZERO]*T
        row[z], row[2] = a, ONE-a
        return row
    given = [vector(a, 0) for a in [ONE, ZERO] + [ONE]*n]
    if b is None:
        return given
    alt = [vector(a, 1) for a in [ONE, Q(1, 2)] + [Q(1, 1+int(x)) for x in b]]
    return [[(1-delta)*x+delta*y for x, y in zip(g, a)] for g, a in zip(given, alt)]


def evaluate(game, p, q=None):
    """Compute the exact min and max payoff of each sender across all ties."""
    prior, tester, pay, _ = game
    if q is None:
        q = tester
    check_policy(p)
    check_policy(q)
    cells = {}
    for r, px, qx, utilities in zip(prior, p, q, pay, strict=True):
        for z, u in enumerate(px):
            if not u:
                continue
            for t, v in enumerate(qx):
                if not v:
                    continue
                mass = r*u*v
                block = cells.setdefault((z, t), [[ZERO]*3 for _ in range(3)])
                for row, values in zip(block, utilities):
                    for a, value in enumerate(values):
                        if value:
                            row[a] += mass*value
    result = [[ZERO, ZERO], [ZERO, ZERO]]
    ties = 0
    for receiver, sender1, sender2 in cells.values():
        winners = [a for a, value in enumerate(receiver) if value == max(receiver)]
        ties += len(winners) > 1
        for acc, row in zip(result, (sender1, sender2)):
            values = [row[a] for a in winners]
            acc[0] += min(values)
            acc[1] += max(values)
    return result, ties


def intersect(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


def exact_one_gadget():
    """Check the existential projection of the reduction from one OR clause."""
    bits = (0, 1)
    assert [(f, t) for f, t in product(bits, repeat=2) if 2*f + t == 1] == [(0, 1)]
    for x, nx in product(bits, repeat=2):
        assert (x + nx == 1) == (x != nx)
    for literals in product(bits, repeat=3):
        completions = 0
        for aux in product(bits, repeat=6):
            selectors, slack = aux[:3], aux[3:]
            if sum(selectors) != 1:
                continue
            if all(s + 1 - x + d == 1 for x, s, d in zip(literals, selectors, slack)):
                completions += 1
        assert completions == sum(literals)
    print("Exact-one encoding passed all 8 literal patterns and 64 auxiliary tuples per pattern.")


def intervals():
    # Closed rational outer boxes for *all real* signal ratios.
    unit = Q(19, 20), Q(21, 20)
    half = tuple(v/2 for v in unit)
    assert not intersect(half, unit)
    accepted = []
    for pattern in product(range(2), repeat=3):
        spans = [half] + [(unit, half)[i] for i in pattern]
        projected = tuple(sum(side)/3 for side in zip(*spans))
        if intersect(projected, unit):
            accepted.append(pattern)
        else:
            assert projected[1] < unit[0] or unit[1] < projected[0]
    assert accepted == [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
    print("Closed bands disjoint. Compatible triple patterns", accepted)


def run_case(n, clauses):
    game = build(n, clauses)
    prior, q, _, D = game
    T = len(q[0])
    K = n+len(clauses)
    base = split(T, n)
    vals, ties = evaluate(game, base)
    assert ties == 0 and vals == [[K/D]*2, [1-prior[0]]*2]
    count = 0
    for b in product((0, 1), repeat=n):
        if all(sum(b[i] for i in c) == 1 for c in clauses):
            count += 1
            for delta in (ONE, Q(1, 997)):
                alt = split(T, n, b, delta)
                v, ties = evaluate(game, alt)
                assert ties == 0 and v[0] == [(K+delta)/D]*2
                assert v[1][1] <= 1-prior[0]
    return count


def stress():
    example = build(3, [(0, 1, 2)])
    q = example[1]
    assert example[0] == [Q(x, 61) for x in (24, 7, 10, 10, 10)]
    assert evaluate(example, split(len(q[0]), 3))[0][0] == [Q(12, 61)]*2
    assert evaluate(example, split(len(q[0]), 3, (1, 0, 0)))[0][0] == [Q(15, 61)]*2
    # Four distinct triples on four variables give a no-instance by counting.
    n = 4
    clauses = list(combinations(range(n), 3))
    assert run_case(n, clauses) == 0
    game = build(n, clauses)
    prior, q, _, D = game
    T = len(q[0])
    base = split(T, n)
    K = n + len(clauses)
    assert evaluate(game, base)[0][0] == [Q(24, 97)]*2
    # Force exact receiver ties at both ends of the middle interval.
    for val in [Q(19, 40), Q(21, 40), Q(19, 20)]:
        p = [row[:] for row in base]
        p[2][0], p[2][2] = val, 1-val
        v, ties = evaluate(game, p)
        assert ties > 0 and v[0][0] < v[0][1] <= K/D
    # All labels occupied, including multiple positive reference columns.
    for j in range(1, 25):
        weights = [[1+((w+3)*(t+7)*j + w*w + t) % 17 for t in range(T)]
                   for w in range(n+2)]
        p = [[Q(x, sum(row)) for x in row] for row in weights]
        v, _ = evaluate(game, p)
        assert v[0][1] <= K/D
        v, _ = evaluate(game, base, p)
        assert v[1][1] <= 1-prior[0]
    # A deliberate deviation by sender 2 that strictly reduces its payoff.
    q2 = [[ONE]+[ZERO]*(T-1) for _ in prior]
    q2[2] = [Q(1, 100), Q(99, 100)]+[ZERO]*(T-2)
    for w in range(3, len(prior)):
        q2[w] = [ZERO, ONE]+[ZERO]*(T-2)
    assert evaluate(game, base, q2)[0][1][1] < 1-prior[0]
    print("Four-variable obstruction passed. Tested endpoint ties, 48 dense deviations and a strict sender-2 loss.")


def coverage():
    """Independent opposing-sender game, with the positive y guard."""
    # The original formula is any subset of the eight full clauses on 3 variables.
    # Each sign triple denotes the signs that satisfy its clause.
    signs = list(product((0, 1), repeat=3))
    actions = list(product(range(4), (0, 1)))
    y = (3, 1)
    checked = 0
    for mask in range(1, 1 << len(signs)):
        original = [s for j, s in enumerate(signs) if (mask >> j) & 1]
        sat = any(all(any(a == v for a, v in zip(clause, b)) for clause in original)
                  for b in signs)
        markers = [{(i, 0), (i, 1)} for i in range(4)]
        states = markers + [set(enumerate(c)) | {y} for c in original] + [{(3, 0)}]
        n = len(states)
        # First sender separates three original markers, then pools the rest.
        given = 3 + max(sum(a in state for state in states[3:]) for a in actions)
        # Exactly four distinct actions suffice to maximize coverage, since using
        # extra actions never reduces the union and the alphabet has four labels.
        best = max(sum(not state.isdisjoint(selected) for state in states)
                   for selected in combinations(actions, 4))
        assert given == n-1 and best == given + sat
        checked += 1
    print(f"Opposing-sender reduction. Checked {checked} formulas against all four-action sets.")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    exact_one_gadget()
    intervals()
    yes = no = assignments = 0
    for n in range(1, 4):
        triples = list(combinations_with_replacement(range(n), 3))
        for m in range(4):
            for clauses in combinations_with_replacement(triples, m):
                k = run_case(n, clauses)
                yes += k > 0
                no += k == 0
                assignments += k
    print(f"Multisets with n=1..3, m=0..3, repetitions allowed. SAT {yes}, UNSAT {no}.")
    print(f"Checked {assignments} satisfying assignments, each at delta 1 and 1/997.")
    stress()
    coverage()
    print("PASS")


if __name__ == "__main__":
    main()
