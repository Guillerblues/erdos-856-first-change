"""Independent exact checks of the first change. Requires Python 3.10+, no packages.

Part 1 finds the threshold T for k = 3, ..., 10. It enumerates every product of k - 2
distinct primes that could be critical at the claimed T and records where each one crosses.
Part 2 solves the original optimization problem from its definition for small N. It lists
all forbidden k-tuples and searches for the lightest set of integers that meets them all.
All arithmetic uses integers or fractions.
"""

from fractions import Fraction
from itertools import combinations
from math import isqrt, lcm, prod

# k, threshold T, the integer x that is replaced
TABLE = [
    (3, 35, 7),
    (4, 385, 77),
    (5, 5005, 1001),
    (6, 85085, 17017),
    (7, 1616615, 323323),
    (8, 37182145, 7436429),
    (9, 1078282205, 215656441),
    (10, 30898362495, 111546435),
]


def primes_up_to(n):
    flags = bytearray([1]) * (n + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes(len(range(p * p, n + 1, p)))
    return [p for p in range(2, n + 1) if flags[p]]


def products(ps, r, limit, start=0, value=1):
    """Products of r distinct primes from ps that do not exceed value * limit."""
    if r == 0:
        yield value
        return
    for i in range(start, len(ps)):
        if ps[i] ** r > limit:
            return
        yield from products(ps, r - 1, limit // ps[i], i + 1, value * ps[i])


def crossings(k, bound):
    """Pairs (x, x * q) with x * q <= bound, where q is the prime at which the sum of 1/p
    over primes p <= q not dividing x first exceeds 1. A critical x has q >= 5 because
    1/2 + 1/3 < 1, so x <= bound / 5. Squarefree x suffice for the least bound."""
    r = k - 2
    least = primes_up_to(100)[:r]
    ps = primes_up_to(max(bound // 5 // prod(least[:-1]), bound // prod(least)))
    count, found = 0, []
    for x in products(ps, r, bound // 5):
        count += 1
        a, b = 0, 1
        for p in ps:
            if x * p > bound:
                break
            if x % p:
                a, b = a * p + b, b * p
                if a > b:
                    found.append((x, x * p))
                    break
    return count, found


def check_thresholds():
    for k, t, x in TABLE:
        count, found = crossings(k, t)
        assert found == [(x, t)], (k, found)
        q = t // x
        added = [p for p in primes_up_to(q) if x % p]
        gain = (sum(Fraction(1, p) for p in added) - 1) / x
        assert gain > 0
        print(f"k={k:2}  T={t:<12} x={x:<10} q={q:<4} multiples added={len(added):<3}"
              f" gain={float(gain):.4g}  products examined={count}", flush=True)
    gains = {k: (sum(Fraction(1, p) for p in primes_up_to(t // x) if x % p) - 1) / x
             for k, t, x in TABLE}
    assert gains[3] == Fraction(1, 210) and gains[4] == Fraction(1, 2310)
    first = [5 * prod(primes_up_to(100)[3 : k + 1]) for k in range(3, 11)]
    assert [t for _, t, _ in TABLE[:7]] == first[:7] and TABLE[7][1] < first[7]


def omega(n):
    return sum(1 for p in primes_up_to(n) if n % p == 0)


def optimum(k, n):
    """All maximizers and the maximum, by minimum-weight deletion from {1, ..., n}."""
    den = lcm(*range(1, n + 1))
    w = {i: den // i for i in range(1, n + 1)}
    edges = [frozenset(c) for c in combinations(w, k)
             if len({lcm(a, b) for a, b in combinations(c, 2)}) == 1]
    best, solutions = sum(w.values()) + 1, set()

    def search(remaining, gone, loss):
        nonlocal best, solutions
        if not remaining:
            if loss < best:
                best, solutions = loss, set()
            if loss == best:
                solutions.add(frozenset(w.keys() - gone))
            return
        # Disjoint tuples each cost at least their cheapest member. Ties are kept.
        used, bound = set(), loss
        for edge in remaining:
            if used.isdisjoint(edge):
                bound += w[max(edge)]
                if bound > best:
                    return
                used |= edge
        for v in sorted(remaining[0], reverse=True):
            if loss + w[v] <= best:
                search([e for e in remaining if v not in e], gone | {v}, loss + w[v])

    search(edges, set(), 0)
    return solutions, Fraction(sum(w.values()) - best, den)


def base_set(k, n):
    return frozenset(i for i in range(1, n + 1) if omega(i) != k - 1)


def check_definition():
    values = {}
    for n in range(46):
        expected = base_set(3, n)
        if 35 <= n <= 41:
            expected = (expected - {7}) | {14, 21, 35}
        solutions, values[n] = optimum(3, n)
        assert solutions == {expected}, (3, n)
    assert values[35] - values[34] == Fraction(1, 210)
    print("k=3: maximizers and uniqueness from the definition, 0 <= N <= 45")
    for n in range(41):
        assert optimum(4, n)[0] == {base_set(4, n)}, (4, n)
    print("k=4: maximizers and uniqueness from the definition, 0 <= N <= 40")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the assertions are active.")
    check_thresholds()
    check_definition()
