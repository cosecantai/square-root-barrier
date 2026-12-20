"""Exact finite checks for 'Beyond the Square-Root Barrier: Sharp Coefficient Inequalities and Extremal Rooted Forests'.
Run with Python 3.10 or later. Only the standard library is needed.
"""

from math import comb, prod
from collections import defaultdict
from itertools import combinations, combinations_with_replacement


def multiply(p, q):
    ans = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            ans[i + j] += a * b
    return ans


def elementary(xs):
    p = [1]
    for x in xs:
        p = multiply(p, [1, x])
    return p


def allows_move(t, m, bound, down):
    """Scan each m-submultiset for the alternating pattern."""
    for a in combinations(t, m):
        if (down and a[0] == 0) or ((m % 2 == 0) == down and a[-1] == bound):
            continue
        start = 1 if down else 0
        if all(a[i] < a[i + 1] for i in range(start, m - 1, 2)):
            return True
    return False


def shifted_gap(lo, hi, m, bound):
    """Check the exact expansion at -1/B and the binomial upper envelope.
    Multiplying by B**(n-m) keeps every calculation integral.
    """
    n = len(lo) - 1
    gap = [b - a for a, b in zip(lo[m:], hi[m:])]
    if not gap:
        return
    scale = bound ** (n - m)
    coeff = [
        sum(
            (-1) ** (k - j) * comb(k, j) * gap[k] * bound ** (n - m - k)
            for k in range(j, n - m + 1)
        )
        for j in range(n - m + 1)
    ]
    assert min(coeff) >= 0 and sum(coeff) == gap[0] * scale
    for k, value in enumerate(gap):
        if k < n - m:
            assert (k + 1) * gap[k + 1] <= bound * (n - m - k) * value
        assert value <= gap[0] * comb(n - m, k) * bound**k
        assert scale * value == bound**k * sum(
            comb(j, k) * coeff[j] for j in range(k, n - m + 1)
        )


def compare(lo, hi, m, bound):
    assert len(lo) == len(hi)
    assert lo[:m] == hi[:m]
    shifted_gap(lo, hi, m, bound)
    assert all(a <= b for a, b in zip(lo, hi))
    if lo != hi:
        assert all(lo[j] < hi[j] for j in range(m, len(hi)) if hi[j])
    for j in range(1, len(hi)):
        delta = hi[j] * lo[j - 1] - lo[j] * hi[j - 1]
        assert delta >= 0
        if lo != hi and j >= m and hi[j] and lo[j - 1]:
            assert delta > 0


def grid_checks():
    # Use only fibers containing a certified extremizer. A grid minimum
    # need not coincide with the minimum over the full real interval.
    for m in range(2, 6):
        bound, n = 8, 9
        fibers = defaultdict(list)
        for v in combinations_with_replacement(range(bound + 1), n):
            key = tuple(sum(x**j for x in v) for j in range(1, m))
            fibers[key].append(v)
        counts = [0, 0]
        for group in fibers.values():
            if len(group) < 2:
                continue
            polys = [elementary(t) for t in group]
            for down in (True, False):
                candidates = [
                    i for i, t in enumerate(group) if not allows_move(t, m, bound, down)
                ]
                assert len(candidates) <= 1
                if not candidates:
                    continue
                ex = polys[candidates[0]]
                for p in polys:
                    if ex != p:
                        if down:
                            compare(ex, p, m, bound)
                        else:
                            compare(p, ex, m, bound)
                        counts[int(down)] += 1
        print("m =", m, "lower/upper comparisons:", counts[1], counts[0])


def laplacian_coefficients(n, edges):
    # Newton's identities applied to exact traces of powers of the Laplacian.
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    mat = [[int(i == j) for j in range(n)] for i in range(n)]
    traces, coeff = [0], [1]
    for k in range(1, n + 1):
        mat = [
            [len(row) * mat[i][j] - sum(mat[l][j] for l in row) for j in range(n)]
            for i, row in enumerate(neighbors)
        ]
        traces.append(sum(mat[i][i] for i in range(n)))
        total = sum((-1) ** (i - 1) * traces[i] * coeff[k - i] for i in range(1, k + 1))
        assert total % k == 0
        coeff.append(total // k)
    return coeff


def rooted_counts(n, edges):
    """Enumerate edge sets and root choices directly for the twelve-vertex example."""
    counts = [0] * (n + 1)
    for k in range(n):
        for subset in combinations(edges, k):
            sizes = [1] * n
            parent = list(range(n))

            def root(v):
                while parent[v] != v:
                    v = parent[v]
                return v

            for a, b in subset:
                u, v = root(a), root(b)
                if u == v:
                    break
                parent[u] = v
                sizes[v] += sizes[u]
            else:
                counts[k] += prod(sizes[i] for i in range(n) if parent[i] == i)
    return counts


def graph_checks():
    # Six-prism and 2 K_{3,3}.
    prism = [(i + 6 * j, (i + 1) % 6 + 6 * j) for i in range(6) for j in range(2)]
    prism += [(i, i + 6) for i in range(6)]
    actual = laplacian_coefficients(12, prism)
    benchmark = elementary([0] * 2 + [3] * 8 + [6] * 2)
    blocks = [(j + a, j + b) for j in (0, 6) for a in range(3) for b in range(3, 6)]
    assert actual == rooted_counts(12, prism)
    assert benchmark == rooted_counts(12, blocks)
    compare(benchmark, actual, 4, 6)
    assert actual[4] - benchmark[4] == 24
    print("2 K_{3,3}:", benchmark, "\nSix-prism:", actual)

    # Every circulant on 12, 16, 18, 20 and 24 vertices with the required order.
    counts = [0, 0]
    for n in (12, 16, 18, 20, 24):
        for length in range(1, n // 2 + 1):
            for steps in combinations(range(1, n // 2 + 1), length):
                directions = set(steps) | {n - s for s in steps}
                d = len(directions)
                triangles = any(
                    (a + b) % n in directions for a in directions for b in directions
                )
                test3 = n % (d + 1) == 0
                test4 = n % (2 * d) == 0 and not triangles
                if not (test3 or test4):
                    continue
                edges = [
                    (i, j)
                    for i in range(n)
                    for j in range(i + 1, n)
                    if j - i in directions
                ]
                actual = laplacian_coefficients(n, edges)
                if test3:
                    r = n // (d + 1)
                    compare(elementary([0] * r + [d + 1] * (n - r)), actual, 3, 2 * d)
                    counts[0] += 1
                if test4:
                    r = n // (2 * d)
                    compare(
                        elementary([0] * r + [d] * (n - 2 * r) + [2 * d] * r),
                        actual,
                        4,
                        2 * d,
                    )
                    counts[1] += 1
    print("Circulant comparisons for m = 3, 4:", *counts)


def count_cycles(n, edges, m):
    """Count simple unoriented m-cycles by fixing the least vertex."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    def extend(path):
        if len(path) == m:
            return int(path[0] in adj[path[-1]] and path[1] < path[-1])
        return sum(
            extend(path + [v]) for v in adj[path[-1]] if v > path[0] and v not in path
        )

    return sum(extend([u]) for u in range(n))


def moore_checks():
    def petersen(n):
        return (
            [(i, (i + 1) % n) for i in range(n)]
            + [(n + i, n + (i + 2) % n) for i in range(n)]
            + [(i, n + i) for i in range(n)]
        )

    def incidence(n):
        return [(i, n + (i + a) % n) for i in range(n) for a in (0, 1, 3)]

    def cycle(n):
        return [(i, (i + 1) % n) for i in range(n)]

    def check(n, small, large, m):
        h = small + [(i + n, j + n) for i, j in small]
        for graph in (h, large):
            assert all(count_cycles(2 * n, graph, j) == 0 for j in range(3, m))
        lo = laplacian_coefficients(2 * n, h)
        hi = laplacian_coefficients(2 * n, large)
        compare(lo, hi, m, 2 * len(large) // n)
        gap = count_cycles(2 * n, h, m) - count_cycles(2 * n, large, m)
        assert hi[m] - lo[m] == 2 * gap > 0
        print(f"girth {m}, order {2*n}, first gap = {hi[m]-lo[m]}")

    # Two Petersen graphs versus a dodecahedral graph.
    check(10, petersen(5), petersen(10), 5)
    # Two Heawood graphs versus a cyclic bipartite graph on 28 vertices.
    check(14, incidence(7), incidence(14), 6)
    # Two m-cycles versus a 2m-cycle.
    for m in range(3, 13):
        check(m, cycle(m), cycle(2 * m), m)


def example():
    p = elementary([2, 2, 8, 11])
    q = elementary([1, 4, 6, 12])
    assert [a - b for a, b in zip(p, q)] == [0, 0, 2, -4, 64]

    def derivative(a):
        return [i * b for i, b in enumerate(a) if i]

    w = [a - b for a, b in zip(multiply(derivative(p), q), multiply(derivative(q), p))]
    assert w == [0, 4, 34, 72, 2888, 20096, 28800, 0]
    print("Wronskian:", w)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    example()
    moore_checks()
    graph_checks()
    grid_checks()
