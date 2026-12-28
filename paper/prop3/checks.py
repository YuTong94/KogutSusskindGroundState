"""Finite checks of signs, endpoint normalizations, and degree bookkeeping.

Run with Python 3.10+ and the standard library. None of the checks replaces
a uniform estimate or a proof concerning the nonlinear measure.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import cosh, factorial, prod, sinh, tanh
from random import Random

rng = Random(29311)


def rand():
    return complex(rng.uniform(-1, 1), rng.uniform(-1, 1))


def check_modes():
    # Resolve the spatial pair in a unitary basis, q = (ip, 0).
    # Channel 0 is longitudinal. Curl is ip times channel 1.
    worst = 0.0
    count = 0

    def compare(x, y):
        nonlocal worst, count
        err = abs(x - y) / max(abs(x), abs(y), 1)
        worst = max(worst, err)
        count += 1
        if err > 3e-11:
            raise AssertionError((c, p, x, y, err))

    for c, p in product([1 / 64, 1 / 10, 1 / 2], [0, 1e-4, 0.09, 1, 8, 37, 300]):
        w = c * p
        A = w / sinh(w) if w else 1
        G = tanh(w) / (2 * p) if w else c / 2
        B = 1 / cosh(w)
        q = 1j * p

        def S(t):
            return sinh(t * w) / sinh(w) if w else t

        def deriv(t):
            return A * cosh(t * w)

        for _ in range(20):
            X = [[rand(), rand()] for _ in range(4)]
            b = [rand() for _ in range(3)]
            J = [[X[j + 1][k] - X[j][k] - (q * b[j] if k == 0 else 0)
                  for k in (0, 1)] for j in range(3)]

            def electric(j, t, k):
                if k == 0:
                    return J[j][0]
                return deriv(t) * X[j + 1][1] - deriv(1 - t) * X[j][1]

            def magnetic(j, t):
                return q * (S(t) * X[j + 1][1] + S(1 - t) * X[j][1])

            # Differentiate the integrated boundary energy independently.
            def spatial(j, k):
                if k == 0:
                    return (J[j - 1][0] - J[j][0]) / c
                return A / c * (2 * cosh(w) * X[j][1] - X[j - 1][1] - X[j + 1][1])

            def temporal(j):
                return -q.conjugate() * J[j][0] / c

            def trace(j):
                return q * (G * spatial(j, 1) + B * (X[j - 1][1] + X[j + 1][1]) / 2)

            def mean(j, k):
                f = A * (J[j][k] + J[j - 1][k]) / 2
                if k == 0 and p:
                    f -= c / 2 * (1 - A) / p**2 * q * (temporal(j) + temporal(j - 1))
                return f

            for j in (1, 2):
                compare(trace(j), magnetic(j, 0))
                for k in (0, 1):
                    compare(mean(j, k) + c * spatial(j, k) / 2, electric(j - 1, 1, k))
                    compare(mean(j, k) - c * spatial(j, k) / 2, electric(j, 0, k))

            for t in (0, 0.001, 0.31, 0.5, 0.95, 1):
                compare(S(1 - t) * trace(1) + S(t) * trace(2), magnetic(1, t))
                for k in (0, 1):
                    y = S(1 - t) * (mean(1, k) - c * spatial(1, k) / 2)
                    y += S(t) * (mean(2, k) + c * spatial(2, k) / 2)
                    if k == 0 and p:
                        y -= c * (1 - S(1 - t) - S(t)) / p**2 * q * temporal(1)
                    compare(y, electric(1, t, k))
    print(f"{count} mode comparisons, maximum scaled error {worst:.3g}")


def check_orders():
    # Enumerate all connected outputs retained through j=4. For m vertices,
    # m-1 insertions are needed, and the remaining contractions are pairings.
    cases = 0
    for m in range(1, 5):
        for orders in product(range(1, 5), repeat=m):
            for pairs in range(5 - sum(orders)):
                j = sum(orders) + pairs
                degree = 2 * (m - 1 + pairs)
                assert j == 1 + sum(x - 1 for x in orders) + degree // 2
                for ji in orders:
                    assert degree <= 2 * (j - ji)
                    assert ji != j or (m == 1 and pairs == 0)
                for k in range(0, 11 - 2 * j):
                    assert k + degree + 2 <= 10
                    cases += 1
    assert min(100 * (j - 1) + 49 * (11 - 2 * j) for j in range(5)) == 439
    print(f"{cases} retained degree and contraction cases, smallest omitted power 4.39")


def axis_word(lengths):
    def knot(i):
        q, r = divmod(i, len(lengths))
        return q * sum(lengths) + sum(lengths[:r])

    return knot


def move(x, i, step=1):
    result = list(x)
    result[i] += step
    return tuple(result)


def curl(field, x, i, j):
    return field(x, i) + field(move(x, i), j) - field(move(x, j), i) - field(x, j)


def linear_step(field, length, knots, with_connectors=True):
    """Integer numerator of the word derivative. Denominator is length**4."""
    def anchor(u):
        return tuple(k(a) for k, a in zip(knots, u))

    def line(u, i, steps):
        if steps < 0:
            return -line(move(u, i, steps), i, -steps)
        return sum(field(move(u, i, d), i) for d in range(steps))

    def connector(u, s, t):
        return line(u, 0, s) + line(move(u, 0, s), 1, t)

    @lru_cache(None)
    def result(x, i):
        y, z = anchor(x), anchor(move(x, i))
        total = 0
        for s, t in product(range(1 - length, length), repeat=2):
            a = move(move(y, 0, s), 1, t)
            path = line(a, i, z[i] - y[i])
            if with_connectors:
                path += connector(y, s, t) - connector(z, s, t)
            total += (length - abs(s)) * (length - abs(t)) * path
        return total

    return result


def axis_weights(n, b, knot, j):
    """Both returned weights have denominator (n*b)**2."""
    phi, delta = defaultdict(int), defaultdict(int)
    for s, t in product(range(1-b, b), range(1-n, n)):
        w = (b-abs(s)) * (n-abs(t))
        x = knot(b*j + s) + t
        y = knot(b*(j+1) + s) + t
        phi[x] += w
        delta[x] += w
        delta[y] -= w
    psi, running = {}, 0
    for i in range(min(delta), max(delta)+1):
        running += delta[i]
        if running:
            psi[i] = running
    assert running == 0 and sum(phi.values()) == (n*b)**2
    assert max(phi.values()) <= 2*n*b and max(psi.values()) <= (n*b)**2
    return phi, psi


def check_readbacks():
    # Independent path sums on the cover, versus the two-tent Stokes formula.
    # The first two axes deliberately have different mean pitches.
    @lru_cache(None)
    def field(x, i):
        a, b, t = x
        return (a*b*(i+1) + 5*a*t + 13*b*b + 23*i*t + 71*i*a*a + 29*b*t) % 97 - 48

    count = 0
    for n, pitches in [(3, ()), (3, (2,)), (3, (2, 2)), (4, (3,))]:
        b = prod(pitches)
        K = n*b
        k0 = axis_word([n, n+1, n, n+1, n])
        k1 = axis_word([n+1, n+1, n, n])
        full = bare = field
        for index, l in enumerate((n,) + pitches):
            const = axis_word([l])
            knots = (k0, k1, const) if index == 0 else (const,)*3
            full = linear_step(full, l, knots)
            bare = linear_step(bare, l, knots, False)
        for point in [(0, 0, 0), (1, -1, -1), (-2, 1, 2)]:
            px, sx = axis_weights(n, b, k0, point[0])
            py, sy = axis_weights(n, b, k1, point[1])
            t0 = K*point[2]
            plane, interval = {t0: 1}, dict.fromkeys(range(t0, t0+K), 1)

            def weighted(xw, yw, tw, obs):
                return sum(a1*a2*a3*obs((x, y, t)) for (x, a1), (y, a2), (t, a3)
                           in product(xw.items(), yw.items(), tw.items()))

            for i, weights in enumerate([(sx, py, plane), (px, sy, plane), (px, py, interval)]):
                assert bare(point, i) == weighted(*weights, lambda x: field(x, i))
                count += 1
            for i, j, weights in [(0, 1, (sx, sy, plane)), (2, 0, (sx, py, interval)),
                                  (2, 1, (px, sy, interval))]:
                flux = weighted(*weights, lambda x: curl(field, x, i, j))
                assert curl(full, point, i, j) == curl(bare, point, i, j) == flux
                count += 1
    print(f"{count} exact composite link and flux identities on unequal grids")


def determinant(a):
    rows = [list(row) for row in a]
    det = Fraction(1)
    for j in range(len(a)):
        k = next(i for i in range(j, len(a)) if rows[i][j])
        if j != k:
            rows[j], rows[k] = rows[k], rows[j]
            det *= -1
        det *= rows[j][j]
        for i in range(j+1, len(a)):
            factor = rows[i][j] / rows[j][j]
            for r in range(j, len(a)):
                rows[i][r] -= factor * rows[j][r]
    return det


def check_stars():
    zero = (0, 0, 0)
    count = 0
    for l in [2, 3, 4, 5]:
        for e in product([0, 1], repeat=4):
            knots = (axis_word([l + e[0], l + e[1]]),
                     axis_word([l + e[2], l + e[3]]), axis_word([l]))
            matrix = []
            for col in range(6):
                def impulse(x, i):
                    if col//2 != i:
                        return 0
                    if col % 2:
                        return -int(move(x, i) == zero)
                    return int(x == zero)

                step = linear_step(impulse, l, knots)
                actual = []
                for row in range(6):
                    i = row//2
                    y = -step(move(zero, i, -1), i) if row % 2 else step(zero, i)
                    val = Fraction(y, l**4)
                    expected = Fraction(l-1, 2*l**(1+col//2)) if col < 4 else 0
                    if row == col:
                        expected += Fraction(l+1 if i < 2 else 2, 2*l**2)
                    elif row//2 == col//2 and i < 2:
                        expected -= Fraction(l-1, 2*l**2)
                    assert val == expected, (l, e, col, row, val, expected)
                    actual.append(val)
                matrix.append(actual)
            assert determinant(matrix) == Fraction(1, l**8)
            count += 1
    print(f"{count} exact six-link star matrices and determinants")


def check_differences():
    # A genuine floor-rule grid with one long interval to the left of zero.
    n = 128
    N1 = 32*n**5
    N = n*N1 + 1
    for b in [1, n, n**2, n**3, n**4]:
        def phi_numerator(u):
            # All other centers are too far away to hit u = -1 or 0.
            return sum((b-abs(i)) * max(n-abs(u - i*N//N1), 0) for i in [-1, 0, 1])
        K = n*b
        assert phi_numerator(0) == K
        assert phi_numerator(-1) == K-b
        assert Fraction((phi_numerator(0) - phi_numerator(-1))*phi_numerator(0), K) == b
    print("Exact M* scaled-difference example verified on floor-rule grids")


def check_integration():
    """Compare normalized IBP with the formal log of a Gaussian integral."""

    def times(p, q):
        result = defaultdict(Fraction)
        for (a, i, j), cx in p.items():
            for (b, k, l), cy in q.items():
                index = (a+b, i+k, j+l)
                if 2*index[0]+index[1]+index[2] <= 6:
                    result[index] += cx*cy
        return result

    def direct(terms):
        # Remove constants, then exponentiate before taking Gaussian moments.
        free = {key: val for key, val in terms.items() if key[1:] != (0, 0)}
        power = {(0, 0, 0): Fraction(1)}
        fluctuation = defaultdict(Fraction)
        for n in range(1, 7):
            power = times(power, free)
            for (a, i, j), u in power.items():
                if (i % 2) or (j % 2):
                    continue
                moment = prod(range(1, i, 2))*prod(range(1, j, 2))
                fluctuation[a+(i+j)//2, 0, 0] += u*(-1)**n*moment / factorial(n)
        answer = [terms.get((k, 0, 0), 0) for k in range(4)]
        power = {(0, 0, 0): Fraction(1)}
        for n in range(1, 4):
            power = times(power, fluctuation)
            for (k, i, j), u in power.items():
                answer[k] += (-1)**n*u/n
        return answer

    def by_parts(terms, right_first):
        @lru_cache(None)
        def visit(a, i, j):
            if 2*a+i+j >= 8:
                return {}
            if i == j == 0:
                return {(a, 0): Fraction(1)}
            # The output key records z and interpolation-parameter powers.
            x = int(i > 0 and (j == 0 or not right_first))
            y = 1-x
            rest = i*x+j*y-1
            result = defaultdict(Fraction)
            if rest:
                for key, val in visit(a+1, i-2*x, j-2*y).items():
                    result[key] += rest*val
            for (b, k, l), u in terms.items():
                slope = k*x+l*y
                if slope:
                    for (m, t), v in visit(a+1+b, i+k-2*x, j+l-2*y).items():
                        result[m, t+1] -= slope*u*v
            return result

        answer = [Fraction(0)]*4
        for index, u in terms.items():
            for (k, t), val in visit(*index).items():
                answer[k] += u*val/(t+1)
        return answer

    def variance_flow(terms):
        # The polynomial heat equation uses a second formal variable for
        # the variance. Only the derivatives needed at w = 0 are retained.
        def diff(poly, axis):
            out = {}
            for (i, j), val in poly.items():
                n = (i, j)[axis]
                if n:
                    out[i-1+axis, j-axis] = n*val
            return out

        table = {}
        for r in range(4):
            table[r, 0] = {(i, j): u for (a, i, j), u in terms.items()
                           if a == r and 2*a+i+j <= 6}
        for s in range(3):
            for r in range(3-s):
                out = defaultdict(Fraction)
                max_degree = 6-2*(r+s+1)
                for axis in (0, 1):
                    for ij, val in diff(diff(table[r, s], axis), axis).items():
                        out[ij] += val
                    for a, b in product(range(r+1), range(s+1)):
                        left = diff(table[a, b], axis)
                        right = diff(table[r-a, s-b], axis)
                        for (i, j), u in left.items():
                            for (k, l), v in right.items():
                                if i+j+k+l <= max_degree:
                                    out[i+k, j+l] -= u*v
                table[r, s+1] = {ij: u/(2*(s+1)) for ij, u in out.items()}
        return [sum(table[k-s, s].get((0, 0), 0) for s in range(k+1)) for k in range(4)]

    gen = Random(113)
    for _ in range(12):
        V = {(a, i, j): Fraction(gen.randint(-4, 4), gen.randint(1, 7))
             for a in range(4) for i in range(8-2*a) for j in range(8-2*a-i)}
        baseline = direct(V)
        assert baseline == by_parts(V, True) == by_parts(V, False) == variance_flow(V)
    print("12 test polynomials through z^3, both IBP orders and heat recursion agree with Gaussian log")


if __name__ == "__main__":
    check_modes()
    check_readbacks()
    check_stars()
    check_differences()
    check_orders()
    check_integration()
