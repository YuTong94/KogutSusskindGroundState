"""Finite stress tests for Theorem1Audit.tex (Python 3.10+, standard library).

All computations use toy sizes. These check transformations, normalizations
and error bookkeeping, and cannot prove the uniform estimates.
"""
from cmath import exp as cexp
from itertools import product
from math import acosh, comb, cos, cosh, exp, log, pi, sin, sinh, sqrt, tanh
from random import Random


def close(a, b, tol=3e-10):
    assert abs(a - b) <= tol * (1 + abs(a) + abs(b)), (a, b)


def det_int(rows):
    """Exact integer determinant by fraction-free elimination."""
    a = [list(r) for r in rows]
    n = len(a)
    assert all(len(r) == n for r in a)
    sign = prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            i = next(i for i in range(k + 1, n) if a[i][k])
            a[k], a[i], sign = a[i], a[k], -sign
        p = a[k][k]
        for i in range(k + 1, n):
            t = a[i][k]
            for j in range(k + 1, n):
                z, rem = divmod(p * a[i][j] - t * a[k][j], prev)
                assert rem == 0
                a[i][j] = z
        prev = p
    return sign * a[-1][-1]


def add(a, b, factor=1):
    return [x + factor * y for x, y in zip(a, b, strict=True)]


def move(v, i, k=1):
    return tuple(x + (k if j == i else 0) for j, x in enumerate(v))


def section_slots(n):
    """One-colour section with the bottom row, columns and temporal root removed."""
    return [(v, i) for v in product(*map(range, n)) for i in range(3)
            if not ((i == 0 and v[1] == 0 and v[0] < n[0] - 1)
                    or (i == 1 and v[1] < n[1] - 1)
                    or (i == 2 and v[:2] == (0, 0)))]


def test_quotient(spatial, twist, periods=2):
    """Full quotient map on one real colour, d=2, with unequal lengths allowed.

    Apply to all section columns, then all unrestricted link columns.
    The final column is a random combination of all redundant parameters.
    Its image must be zero, even at the seam. Keep integer coefficients
    times 16 until the determinant has been checked.
    """
    n = (spatial, spatial, 2*periods)
    parent = (2, 2, periods)
    grid = list(product(*map(range, n)))
    anchors = list(product(*map(range, parent)))
    slots = section_slots(n)
    links = [(v, i) for v in grid for i in range(3)]
    size = 2 * len(grid)
    assert len(slots) == size
    zero = [0] * (size + len(links) + 1)
    rng = Random(933 + spatial)
    phi = {v: (rng.randint(-9, 9) if v[:2] != (0, 0) else 0) for v in grid}
    shifts = [rng.randint(-9, 9) for _ in range(n[2])]

    def norm(v, shape=n):
        return tuple(x % l for x, l in zip(v, shape, strict=True))

    def factor(v, shape=n):
        return twist if (v[2] // shape[2]) % 2 else 1

    def lift(table, v, i, shape=n):
        row = table[norm(v, shape), i]
        return row if factor(v, shape) == 1 else [-x for x in row]

    data = {}
    for v in grid:
        for i in range(3):
            w = move(v, i)
            row = zero.copy()
            row[-1] = (factor(w) * phi[norm(w)] - phi[v]
                       + (shifts[v[2]] if i == 2 else 0))
            data[v, i] = row
    for j, key in enumerate(slots + links):
        data[key][j] = 1

    def word(start, pieces):
        p, out = start, zero
        for i, distance in pieces:
            for _ in range(abs(distance)):
                if distance < 0:
                    p = move(p, i, -1)
                out = add(out, lift(data, p, i), 1 if distance > 0 else -1)
                if distance > 0:
                    p = move(p, i)
        return p, out

    def knot(a):
        return tuple(t * l // k for t, l, k in zip(a, n, parent, strict=True))

    def cell(v):
        return tuple(((x+1)*k - 1) // l for x, l, k in zip(v, n, parent, strict=True))

    # Actual reduced edges, with all connector terms and the true last length.
    out = {}
    for a in anchors:
        for i in range(3):
            start, end = knot(a), knot(move(a, i))
            length = end[i] - start[i]
            total = zero
            for x, y in product(range(-1, 2), repeat=2):
                point, value = word(start, [(0, x), (1, y), (i, length),
                                            (1, -y), (0, -x)])
                assert point == end
                total = add(total, value, (2 - abs(x)) * (2 - abs(y)))
            out[a, i] = total

    def tree(a):
        x, y, _ = norm(a, parent)
        t = a[2]   # keep the time lift, wrap both spatial endpoints
        p = (0, 0, t)
        f = zero
        for i, length in enumerate((x, y)):
            for _ in range(length):
                f = add(f, lift(out, p, i, parent))
                p = move(p, i)
        return f

    result = []
    for a, i in section_slots(parent):
        value = add(add(out[a, i], tree(a)), tree(move(a, i)), -1)
        if i == 2:
            value = add(value, out[(0, 0, a[2]), 2], -1)
        result.append(value)

    black = [knot(a) for a in anchors if sum(a) % 2 == 0]
    reserved = {(norm(move(v, i, k)), i)
                for v in black for i in range(3) for k in (-1, 0)}
    assert len(reserved) == 6 * len(black)
    forest, parents, relative = set(), {}, {}
    for v in grid:
        a = cell(v)
        for i in range(3):
            # Crossing reference in the initial frame of the edge.
            crossed = a != cell(norm(move(v, i)))
            value = [16 * x for x in data[v, i]]
            relative[v, i] = add(value, out[a, i], -1) if crossed else value
        if v == knot(a):
            continue
        if sum(a) % 2 == 0:
            parents[v] = (0, 1)
            forest.add((v, 0))
        else:
            i = next(j for j in range(3) if v[j] != knot(a)[j])
            parents[v] = (i, -1)
            forest.add((move(v, i, -1), i))
    assert len(forest) == len(grid) - len(anchors)
    assert forest.isdisjoint(reserved)

    potentials = {knot(a): zero for a in anchors}

    def read(v):
        t = norm(v)
        if t not in potentials:
            i, direction = parents[t]
            w = move(t, i, direction)
            edge = t if direction > 0 else w
            potentials[t] = add(read(w), lift(relative, edge, i), -direction)
        return potentials[t] if factor(v) == 1 else [-x for x in potentials[t]]

    for (v, i), row in relative.items():
        if (v, i) in reserved:
            continue
        value = add(add(row, read(v)), read(move(v, i)), -1)
        if (v, i) in forest:
            assert value == zero
        else:
            result.append(value)
    assert len(result) == size
    assert all(row[-1] == 0 for row in result)
    jac = abs(det_int([row[:size] for row in result]))
    assert jac * 2 ** (8 * len(black)) == 16 ** size

    # Hand the block and coarse-section maps to the integral test below.
    raw = [{key: val/16 for key, val in zip(links, row[size:-1], strict=True) if val}
           for row in out.values()]
    section = {key: [v/16 for v in row[:size]]
               for key, row in zip(section_slots(parent), result)}
    free = [e for e in links if e not in reserved and e not in forest]
    return slots, raw, section, free, sorted(reserved)


def cholesky(a):
    """Lower triangle L such that a = L L^T, with positivity and symmetry checks."""
    n = len(a)
    l = [[0.] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            close(a[i][j], a[j][i])
            t = a[i][j] - sum(l[i][k] * l[j][k] for k in range(j))
            l[i][j] = sqrt(t) if i == j else t / l[j][j]
    return l


def logdet_pos(a):
    """Log determinant by Cholesky on real symmetric positive matrices."""
    return 2 * sum(log(row[i]) for i, row in enumerate(cholesky(a)))


def free_lift(raw, free, stars):
    """Independently solve Q = 0 for actual reserved links, forest set to zero."""
    n = len(stars)
    assert n == len(raw)
    a = [[row.get(e, 0.) for e in stars + free] for row in raw]
    for j in range(n):
        p = max(range(j, n), key=lambda i: abs(a[i][j]))
        a[p], a[j] = a[j], a[p]
        assert abs(a[j][j]) > 1e-9
        a[j] = [x/a[j][j] for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = add(a[i], a[j], -a[i][j])
    out = {e: [(j, 1.)] for j, e in enumerate(free)}
    for e, row in zip(stars, a, strict=True):
        out[e] = [(j, -w) for j, w in enumerate(row[n:]) if w]
    return out


def plane_modes(n):
    """Normalized real exact, coexact and harmonic basis of the spatial torus."""
    sites = list(product(range(n), repeat=2))
    transverse = [(0, {(v, i): 1/n for v in sites}) for i in range(2)]
    longitudinal = []
    for p in sites[1:]:
        opposite = tuple((-t) % n for t in p)
        if p > opposite:
            continue
        w = 2*n*sqrt(sum(sin(pi*t/n)**2 for t in p))
        for trig in ((cos,) if p == opposite else (cos, sin)):
            scale = (1. if p == opposite else sqrt(2)) / w
            f = {v: scale*trig(2*pi*(v[0]*p[0]+v[1]*p[1])/n) for v in sites}
            grad, co = {}, {}
            for x, y in sites:
                z = f[x, y]
                grad[(x, y), 0] = f[(x+1) % n, y] - z
                grad[(x, y), 1] = f[x, (y+1) % n] - z
                co[(x, y), 0] = z - f[x, (y-1) % n]
                co[(x, y), 1] = f[(x-1) % n, y] - z
            transverse.append((w, co))
            longitudinal.append(grad)
    basis = [v for _, v in transverse] + longitudinal
    assert len(basis) == 2*n*n and len(transverse) == n*n+1
    for i, row in enumerate(basis):
        for j, col in enumerate(basis):
            close(sum(v*col.get(e, 0.) for e, v in row.items()), int(i == j))
    return transverse, longitudinal


def test_block_integral(n, periods, twist, maps):
    """One full Gaussian step, including both the coarse and fiber determinants.

    Find the Hessian on free variables by a direct solve at zero output.
    Obtain the coarse covariance separately from the tree integral. The
    third calculation uses the frequency pencil of the sampled oscillator.
    """
    slots, raw, section, free, stars = maps
    x, c = .37, .21
    a, sigma = x/n, c/n
    delta = 2*sigma
    steps = 2*periods
    modes, longitudinal = plane_modes(n)
    lift = free_lift(raw, free, stars)

    def restrict(row):
        v = [0.] * len(free)
        for e, z in row.items():
            for j, u in lift.get(e, ()):
                v[j] += z*u
        return v

    for row in raw:
        assert max(map(abs, restrict(row))) < 1e-10

    def square(a, row, scale=1.):
        nz = [(i, z) for i, z in enumerate(row) if z]
        for i, z in nz:
            r = a[i]
            for j, w in nz:
                r[j] += (scale*z)*w

    # A is the bare tree Hessian. H is the dimensionless free Hessian.
    A = [[0.]*len(slots) for _ in slots]
    H = [[0.]*len(free) for _ in free]
    for t in range(steps):
        end_sign = twist if t+1 == steps else 1

        def two_planes(field, sign):
            row = {}
            for ((i, j), d), z in field.items():
                row[(i, j, t), d] = z
                row[(i, j, (t+1) % steps), d] = sign*end_sign*z
            return row

        def put(row, scale):
            square(A, [row.get(e, 0.) for e in slots], scale)
            square(H, restrict(row), a*scale)

        for w, field in modes:
            h = w/sinh(w*sigma) if w else 1/sigma
            for sign in (-1, 1):
                put(two_planes(field, sign), h*(cosh(w*sigma)-sign)/(2*x))
        for g in longitudinal:
            row = two_planes(g, -1)
            for ((i, j), d), z in g.items():
                start = ((i, j, t), 2)
                end = (((i+(d == 0)) % n, (j+(d == 1)) % n, t), 2)
                row[start] = row.get(start, 0.) - z
                row[end] = row.get(end, 0.) + z
            put(row, 1/(c*a))

    stars_per_colour = len(stars)//6
    log_fiber = (8*stars_per_colour*log(2) +
                 (len(free)*log(2*pi*a)-logdet_pos(H))/2)
    log_constant = ((n*n-1)*log(2*pi*c*a) + (n*n+1)*log(x) -
                    sum(log((w/sinh(sigma*w) if w else 1/sigma)/(2*pi))
                        for w, _ in modes))/2

    # Direct derivative of the two windings, averaging over transverse shifts.
    def winding(field, d):
        return sum((2-abs(s))*field.get(((i, s % n) if d == 0 else (s % n, i), d), 0.)/4
                   for i in range(n) for s in (-1, 0, 1))

    for alpha in (.5, 1.):
        pinned = [row.copy() for row in A]
        for t, d in product(range(periods), range(2)):
            # The tree makes each coarse winding equal to one wrap link.
            wrap = (1, 0, t) if d == 0 else (0, 1, t)
            square(pinned, section[wrap, d], alpha*delta/x)

        # The inverse Hessian of the constrained minimum is Q A_pinned^-1 Q^T.
        l = cholesky(pinned)
        r = []
        for q in section.values():
            v = []
            for i, row in enumerate(l):
                v.append((q[i]-sum(row[j]*u for j, u in enumerate(v)))/row[i])
            r.append(v)
        covariance = [[sum(x*y for x, y in zip(a1, a2, strict=True)) for a1 in r] for a2 in r]
        log_coarse = (len(r)*log(2*pi)+logdet_pos(covariance))/2
        log_amp = log_fiber + log_coarse - steps*log_constant

        # Independent determinant on retained times by twisted temporal Fourier modes.
        pencil = [[2*cosh(delta*w)*int(i == j) for j in range(len(modes))]
                  for i, (w, _) in enumerate(modes)]
        for d in range(2):
            b = [winding(field, d)*sqrt(sinh(delta*w)/w if w else delta)
                 for w, field in modes]
            square(pencil, b, alpha*delta)
        log_direct = 0.
        for k in range(periods):
            shifted = [row.copy() for row in pencil]
            for i, row in enumerate(shifted):
                row[i] -= 2*cos((2*pi*k + (pi if twist == -1 else 0))/periods)
            log_direct -= logdet_pos(shifted)/2
        close(log_amp, log_direct)
        close(log_amp, (len(slots)*log(2*pi) - logdet_pos(pinned))/2 - steps*log_constant)


def test_cover(T, theta):
    """Test row action, twist sign and channel determinant, including long images."""
    blocks = {0: [[6, 0.1], [0.1, 5]],
              1: [[0.23, 0.3], [-0.4, 0.5]],
              2: [[0.1, -0.19], [0.12, -0.2]],
              7: [[0.013, -0.01], [0.03, 0.02]]}
    blocks.update({-i: list(zip(*a)) for i, a in list(blocks.items()) if i})

    def rotation(power):
        c, s = cos(power * theta), sin(power * theta)
        return [[c, -s, 0], [s, c, 0], [0, 0, 1]]

    labels = list(product(range(T), range(2), range(3)))

    def entry(row, col):
        t, i, a = row
        u, j, b = col
        return sum(h[i][j] * rotation((t - u + m) // T)[a][b]
                   for m, h in blocks.items() if (t - u + m) % T == 0)

    matrix = [[entry(r, c) for c in labels] for r in labels]
    logdet = 0
    for angle, color in [(theta, (1, -1j, 0)), (-theta, (1, 1j, 0)),
                         (0, (0, 0, 1))]:
        for k in range(T):
            freq = (2 * k * pi + angle) / T
            sym = [[sum(cexp(1j * m * freq) * h[i][j] for m, h in blocks.items())
                    for j in range(2)] for i in range(2)]
            d = sym[0][0] * sym[1][1] - sym[0][1] * sym[1][0]
            close(d.imag, 0)
            logdet += log(d.real)
            for j in range(2):
                x = [color[b] * (s == j) * cexp(1j * freq * t)
                     for t, s, b in labels]
                for row, (t, i, a) in zip(matrix, labels):
                    close(sum(v * w for v, w in zip(row, x)),
                          sym[i][j] * color[a] * cexp(1j * freq * t))
    close(logdet, logdet_pos(matrix))


def test_microscopic(n, K, twist, strength):
    """Compare a complete tree-section integral with the sampled trace.

    On the 2 by 2 spatial square, use a single real colour. The pin is
    the two unaveraged windings. Each mixes a constant with a frequency-4
    mode, so the free matrix and the pin do not commute. Integrate all
    n*K microscopic layers in one determinant without eliminating gauges.
    """
    x, c = 0.31, 0.2
    a, sigma, delta = x / 2, c / 2, K * c / 2
    steps = n * K
    shape = (2, 2, steps)
    slots = section_slots(shape)
    size = len(slots)
    assert size == 8 * steps
    labels = {s: j for j, s in enumerate(slots)}
    mat = [[0.] * size for _ in range(size)]
    edges = list(product(range(2), repeat=3))
    sites = list(product(range(2), repeat=2))

    def basis(v, i):
        j = labels.get((v, i))
        return [int(k == j) for k in range(size)]

    def form(x0, x1, w):
        for i, z in enumerate(x0):
            if z:
                for j, y in enumerate(x1):
                    if y:
                        mat[i][j] += w * z * y

    def mode(t, px, py, dx, dy):
        row = [0.] * size
        for i, j, d in edges:
            coef = (dx, dy)[d] * (-1)**(i * px + j * py) / 2
            if t == steps:
                coef *= twist
            row = add(row, basis((i, j, t % steps), d), coef)
        return row

    modes = [(0, 0, 1, 0, 0), (0, 1, 1, 0, 4),
             (0, 0, 0, 1, 0), (1, 0, 0, 1, 4),
             (1, 1, 1/sqrt(2), -1/sqrt(2), 4*sqrt(2))]
    longitudinal = [(1, 0, 1, 0), (0, 1, 0, 1),
                    (1, 1, 1/sqrt(2), 1/sqrt(2))]
    for t in range(steps):
        for *data, w in modes:
            y, z = mode(t, *data), mode(t + 1, *data)
            h = w / sinh(w * sigma) if w else 1/sigma
            form(y, y, h * cosh(w*sigma) / x)
            form(z, z, h * cosh(w*sigma) / x)
            form(y, z, -h / x)
            form(z, y, -h / x)
        for px, py, dx, dy in longitudinal:
            # Project the exact signed mixed differences onto gradients.
            field = add(mode(t + 1, px, py, dx, dy),
                        mode(t, px, py, dx, dy), -1)
            for i, j, d in edges:
                end = ((i + (d == 0)) % 2, (j + (d == 1)) % 2, t)
                diff = add(basis(end, 2), basis((i, j, t), 2), -1)
                field = add(field, diff,
                            -(dx, dy)[d] * (-1)**(i*px + j*py) / 2)
            form(field, field, 1/(c*a))
        if t % K == 0:
            for d in range(2):
                row = [0.] * size
                for i, j in sites:
                    if (i, j)[1-d] == 0:
                        row = add(row, basis((i, j, t), d))
                form(row, row, strength * delta / x)
    log_j = (size * log(2*pi) - logdet_pos(mat)) / 2
    log_c_sigma = sum(log((w/sinh(sigma*w) if w else 1/sigma)/(2*pi))
                      for *_, w in modes) / 2
    log_c_a = 1.5 * log(2*pi*c*a) + 2.5 * log(x) - log_c_sigma
    # Recompute the sampled integral from the two by two spectral pencils.
    d0, d1 = sqrt(delta), sqrt(sinh(4 * delta)/4)
    alpha = strength * delta / 2
    h, k, l = (1 + alpha * d0**2, alpha * d0 * d1,
               cosh(4 * delta) + alpha * d1**2)
    vals = [(h+l+sign*sqrt((h-l)**2 + 4*k**2))/2 for sign in (-1, 1)]
    rates = [acosh(y) / delta for y in vals] * 2 + [4*sqrt(2)]
    total = sum(-n*delta*f/2 - log(1-twist*exp(-n*delta*f)) for f in rates)
    close(log_j - steps * log_c_a, total)


def test_windings(n, d):
    """Build one transverse tent distribution by the actual knot sequence.

    Only momentum modes along the transverse axis enter this pin. Test the
    two inverse frequency estimates and the Schur complement at rate 2/5.
    """
    stages = []
    first = 32
    if first * d <= n:
        while first * d**2 <= n:
            first *= d
        stages = [(n, first, n // first)]
        while first > 32:
            stages.append((first, first // d, d))
            first //= d
    mass = {0: 1.0}
    for old, new, pitch in reversed(stages):
        lifted = {}
        for i, m in mass.items():
            base = i * old // new
            for s in range(1-pitch, pitch):
                j = (base + s) % old
                lifted[j] = lifted.get(j, 0.) + m * (pitch-abs(s)) / pitch**2
        mass = lifted

    close(sum(mass.values()), 1.)
    norm_sq = n * sum(m*m for m in mass.values())
    assert norm_sq <= 32*d + 1e-10
    delta = 1 / sqrt(96*d)
    gamma = .4
    modes, static, sampled, tail = 1., 0., 0., 0.
    for i in range(1, n):
        w = 2*n*sin(pi*i/n)
        weight = abs(sum(m*cexp(2j*pi*i*j/n) for j, m in mass.items()))**2
        modes += weight
        static += weight / w**2
        sampled += weight * delta / (2*w*tanh(delta*w/2))
        tail += weight * (sinh(w*delta) / w) / (cosh(w*delta) - cosh(gamma*delta))
    close(modes, norm_sq)
    assert static <= 1/6 and sampled <= 1/3
    # In one direction, A_delta is a rank-one update of a diagonal matrix.
    # Invert just its strictly positive nonconstant block by the rank-one rule.
    for alpha in (.5, 1.):
        factor = alpha * delta / 2
        assert 1 - cosh(gamma*delta) + factor * delta / (1+factor*tail) > 0


def test_peter_weyl():
    """Compute symmetric powers directly from coefficients. Test products,
    unit norms, the one-link spin sum, and Haar moments on the sphere."""
    rng = Random(191)

    def sample():
        q = [rng.gauss(0, 1) for _ in range(4)]
        a, b, c, d = (v / sqrt(sum(t*t for t in q)) for v in q)
        return [[a+1j*b, c+1j*d], [-c+1j*d, a-1j*b]]

    def sym(q, u):
        def coef(r, s):
            total = 0j
            for i in range(max(0, r-s), min(r, q-s) + 1):
                j = r - i
                total += (comb(q-s, i) * comb(s, j) *
                          u[0][0]**(q-s-i) * u[1][0]**i *
                          u[0][1]**(s-j) * u[1][1]**j)
            return sqrt(comb(q, s) / comb(q, r)) * total
        return [[coef(i, j) for j in range(q+1)] for i in range(q+1)]

    def mul(a, b):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
                for row in a]

    u, v = sample(), sample()
    for q in range(10):
        p = sym(q, u)
        c = mul(p, sym(q, v))
        d = sym(q, mul(u, v))
        gram = mul(p, [[z.conjugate() for z in row] for row in zip(*p)])
        for i, j in product(range(q+1), repeat=2):
            close(c[i][j], d[i][j])
            close(gram[i][j], int(i == j))
        close(sum((q+1)*abs(z)**2 for row in p for z in row), (q+1)**2)

    def moment(a, b):
        y = 1
        for x in (a, b):
            for i in range(x):
                y *= 2*i+1
        for i in range(a+b):
            y /= 4+2*i
        return y

    # psi^q_00 = sqrt(q+1) (U_0 + i U_1)^q.
    for q in range(26):
        close((q+1)*sum(comb(q, j) * moment(j, q-j)
                        for j in range(q+1)), 1)


def test_selection():
    """Ground probability of the winning register from full complex amplitudes.

    Deliberately small clocks, ties and coherent, non-eigenstate inputs.
    Sum over losing systems and discarded clocks, then compare with the
    classical joint experiment. Also test the median error budgets.
    """
    dim, reps = 4, 3
    phases = [0.268, 0.469]
    amp = [[sum(cexp(2j*pi*j*(phase - y/dim)) for j in range(dim))/dim
            for y in range(dim)] for phase in phases]
    inputs = [(sqrt(.8), 1j*sqrt(.2)), (sqrt(.38), -sqrt(.62))]
    records = []
    for readings in product(range(dim), repeat=reps):
        branch = []
        for row in amp:
            v = 1
            for i in readings:
                v *= row[i]
            branch.append(v)
        records.append((sorted(readings)[reps//2], branch))
    classical = trace = g = excited = 0.
    cross = 0j
    for (m, u), (n, v) in product(records, repeat=2):
        winner = int(n < m)
        coeff = [[inputs[0][a] * inputs[1][b] * u[a] * v[b]
                  for b in range(2)] for a in range(2)]
        if winner == 1:
            coeff = list(zip(*coeff))
        g += sum(abs(t)**2 for t in coeff[0])
        excited += sum(abs(t)**2 for t in coeff[1])
        cross += sum(t*w.conjugate() for t, w in zip(*coeff))
        for a, b in product(range(2), repeat=2):
            pr = abs(inputs[0][a])**2 * abs(inputs[1][b])**2
            pr *= abs(u[a])**2 * abs(v[b])**2
            trace += pr
            if (a, b)[winner] == 0:
                classical += pr
    close(g, classical)
    close(g + excited, 1)
    close(trace, 1)
    assert abs(cross) > 1e-6   # discarding records need not diagonalize the state
    assert sqrt(excited**2 + abs(cross)**2) <= sqrt(excited) + 1e-12
    for p in (3, 7, 32, 80, 512):
        s = 100 * (42 + p + 1)
        attempts = (4*p+20) * (s.bit_length()-1)
        r = 2*p + (attempts-1).bit_length() + 12
        r += 1 - r % 2
        # Compare on the scale 2^(2p) so large p cannot underflow the test.
        assert 2**(-2*p-20) + attempts * 2**(2*p-r) <= .01


def test_powers():
    # Each tuple compares powers of S. In particular check the actual
    # full derivative scale and the accumulation over all simulation steps.
    assert 2*236-128 > 2*(4+128)+24
    assert 2*474-1000 == -52
    assert max(260, 2*260, 260+128, 388)-530 == -10
    assert (530-1500+2*474, 474-1500, 530-540, 2030-2040) == (-22, -1026, -10, -10)
    assert 2+5*236+134-4800//2 == -1084
    assert max(1000-2048+2*474, 474-2048, 1000-1040, 3048-3100) == -40
    assert 2+max((100-120)//2, 120-140) == -8
    assert 2+max(65+3+1-100, 99-125) == -24
    assert 6+8*3+2 == 32 < 34
    # Uniform choices for the enlarged rectangles in Appendix C.
    first, second, gap_power = 500, 80000, 320010
    assert first > 50 * 9
    assert second > 50 * (3 + 3*first)
    assert gap_power > 4*(second+1) + 2
    # The explicit threshold for the Lean envelope and the small-box bound.
    heat_cap = 512*(1+exp(-1))/(1-exp(-1))**3
    assert heat_cap < 4096
    assert exp(-39*.4)*heat_cap/(1-exp(-.4)) < 1/16 < log(11/10)
    assert 4*4096*2**15*16 < 5**15
    assert log(2)/41 > 1/60
    # Threshold for the trace ratio with the cited formal tolerances.
    assert (11/10)**3 * exp(3/100+1/20) < 1.5


def main():
    for n, periods in ((4, 2), (5, 2), (4, 4)):
        for twist in (-1, 1):
            test_block_integral(n, periods, twist, test_quotient(n, twist, periods))
    print("6 exact quotient determinants and 12 single-step Gaussian identities passed")
    for t, theta in product((1, 2, 4, 8), (0, .61, pi)):
        test_cover(t, theta)
    print("12 twisted cover tests passed (rows, images, determinants)")
    for n, k, twist, a in product((3, 6), (1, 2), (-1, 1), (.5, 1)):
        test_microscopic(n, k, twist, a)
    print("16 microscopic Gaussian integrals agree with the sampled traces")
    for d in (2, 4, 64):
        for n in (4, 32*d-2, 32*d, 32*d+2):
            test_windings(n, d)
    for d in (2, 4):
        for n in (32*d*d-2, 32*d*d, 32*d*d+2):
            test_windings(n, d)
    print("18 winding and sampled frequency tests passed")
    test_peter_weyl()
    test_selection()
    test_powers()
    print("Peter-Weyl coefficients, selection, and error budgets passed")


if __name__ == "__main__":
    main()
