"""Check the rational data of the rank-seven example on C^4 tensor C^4.

All indices start at zero.  The entries of the matrices are real rationals.
The statement about *all complex* vectors of Schmidt rank at most two is a
separate argument in the manuscript.  No sampling of vectors is used here.
"""

from fractions import Fraction as F
from itertools import product


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    require(len(a[0]) == len(b), "incompatible matrix dimensions")
    cols = transpose(b)
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def submatrix(a, indices):
    return [[a[i][j] for j in indices] for i in indices]


def eliminate(matrix):
    """Return rank, and determinant for a square matrix, by row elimination."""
    a = [[F(x) for x in row] for row in matrix]
    n, m = len(a), len(a[0])
    rank, det = 0, F(1)
    for col in range(m):
        pivot = next((i for i in range(rank, n) if a[i][col]), None)
        if pivot is None:
            continue
        if pivot != rank:
            a[pivot], a[rank] = a[rank], a[pivot]
            det = -det
        p = a[rank][col]
        det *= p
        for i in range(rank + 1, n):
            if a[i][col]:
                ratio = a[i][col] / p
                for j in range(col, m):
                    a[i][j] -= ratio * a[rank][j]
        rank += 1
        if rank == n:
            break
    if n != m:
        return rank, None
    return rank, det if rank == n else F(0)


def sylvester(a):
    require(a == transpose(a), "non-symmetric matrix in Sylvester test")
    minors = [eliminate(submatrix(a, range(k)))[1] for k in range(1, len(a) + 1)]
    require(all(t > 0 for t in minors), "nonpositive leading principal minor")
    return minors


def main():
    eps = F(1, 1000)
    pairs = list(product(range(4), repeat=2))

    # V h is the row-major vectorization of the perturbed Hankel matrix.
    v = [[F(i + j == k) for k in range(7)] for i, j in pairs]
    v[4 * 2 + 3][1] += eps
    v[4 * 3 + 2][1] -= eps
    require(eliminate(v)[0] == 7, "V is not injective")

    weights = (78, 75, 78, 100, 225, 10000, 3000000)
    t = [[F(w if i == j else 0) for j in range(7)] for i, w in enumerate(weights)]
    for i, j, weight in ((0, 4, 6), (1, 5, 49), (2, 6, 185)):
        t[i][j] = t[j][i] = F(weight)
    sylvester(t)
    r = multiply(multiply(v, t), transpose(v))
    require(eliminate(r)[0] == 7, "incorrect state rank")
    require(trace(r) == F(60430740003, 20000), "incorrect normalization")
    print("rank(R) = 7; tr(R) =", trace(r))

    # Transpose the second subsystem: (ij, kl) maps to (il, kj).
    pt = [[r[4 * i + l][4 * k + j] for k, l in pairs] for i, j in pairs]
    labels = [(i - j) % 4 for i, j in pairs]
    for i, j in product(range(16), repeat=2):
        if labels[i] != labels[j]:
            require(pt[i][j] == 0, "nonzero off-block entry")
    # Within each residue class order the basis by j, not by i.
    lower_bounds = (
        (78, 459, 18723, 15000000000),
        (75, 1416, 12000000, 16000000),
        (78, 7550, 450000, 3400000),
        (100, 7464, 4200, 25000000),
    )
    for s in range(4):
        indices = [4 * ((j + s) % 4) + j for j in range(4)]
        block = submatrix(pt, indices)
        minors = sylvester(block)
        require(all(m >= b for m, b in zip(minors, lower_bounds[s])),
                "incorrect lower bound for a leading minor")
        print(f"PT block {s} leading minors:", ", ".join(map(str, minors)))

    # Q(h) = h* q h in coefficient space. Both off-diagonal entries are
    # needed because the form contains real parts of complex products.
    q = [[F(0) for _ in range(7)] for _ in range(7)]
    q[0][0] = q[2][2] = F(1)
    q[4][4] = F(1, 25)
    q[0][4] = q[4][0] = F(1, 5)
    q[1][1] = -2 + F(2, 5) * eps
    q[1][5] = q[5][1] = F(-1, 5)
    value = trace(multiply(q, t))
    require(value == F(-217, 100), "incorrect witness pairing")
    print("tr(q T) =", value)
    print("Exact arithmetic checks passed.")


if __name__ == "__main__":
    main()
