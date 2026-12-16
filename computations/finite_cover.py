#!/usr/bin/env python3
"""Replay the rational box argument for dimensions 6 through 31.

Usage: python3 computations/finite_cover.py
       python3 computations/finite_cover.py --lean

The second command prints bisection plans with leaf rule selections. It
does not output endpoints, root bounds, or test results to be trusted by
Lean: the kernel recomputes them. Uses Python 3.9+ standard library only.
"""
import argparse
import sys
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from typing import Optional

SCALE = 10**8
TWO_THIRDS = F(2, 3)


def lo(t):
    """Lower endpoint of a width-10^(-8) enclosure of sqrt(t)."""
    if t < 0:
        raise ArithmeticError("negative radicand")
    n = isqrt(SCALE * SCALE * t.numerator // t.denominator)
    if not n*n*t.denominator <= SCALE*SCALE*t.numerator < (n+1)**2*t.denominator:
        raise ArithmeticError("inexact root enclosure")
    return F(n, SCALE)


def hi(t):
    return lo(t) + F(1, SCALE)


@lru_cache(None)
def disk_b(a):
    return max(F(204, 1000), 1 / (4*a*(1+lo((1-a)/2))**2))


def test(d, v, b0, b1, d0, q, x0, x1):
    """Return one decisive rule, or None if the box needs subdivision."""
    c = F(d-1, d+1)
    f = 1 - 2*b0 + 2*b0*b0 - (1-4*b0+3*b0*b0)*(2*d0/d-(d0/d)**2) - c
    if f < 0:
        return "impossible"
    m = hi(f*d*d/(2*c*(1-b1)))
    alpha = 1-q
    t = lo(alpha)
    x = max(x0, v-1+t)
    y = min(x1, m, v+1-t)
    if x > y or (d % 2 and m*m < alpha):
        return "impossible"
    p = (d+v)//2
    M = (1+alpha)/(2*alpha*t)
    j = d*d+v*v
    u = 1-b1/2
    lhs = (4*u*u*j*j/(j+2*d)-2*j)/d**2
    g = (2*b0-b0*b0)*(1-(1-t)/(1+t)/d)**2
    ell = 1-min(q, TWO_THIRDS)/2
    z0 = 2*p*q/(d*d*ell*lo(ell))
    if q > TWO_THIRDS:
        V = max(q*q*M, 2*q/((1-q/2)*lo(1-q/2)))
        z0 = max(z0, (hi(V)+hi(F(368, 100)*(p-1)*(q-TWO_THIRDS)))**2/d**2)
    t1 = lo((1+alpha)/2)
    z = max(((1-t)/(1+t))**2, (1-t1)/(1+t1))
    A = min(F(4), 8*u*u*d/(d+2)-2)
    Z = z0*(1-A/4*(1-z)**2/(1+z))
    room = lhs+g-Z-F(739, 100)*b1*b1*M
    if room <= 0:
        return None

    # Determinant estimate.
    e = m*m-x*x
    r = min(hi(e)/d, hi(q/(2*d)))
    J = (hi(M*(1+11*r*r)) +
         (1+F(14, 5)*r)*(F(11, 10)*q*hi(M)+2*m/d/lo(t))**2/(d-2))
    if 2*b1*(F(d, d-2)**(d-2)*J-F(d-2, d)**2) < room:
        return "det"

    K = 2*d*q-q*q

    def disk(a, rho, off, w, limit=None):
        # off bounds |o|; w bounds the weighted sum of |o|^2.
        U = (hi(rho+off*off)+off)**2
        z = (2+U-2*a)/(2+U+2*a)
        if limit is not None:
            z = min(z, disk_b(a)*limit+U*U/16)
        den = 1-U/(2+U+2*a)
        if not (rho > 0 and 0 < a <= F(7, 10) and 0 <= z < 1 and den > 0):
            raise ArithmeticError("invalid disk parameters")
        out = (F(73, 10)+F(87, 10)*z)/(1-z)
        out *= ((disk_b(a)*(q+d*rho)+d*U*rho/16)/den)**2
        return 2*out*(b1*rho+w) < room*(d*rho)**2

    # First disk. The odd-dimensional saving does not affect off.
    w = b1*K
    if d % 2:
        D = m*m-alpha
        w = min(w, (m*hi((1-b0)*D)+hi(D*((2*d-1)*b1+(1-b0)*D)))**2)
    for h in (35, 30, 40, 45, 25, 50):
        a = F(h, 100)
        L = 1-a*a
        if L > q and disk(a, (L-q)/(2*d), hi(K)/(2*d), w/(4*d*d), L):
            return f"first {h}"

    # Second disk.
    if d == 6 and v == 0:
        T = F(d) if b0 == 0 else min(F(d), hi((1-b0)*e/b0))
        for h, i in ((28, 5), (30, 7), (34, 7), (25, 5)):
            a = F(h, 100)
            k = F(i, 10)
            H = 2-q-(2+1/k)*a*a-(1+k)*y*y
            if H <= 0:
                continue
            Q = max(F(32), 2*(d-1)+(1+k)*T*T)
            off = (hi(K)+(1+k)*y*T)/Q
            if disk(a, H/Q, off, b1*off*off):
                return f"second {h} {i}"
    return None


@dataclass(frozen=True)
class Plan:
    rule: str
    left: Optional["Plan"] = None
    right: Optional["Plan"] = None

    @property
    def leaves(self):
        if self.left is None:
            return 1
        return self.left.leaves + self.right.leaves

    @property
    def depth(self):
        if self.left is None:
            return 0
        return 1 + max(self.left.depth, self.right.depth)


def cover(d, v, b0, b1, d0, q, x0, x1, depth=0):
    rule = test(d, v, b0, b1, d0, q, x0, x1)
    if rule is not None:
        return Plan(rule)
    if depth >= 45:
        raise ArithmeticError(f"uncovered box: {d, v, b0, b1, d0, q, x0, x1}")
    args = [b0, b1, d0, q, x0, x1]
    scores = [(d-1)*(b1-b0), q-d0, (x1-x0)/6 if (d, v) == (6, 0) else F(0)]
    axis = scores.index(max(scores))
    i = 2*axis
    lower = args[:]
    lower[i+1] = args[i] = (lower[i]+lower[i+1])/2
    left = cover(d, v, *lower, depth+1)
    right = cover(d, v, *args, depth+1)
    return Plan(("beta", "delta", "x")[axis], left, right)


def plans():
    for d in range(6, 32):
        for v in range(d % 2, d+1, 2):
            yield d, v, cover(d, v, F(0), F(1, d-1), F(0),
                              1-F(1, 3*d), F(0), F(1 if v == 0 else d))


def report(rows):
    print("d  leaves  max_depth")
    for d in range(6, 32):
        group = [p for i, _, p in rows if i == d]
        print(f"{d:2}  {sum(p.leaves for p in group):6}  {max(p.depth for p in group):9}")
    n = sum(p.leaves for _, _, p in rows)
    depth = max(p.depth for _, _, p in rows)
    print(f"Total: {len(rows)} initial boxes, {n} leaves, maximum depth {depth}.")
    if len(rows) != 260 or n != 2359 or depth != 25:
        raise ArithmeticError("plan summary differs from the stated certificate")


def rule_term(rule):
    if " " not in rule:
        return rule
    return f"({rule})"


def lean_plan(p, indent):
    if p.left is None:
        return f"(leaf {rule_term(p.rule)})"
    left = lean_plan(p.left, indent+2)
    right = lean_plan(p.right, indent+2)
    single = f"(split {p.rule} {left} {right})"
    if "\n" not in single and indent + len(single) <= 94:
        return single
    pad = " "*(indent+2)
    return f"(split {p.rule}\n{pad}{left}\n{pad}{right})"


def checked_plan(p, indent):
    # Keeping individual kernel reductions small bounds peak memory.
    if p.leaves <= 12:
        return f"⟨{lean_plan(p, indent+1)}, by decide +kernel⟩"
    left = checked_plan(p.left, indent+2)
    right = checked_plan(p.right, indent+2)
    pad = " "*(indent+2)
    return f"(join .{p.rule}\n{pad}{left}\n{pad}{right})"


def print_lean(rows):
    print("""import PPT.Finite.Cover

/-!
Bisection plans and rule choices.  Regenerate from the repository root with
`python3 computations/finite_cover.py --lean`.  Both the endpoints and the
leaf inequalities are checked by Lean, independently of the generator.
-/

namespace PPT.Finite
open Plan Rule Axis

-- Do not run even the small kernel checks in parallel: keep memory bounded.
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
""")
    for d, v, p in rows:
        print(f"private def t{d}v{v} : Checked {d} {v} (initial {d} {v}) :=")
        print("  " + checked_plan(p, 2))
        print()
    print("def certificates : List Row := [")
    for index, (d, v, _) in enumerate(rows):
        suffix = "," if index < len(rows)-1 else "]"
        print(f"  ⟨{d}, {v}, t{d}v{v}⟩{suffix}")
    print("\nend PPT.Finite")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="print the Lean plan file")
    args = parser.parse_args()
    rows = list(plans())
    if args.lean:
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
        print_lean(rows)
    else:
        report(rows)


if __name__ == "__main__":
    main()
