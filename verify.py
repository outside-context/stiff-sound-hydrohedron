"""Standalone pure-stdlib verification suite for
'Two-Term Logarithmic Asymptotics of the Stiff-Fluid Sound Hydrohedron'.

Requires ONLY the Python 3 standard library (decimal, fractions, json, math, pathlib, re, sys).
Contains ZERO bare `assert` statements so every check remains fully active under
`python3 -B -O`. All arithmetic is strictly isolated from ambient `decimal.getcontext()`.

Verification Scope Boundary (Honest Separation):
  1. Certifications to the displayed precision using 55-digit directed-rounding arithmetic
     (`_CTX_DN`/`_CTX_UP`, `.copy_negate()`, `.copy_abs()`, self-checked `_dec_sqrt_dn`/
     `_dec_sqrt_up` and `_dec_cbrt_dn`/`_dec_cbrt_up`, self-proving Machin pi, Taylor e,
     atanh ln(2), range-reduced ln/exp/cosh/sinh, cancellation-free 1 - theta_4(q)^2 and
     theta_4(q), L(B), U(B) with exact closed-form geometric/polylog tail bound, U'(B),
     pure-comb dual objective 2*(b*theta_4(q)^2*delta + U(b)) and its derivative, and the
     exact closed-form Proposition 4.2 witness integral I(Omega) and parametric curve
     (c_s(sigma_Omega), R Gamma_s(sigma_Omega))):
       - Suite 1: the principal mathematical constants represented in `verify.py` (including
         half-unit nearest-rounding thresholds where rounded values are shown);
       - Suite 2: directed-rounding spot-checks of U(B) at the 8 sample values
         B in {1, 2, 4, 6, 8, 10, 15, 20} (with strict upper-to-lower certified monotone
         decrease and upper-endpoint convergence bound);
       - Suite 3: directed-rounding spot-checks of (4/(pi*e))*B*e^(-pi*B/2) < L(B) < U(B)
         at the 10 sample values B in {0.5, 1, 1.5, 2, 4, 6, 8, 10, 15, 20}, plus exact
         closed-form shifted-witness excess enclosures at B in {10, 20, 40} (zero quadrature);
       - Suite 4: small-B floor gap L(4/pi) > 20/(pi^2 * e^3) and Corollary 4.3 Jacobi modular
         asymptotic regression b*theta_4(exp(-pi*b/2))^2 / (8*exp(-pi/b)) at b in {0.4, 0.2, 0.1};
       - Suite 5: global directed-rounding certification (using 55-digit arithmetic) of ALL 56
         entries across all 7 proved bound columns of Table 1 (Chord LB, L-envelope
         2*inf_{B>0}[B*delta + L(B)] via global branch-and-bound, exact closed-form
         Proposition 4.2 parametric Witness LB R Gamma_s(sigma_Omega) with certified
         c_s(sigma_Omega) >= c_s, Pure-comb UB 2*inf_{b>0}[b*theta_4(e^(-pi b/2))^2*delta + U(b)]
         via Mean-Value Form derivative pruning, background-padded U-envelope
         2*inf_{B>0}[B*delta + U(B)] via Mean-Value Form derivative pruning, Global
         2*(48*pi/5)^(1/3)*delta^(2/3) UB, and HSSW UB), plus source-level synchronization
         check against `paper/main.tex`.
  2. 55-digit Decimal midpoint checks (`Context(prec=55)`) and a separate binary64
     two-atom diagnostic (NOT outward-rounded validated quadrature or universal proofs):
       - Suite 1 55-digit Decimal midpoint trapezoidal checks of int cosh(xi) w(xi) dxi = 4/pi,
         c(eta) = 2*(K*w)(eta), and Remark 2.2 moment checks;
       - Suite 2 55-digit Decimal midpoint trigonometric `_dec_sin_cos_point` checks of comb
         Fourier summation, half-period contact h_comb(pi/B) = 0, and trapezoidal strip integral
         int h_comb w = U(B);
       - Suite 3 55-digit Decimal sampled-grid checks of primal witness sigma_Omega feasibility,
         Cauchy-residue identities, and an independent < 1e-40 trapezoidal quadrature cross-check
         of the exact closed-form I(Omega) formula at Omega in {1.5, 4.0, 10.0};
       - Suite 4 55-digit Decimal midpoint Newton root-finding illustrations at delta down to
         1e-100, and a separate binary64 (IEEE 754 float) dense v-grid two-atom diagnostic at
         c_s in {0.5, 1/sqrt(3)}.
  3. Static source and receipt hygiene check (Suite 6): checks Lean source files,
     exact expected declaration inventories (26 Lean declarations, 20 mapped in THEOREM_MAP.json),
     `BUILD_RECEIPT.log` (`[AXIOM GATE PASSED]`), `THEOREM_MAP.json`, and full Table 1
     (including c_s column and all 7 bound columns) sync against `paper/main.tex`
     (not a substitute for running `lake build`).

Raises `VerificationError` on any violation.
"""

from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
import json
import math
from pathlib import Path
import re


class VerificationError(Exception):
    """Raised when a mathematical invariant or certificate check fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


# ==============================================================================
# 55-DIGIT DIRECTED-ROUNDING INTERVAL ENGINE (PURE STDLIB DECIMAL + FRACTION)
# Strictly independent of ambient decimal.getcontext() precision or rounding mode:
# every Decimal operation uses explicit _CTX_DN / _CTX_UP / local Context methods,
# .copy_negate(), or .copy_abs().
# ==============================================================================
_PREC = 55
_CTX_DN = Context(prec=_PREC, rounding=ROUND_FLOOR)
_CTX_UP = Context(prec=_PREC, rounding=ROUND_CEILING)

_D0 = Decimal(0)
_D1 = Decimal(1)
_D2 = Decimal(2)
_D3 = Decimal(3)
_D4 = Decimal(4)
_D5 = Decimal(5)
_D7 = Decimal(7)
_D8 = Decimal(8)
_D15 = Decimal(15)
_D16 = Decimal(16)
_D20 = Decimal(20)
_D28 = Decimal(28)
_D32 = Decimal(32)
_D384 = Decimal(384)
_DHALF = Decimal("0.5")
_D1E_2 = Decimal("0.01")
_D1E_3 = Decimal("0.001")
_D1E_6 = Decimal("0.000001")
_D1E_10 = Decimal("0.0000000001")
_D1E_12 = Decimal("0.000000000001")


def _fmt_dn(x, q=_D1E_6):
    """Format Decimal rounded strictly DOWN to quantum q, isolated from ambient decimal.getcontext()."""
    return str(_CTX_DN.quantize(x, q))


def _fmt_up(x, q=_D1E_6):
    """Format Decimal rounded strictly UP to quantum q, isolated from ambient decimal.getcontext()."""
    return str(_CTX_UP.quantize(x, q))


def _fmt_sci_up(x):
    """Format non-negative Decimal in 2-decimal scientific notation rounded UP, isolated from ambient context."""
    if x == _D0:
        return "0.00e+00"
    xa = x.copy_abs()
    exp = xa.adjusted()
    sctx = Context(prec=12, rounding=ROUND_CEILING)
    mant = sctx.multiply(xa, Decimal(f"1e{-exp}"))
    mant_q = sctx.quantize(mant, _D1E_2)
    if mant_q >= Decimal("10"):
        mant_q = Decimal("1.00")
        exp += 1
    sign = "+" if exp >= 0 else "-"
    return f"{mant_q}e{sign}{abs(exp):02d}"


def _frac_to_dec_bounds(fr):
    return (
        _CTX_DN.divide(Decimal(fr.numerator), Decimal(fr.denominator)),
        _CTX_UP.divide(Decimal(fr.numerator), Decimal(fr.denominator)),
    )


def _atan_inv_bounds(k, n_terms=44):
    """Self-proving alternating-series enclosure for atan(1/k) (k >= 5)."""
    s_even = Fraction(0)
    for m in range(2 * n_terms + 1):
        term = Fraction(1, (2 * m + 1) * (k ** (2 * m + 1)))
        s_even += term if (m % 2 == 0) else -term
    s_odd = s_even - Fraction(1, (4 * n_terms + 3) * (k ** (4 * n_terms + 3)))
    return (
        _CTX_DN.divide(Decimal(s_odd.numerator), Decimal(s_odd.denominator)),
        _CTX_UP.divide(Decimal(s_even.numerator), Decimal(s_even.denominator)),
    )


def _build_certified_constants():
    """Self-proving 55-digit outward enclosures for pi (Machin), e (Taylor), and ln(2)."""
    a5_lo, a5_hi = _atan_inv_bounds(5, 45)
    a239_lo, a239_hi = _atan_inv_bounds(239, 22)
    pi_lo = _CTX_DN.subtract(_CTX_DN.multiply(_D16, a5_lo), _CTX_UP.multiply(_D4, a239_hi))
    pi_hi = _CTX_UP.subtract(_CTX_UP.multiply(_D16, a5_hi), _CTX_DN.multiply(_D4, a239_lo))
    require(pi_lo < pi_hi and _CTX_UP.subtract(pi_hi, pi_lo) < Decimal("1e-50"), "pi enclosure too wide")

    # e = sum_{k=0}^N 1/k! with tail < 1/(N! * N)
    N = 48
    e_lo_f = Fraction(0)
    fact = 1
    for k in range(N + 1):
        if k > 0:
            fact *= k
        e_lo_f += Fraction(1, fact)
    e_hi_f = e_lo_f + Fraction(1, fact * N)
    e_lo, _ = _frac_to_dec_bounds(e_lo_f)
    _, e_hi = _frac_to_dec_bounds(e_hi_f)
    require(e_lo < e_hi and _CTX_UP.subtract(e_hi, e_lo) < Decimal("1e-50"), "e enclosure too wide")

    # ln(2) = 2 * atanh(1/3)
    M = 60
    s_lo = Fraction(0)
    for m in range(M):
        s_lo += Fraction(2, (2 * m + 1) * (3 ** (2 * m + 1)))
    tail = Fraction(9, 4 * (2 * M + 1) * (3 ** (2 * M + 1)))
    ln2_lo, _ = _frac_to_dec_bounds(s_lo)
    _, ln2_hi = _frac_to_dec_bounds(s_lo + tail)
    require(ln2_lo < ln2_hi and _CTX_UP.subtract(ln2_hi, ln2_lo) < Decimal("1e-50"), "ln2 enclosure too wide")

    return pi_lo, pi_hi, e_lo, e_hi, ln2_lo, ln2_hi


_PI_LO, _PI_HI, _E_LO, _E_HI, _LN2_LO, _LN2_HI = _build_certified_constants()
_PI_MID = _CTX_DN.multiply(_CTX_DN.add(_PI_LO, _PI_HI), _DHALF)
_E_MID = _CTX_DN.multiply(_CTX_DN.add(_E_LO, _E_HI), _DHALF)
_LO_THR = _CTX_UP.divide(_D2, _D3)
_HI_THR = _CTX_DN.divide(_D4, _D3)


def _dec_sqrt_dn(x):
    """Self-checked lower bound on sqrt(x) (guards against Decimal.sqrt half-even rounding)."""
    require(x >= _D0, f"sqrt_dn domain error: x={x}")
    if x == _D0:
        return _D0
    r = _CTX_DN.sqrt(x)
    while _CTX_UP.multiply(r, r) > x:
        r = _CTX_DN.next_minus(r)
    require(_CTX_UP.multiply(r, r) <= x, "sqrt lower bound check failed")
    return r


def _dec_sqrt_up(x):
    """Self-checked upper bound on sqrt(x) (guards against Decimal.sqrt half-even rounding)."""
    require(x >= _D0, f"sqrt_up domain error: x={x}")
    if x == _D0:
        return _D0
    r = _CTX_UP.sqrt(x)
    while _CTX_DN.multiply(r, r) < x:
        r = _CTX_UP.next_plus(r)
    require(_CTX_DN.multiply(r, r) >= x, "sqrt upper bound check failed")
    return r


def _dec_cbrt_dn(x):
    """Self-checked 55-digit lower bound on x^(1/3) for x >= 0."""
    require(x >= _D0, f"cbrt_dn domain error: x={x}")
    if x == _D0:
        return _D0
    r = Decimal(f"{float(x) ** (1.0 / 3.0):.16e}")
    for _ in range(14):
        r2 = _CTX_UP.multiply(r, r)
        r3 = _CTX_DN.multiply(r, r2)
        num = _CTX_DN.add(_CTX_DN.multiply(_D2, r3), x)
        r = _CTX_DN.divide(num, _CTX_UP.multiply(_D3, r2))
    while _CTX_UP.multiply(_CTX_UP.multiply(r, r), r) > x:
        r = _CTX_DN.next_minus(r)
    require(_CTX_UP.multiply(_CTX_UP.multiply(r, r), r) <= x, "cbrt lower bound check failed")
    return r


def _dec_cbrt_up(x):
    """Self-checked 55-digit upper bound on x^(1/3) for x >= 0."""
    require(x >= _D0, f"cbrt_up domain error: x={x}")
    if x == _D0:
        return _D0
    r = Decimal(f"{float(x) ** (1.0 / 3.0):.16e}")
    for _ in range(14):
        r2 = _CTX_DN.multiply(r, r)
        r3 = _CTX_UP.multiply(r, r2)
        num = _CTX_UP.add(_CTX_UP.multiply(_D2, r3), x)
        r = _CTX_UP.divide(num, _CTX_DN.multiply(_D3, r2))
    while _CTX_DN.multiply(_CTX_DN.multiply(r, r), r) < x:
        r = _CTX_UP.next_plus(r)
    require(_CTX_DN.multiply(_CTX_DN.multiply(r, r), r) >= x, "cbrt upper bound check failed")
    return r


def _dec_cbrt_iv(x_iv):
    require(x_iv[0] >= _D0, f"cbrt_iv domain error: {x_iv}")
    return (_dec_cbrt_dn(x_iv[0]), _dec_cbrt_up(x_iv[1]))


def _iv_add(a, b):
    return (_CTX_DN.add(a[0], b[0]), _CTX_UP.add(a[1], b[1]))


def _iv_sub(a, b):
    return (_CTX_DN.subtract(a[0], b[1]), _CTX_UP.subtract(a[1], b[0]))


def _iv_neg(a):
    return (a[1].copy_negate(), a[0].copy_negate())


def _iv_mul(a, b):
    p_dn = [
        _CTX_DN.multiply(a[0], b[0]),
        _CTX_DN.multiply(a[0], b[1]),
        _CTX_DN.multiply(a[1], b[0]),
        _CTX_DN.multiply(a[1], b[1]),
    ]
    p_up = [
        _CTX_UP.multiply(a[0], b[0]),
        _CTX_UP.multiply(a[0], b[1]),
        _CTX_UP.multiply(a[1], b[0]),
        _CTX_UP.multiply(a[1], b[1]),
    ]
    return (min(p_dn), max(p_up))


def _iv_div_pos(a, b):
    """Divide interval a by strictly positive interval b (b[0] > 0)."""
    require(b[0] > _D0, f"Division by non-positive interval: {b}")
    q_dn = [
        _CTX_DN.divide(a[0], b[0]),
        _CTX_DN.divide(a[0], b[1]),
        _CTX_DN.divide(a[1], b[0]),
        _CTX_DN.divide(a[1], b[1]),
    ]
    q_up = [
        _CTX_UP.divide(a[0], b[0]),
        _CTX_UP.divide(a[0], b[1]),
        _CTX_UP.divide(a[1], b[0]),
        _CTX_UP.divide(a[1], b[1]),
    ]
    return (min(q_dn), max(q_up))


def _pow_pos_iv(base_iv, exp_int):
    """Certified outward enclosure of base^exp_int for base_iv >= 0 and integer exp_int >= 0."""
    require(base_iv[0] >= _D0 and exp_int >= 0, f"pow_pos_iv domain error: {base_iv}, {exp_int}")
    p_dn, p_up = _D1, _D1
    b_dn, b_up = base_iv
    e = exp_int
    while e > 0:
        if e & 1:
            p_dn = _CTX_DN.multiply(p_dn, b_dn)
            p_up = _CTX_UP.multiply(p_up, b_up)
        b_dn = _CTX_DN.multiply(b_dn, b_dn)
        b_up = _CTX_UP.multiply(b_up, b_up)
        e >>= 1
    return (p_dn, p_up)


def _dec_ln_point_bounds(y):
    """Certified outward bounds [lo, hi] containing ln(y) for y > 0."""
    require(y > _D0, f"ln domain error: y={y}")
    k = 0
    m = y
    while m > _HI_THR:
        m = _CTX_DN.multiply(m, _DHALF)
        k += 1
    while m < _LO_THR:
        m = _CTX_DN.multiply(m, _D2)
        k -= 1
    if k >= 0:
        pow2 = Decimal(1 << k)
        m_lo = _CTX_DN.divide(y, pow2)
        m_hi = _CTX_UP.divide(y, pow2)
    else:
        pow2 = Decimal(1 << (-k))
        m_lo = _CTX_DN.multiply(y, pow2)
        m_hi = _CTX_UP.multiply(y, pow2)
    z_lo = _CTX_DN.subtract(_D1, _CTX_UP.divide(_D2, _CTX_DN.add(m_lo, _D1)))
    z_hi = _CTX_UP.subtract(_D1, _CTX_DN.divide(_D2, _CTX_UP.add(m_hi, _D1)))

    def _atanh2(z):
        if z == _D0:
            return _D0, _D0
        neg = z < _D0
        za = z.copy_negate() if neg else z
        z2_dn = _CTX_DN.multiply(za, za)
        z2_up = _CTX_UP.multiply(za, za)
        p_dn, p_up = za, za
        s_dn, s_up = _D0, _D0
        M = 38
        for j in range(M):
            den = Decimal(2 * j + 1)
            s_dn = _CTX_DN.add(s_dn, _CTX_DN.divide(p_dn, den))
            s_up = _CTX_UP.add(s_up, _CTX_UP.divide(p_up, den))
            p_dn = _CTX_DN.multiply(p_dn, z2_dn)
            p_up = _CTX_UP.multiply(p_up, z2_up)
        one_m_z2_dn = _CTX_DN.subtract(_D1, z2_up)
        require(one_m_z2_dn > _D0, "atanh contraction check failed")
        tail_up = _CTX_UP.divide(p_up, _CTX_DN.multiply(Decimal(2 * M + 1), one_m_z2_dn))
        r_lo = _CTX_DN.multiply(_D2, s_dn)
        r_hi = _CTX_UP.multiply(_D2, _CTX_UP.add(s_up, tail_up))
        return (r_hi.copy_negate(), r_lo.copy_negate()) if neg else (r_lo, r_hi)

    l_lo, _ = _atanh2(z_lo)
    _, l_hi = _atanh2(z_hi)
    if k >= 0:
        kd = Decimal(k)
        return (_CTX_DN.add(l_lo, _CTX_DN.multiply(kd, _LN2_LO)),
                _CTX_UP.add(l_hi, _CTX_UP.multiply(kd, _LN2_HI)))
    kd = Decimal(-k)
    return (_CTX_DN.subtract(l_lo, _CTX_UP.multiply(kd, _LN2_HI)),
            _CTX_UP.subtract(l_hi, _CTX_DN.multiply(kd, _LN2_LO)))


def _dec_ln_iv(iv):
    require(iv[0] > _D0, f"ln interval domain error: {iv}")
    lo, _ = _dec_ln_point_bounds(iv[0])
    _, hi = _dec_ln_point_bounds(iv[1])
    return (lo, hi)


def _dec_exp_pos_small_iv(r_iv):
    """Certified outward enclosure of exp(r) for r_iv subset [0, 1]."""
    r_lo, r_hi = r_iv
    require(r_lo >= _D0 and r_hi <= _D1, f"exp small range error: {r_iv}")
    s_lo, s_hi = _D1, _D1
    t_lo, t_hi = _D1, _D1
    N = 45
    for k in range(1, N + 1):
        kd = Decimal(k)
        t_lo = _CTX_DN.divide(_CTX_DN.multiply(t_lo, r_lo), kd)
        t_hi = _CTX_UP.divide(_CTX_UP.multiply(t_hi, r_hi), kd)
        s_lo = _CTX_DN.add(s_lo, t_lo)
        s_hi = _CTX_UP.add(s_hi, t_hi)
    next_hi = _CTX_UP.divide(_CTX_UP.multiply(t_hi, r_hi), Decimal(N + 1))
    factor_up = _CTX_UP.divide(Decimal(N + 2), Decimal(N + 1))
    tail_hi = _CTX_UP.multiply(next_hi, factor_up)
    return (s_lo, _CTX_UP.add(s_hi, tail_hi))


def _dec_exp_point_bounds(x):
    """Certified outward bounds [lo, hi] containing exp(x) for any Decimal x."""
    if x == _D0:
        return (_D1, _D1)
    if x < _D0:
        lo_p, hi_p = _dec_exp_point_bounds(x.copy_negate())
        return (_CTX_DN.divide(_D1, hi_p), _CTX_UP.divide(_D1, lo_p))
    k = int(_CTX_DN.divide(x, _LN2_HI))
    if k < 0:
        k = 0
    r_lo = _CTX_DN.subtract(x, _CTX_UP.multiply(Decimal(k), _LN2_HI))
    r_hi = _CTX_UP.subtract(x, _CTX_DN.multiply(Decimal(k), _LN2_LO))
    while r_lo < _D0:
        k -= 1
        r_lo = _CTX_DN.subtract(x, _CTX_UP.multiply(Decimal(k), _LN2_HI))
        r_hi = _CTX_UP.subtract(x, _CTX_DN.multiply(Decimal(k), _LN2_LO))
    while r_hi > _D1:
        k += 1
        r_lo = _CTX_DN.subtract(x, _CTX_UP.multiply(Decimal(k), _LN2_HI))
        r_hi = _CTX_UP.subtract(x, _CTX_DN.multiply(Decimal(k), _LN2_LO))
    require(r_lo >= _D0 and r_hi <= _D1, f"exp reduction failed: r=[{r_lo}, {r_hi}]")
    er_lo, er_hi = _dec_exp_pos_small_iv((r_lo, r_hi))
    if k == 0:
        return (er_lo, er_hi)
    pow2 = Decimal(1 << k) if k > 0 else Decimal(1 << (-k))
    if k > 0:
        return (_CTX_DN.multiply(er_lo, pow2), _CTX_UP.multiply(er_hi, pow2))
    return (_CTX_DN.divide(er_lo, pow2), _CTX_UP.divide(er_hi, pow2))


def _dec_exp_iv(iv):
    lo, _ = _dec_exp_point_bounds(iv[0])
    _, hi = _dec_exp_point_bounds(iv[1])
    return (lo, hi)


def _dec_cosh_iv(iv):
    ep = _dec_exp_iv(iv)
    em = _dec_exp_iv(_iv_neg(iv))
    return _iv_mul((_DHALF, _DHALF), _iv_add(ep, em))


def _dec_sinh_iv(iv):
    ep = _dec_exp_iv(iv)
    em = _dec_exp_iv(_iv_neg(iv))
    return _iv_mul((_DHALF, _DHALF), _iv_sub(ep, em))


# ==============================================================================
# MIDPOINT 55-DIGIT HELPERS (FOR NUMERICAL CONSISTENCY CHECKS, NOT ENCLOSURES)
# ==============================================================================
def _dec_sin_cos_point(x):
    """55-digit midpoint Decimal sin(x), cos(x) for numerical consistency checks (NOT an enclosure)."""
    ctx = Context(prec=55)
    two_pi = ctx.multiply(_D2, _PI_MID)
    k = int(ctx.divide(x, two_pi).to_integral_value(context=ctx))
    r = ctx.subtract(x, ctx.multiply(Decimal(k), two_pi))
    halvings = 0
    while r.copy_abs() > Decimal("0.25"):
        r = ctx.multiply(r, _DHALF)
        halvings += 1
    r2 = ctx.multiply(r, r)
    s = r
    term = r
    for n in range(1, 24):
        term = ctx.divide(ctx.multiply(term.copy_negate(), r2), Decimal((2 * n) * (2 * n + 1)))
        s = ctx.add(s, term)
    c = _D1
    term = _D1
    for n in range(1, 24):
        term = ctx.divide(ctx.multiply(term.copy_negate(), r2), Decimal((2 * n - 1) * (2 * n)))
        c = ctx.add(c, term)
    for _ in range(halvings):
        s_new = ctx.multiply(_D2, ctx.multiply(s, c))
        c_new = ctx.subtract(ctx.multiply(c, c), ctx.multiply(s, s))
        s, c = s_new, c_new
    return s, c


def _dec_exp_mid(x):
    lo, hi = _dec_exp_point_bounds(x)
    return _CTX_DN.multiply(_CTX_DN.add(lo, hi), _DHALF)


def _dec_cosh_mid(x):
    ep = _dec_exp_mid(x)
    em = _CTX_DN.divide(_D1, ep)
    return _CTX_DN.multiply(_CTX_DN.add(ep, em), _DHALF)


def _dec_sinh_mid(x):
    ep = _dec_exp_mid(x)
    em = _CTX_DN.divide(_D1, ep)
    return _CTX_DN.multiply(_CTX_DN.subtract(ep, em), _DHALF)


# ==============================================================================
# CORE FUNCTIONS: L(B), theta_4(q), U(B), U'(B), c(eta), phi(z)
# ==============================================================================
def L_of_B_iv(B_iv):
    """Certified 55-digit outward enclosure for L(B) = (B + 2/pi)*(2/pi) / (2 cosh^2(pi B/4 + 1/2))."""
    pi_iv = (_PI_LO, _PI_HI)
    two_over_pi = _iv_div_pos((_D2, _D2), pi_iv)
    num = _iv_mul(_iv_add(B_iv, two_over_pi), two_over_pi)
    arg = _iv_add(_iv_mul(_iv_div_pos(pi_iv, (_D4, _D4)), B_iv), (_DHALF, _DHALF))
    ch = _dec_cosh_iv(arg)
    den = _iv_mul((_D2, _D2), _iv_mul(ch, ch))
    return _iv_div_pos(num, den)


def R_of_Omega_iv(om_iv):
    """Certified 55-digit outward enclosure for the exact positive remainder
    R(Omega) = pi*Omega*exp(-pi*Omega)/(1 - exp(-pi*Omega))
               + 2*pi*Omega*(1 + Omega^2)*exp(-pi*Omega)/(3*(1 - exp(-2*pi*Omega)))
    (well-conditioned in the Omega >= 1.5 regime used in Suites 3 and 5, satisfying R(Omega) = O(Omega^3 * exp(-pi*Omega)))."""
    require(om_iv[0] > _D0, f"R_of_Omega domain error: {om_iv}")
    pi_iv = (_PI_LO, _PI_HI)
    po = _iv_mul(pi_iv, om_iv)
    em = _dec_exp_iv(_iv_neg(po))
    em2 = _iv_mul(em, em)
    one_m_em = _iv_sub((_D1, _D1), em)
    one_m_em2 = _iv_sub((_D1, _D1), em2)
    require(one_m_em[0] > _D0 and one_m_em2[0] > _D0, f"R_of_Omega exp domain error: {om_iv}")
    t1 = _iv_div_pos(_iv_mul(po, em), one_m_em)
    om2 = _iv_mul(om_iv, om_iv)
    num2 = _iv_mul(_iv_mul((_D2, _D2), po), _iv_mul(_iv_add((_D1, _D1), om2), em))
    den2 = _iv_mul((_D3, _D3), one_m_em2)
    t2 = _iv_div_pos(num2, den2)
    return _iv_add(t1, t2)


def I_of_Omega_iv(om_iv):
    """Certified 55-digit outward enclosure for the exact Proposition 4.2 witness integral
    I(Omega) = int_R sin^2(Omega x / 2) / (sinh^2(x) cosh^2(x/2)) dx
             = (pi*Omega/2)*coth(pi*Omega/2) - 4/3 + pi*Omega*(1 + Omega^2)/(3*sinh(pi*Omega))
             = pi*Omega/2 - 4/3 + R(Omega)  (for all Omega > 0)."""
    require(om_iv[0] > _D0, f"I_of_Omega domain error: {om_iv}")
    pi_iv = (_PI_LO, _PI_HI)
    half_po = _iv_mul(_iv_div_pos(pi_iv, (_D2, _D2)), om_iv)
    four_thirds = _iv_div_pos((_D4, _D4), (_D3, _D3))
    R_iv = R_of_Omega_iv(om_iv)
    return _iv_add(_iv_sub(half_po, four_thirds), R_iv)


def witness_cs_RG_iv(om_iv):
    """Certified 55-digit outward enclosures for the closed-form parametric primal witness curve
    (c_s(sigma_Omega), R Gamma_s(sigma_Omega)) = (1 - I(Omega)/(pi cosh^2(pi Omega/4)), Omega^2/cosh^2(pi Omega/4))."""
    require(om_iv[0] > _D0, f"witness_cs_RG domain error: {om_iv}")
    pi_iv = (_PI_LO, _PI_HI)
    arg = _iv_div_pos(_iv_mul(pi_iv, om_iv), (_D4, _D4))
    ch = _dec_cosh_iv(arg)
    ch2 = _iv_mul(ch, ch)
    I_iv = I_of_Omega_iv(om_iv)
    delta_iv = _iv_div_pos(I_iv, _iv_mul(pi_iv, ch2))
    cs_iv = _iv_sub((_D1, _D1), delta_iv)
    rg_iv = _iv_div_pos(_iv_mul(om_iv, om_iv), ch2)
    return cs_iv, rg_iv


def witness_excess_rescaled_iv(B_iv, t_iv):
    """Certified 55-digit outward enclosure for the exact rescaled shifted-witness excess
    E(B, B+t) / (B * exp(-pi*B/2))
      = (4/pi) * exp(-pi*t/2) / (1 + exp(-pi*Omega/2))^2 * [ (pi/2)*(Omega*t/B) + 4/3 - R(Omega) ]
    with Omega = B + t > 0 (zero numerical quadrature; well-conditioned in the Omega >= 1.5 regime used in Suite 3)."""
    pi_iv = (_PI_LO, _PI_HI)
    pi_half = _iv_div_pos(pi_iv, (_D2, _D2))
    om_iv = _iv_add(B_iv, t_iv)
    require(B_iv[0] > _D0 and om_iv[0] > _D0, f"witness_excess domain error: B={B_iv}, t={t_iv}")
    em_om = _dec_exp_iv(_iv_neg(_iv_mul(pi_half, om_iv)))
    one_p = _iv_add((_D1, _D1), em_om)
    pref = _iv_div_pos(
        _iv_mul((_D4, _D4), _dec_exp_iv(_iv_neg(_iv_mul(pi_half, t_iv)))),
        _iv_mul(pi_iv, _iv_mul(one_p, one_p)),
    )
    four_thirds = _iv_div_pos((_D4, _D4), (_D3, _D3))
    term_shift = _iv_mul(pi_half, _iv_div_pos(_iv_mul(om_iv, t_iv), B_iv))
    bracket = _iv_sub(_iv_add(term_shift, four_thirds), R_of_Omega_iv(om_iv))
    return _iv_mul(pref, bracket)


def _s_of_q_point(q):
    """Certified 55-digit outward enclosure for s(q) = 1 - theta_4(q) = 2 sum_{k>=1} (-1)^(k-1) q^(k^2)."""
    require(_D0 < q and q < _D1, f"s(q) domain error: q={q}")
    s_lo, s_hi = _D0, _D0
    rel_tol = _CTX_UP.multiply(q, Decimal("1e-53"))
    k = 1
    while True:
        k2 = k * k
        p_dn, p_up = _pow_pos_iv((q, q), k2)
        term_dn = _CTX_DN.multiply(_D2, p_dn)
        term_up = _CTX_UP.multiply(_D2, p_up)
        if k % 2 == 1:
            s_lo = _CTX_DN.add(s_lo, term_dn)
            s_hi = _CTX_UP.add(s_hi, term_up)
        else:
            s_lo = _CTX_DN.subtract(s_lo, term_up)
            s_hi = _CTX_UP.subtract(s_hi, term_dn)
        if k >= 2 and term_up <= rel_tol:
            if k % 2 == 1:
                s_lo = _CTX_DN.subtract(s_lo, term_up)
            else:
                s_hi = _CTX_UP.add(s_hi, term_up)
            break
        k += 1
        require(k < 200, "theta4 alternating series failed to converge")
    require(s_lo > _D0 and s_hi < _D1, f"s(q) out of (0,1): [{s_lo}, {s_hi}]")
    return (s_lo, s_hi)


def one_minus_theta4_sq_iv(q_iv):
    """Cancellation-free certified outward enclosure for 1 - theta_4(q)^2 = s(q)*(2 - s(q)) on (0, 1).
    Uses strict monotonicity of s(q)*(2 - s(q)) in q on (0, 1) (via Jacobi's triple product) to avoid
    interval dependency loss on wide q_iv and catastrophic cancellation at tiny q."""
    require(_D0 < q_iv[0] and q_iv[1] < _D1, f"theta4 domain error: {q_iv}")
    s0 = _s_of_q_point(q_iv[0])
    s1 = _s_of_q_point(q_iv[1])
    lo = _iv_mul(s0, _iv_sub((_D2, _D2), s0))[0]
    hi = _iv_mul(s1, _iv_sub((_D2, _D2), s1))[1]
    require(lo > _D0 and hi < _D1, f"1 - theta4^2 out of (0,1): [{lo}, {hi}]")
    return (lo, hi)


def theta4_iv(q_iv):
    """Certified outward enclosure for Jacobi theta_4(q) = 1 - s(q) (strictly decreasing on (0, 1))."""
    require(_D0 < q_iv[0] and q_iv[1] < _D1, f"theta4 domain error: {q_iv}")
    s0 = _s_of_q_point(q_iv[0])
    s1 = _s_of_q_point(q_iv[1])
    lo = _CTX_DN.subtract(_D1, s1[1])
    hi = _CTX_UP.subtract(_D1, s0[0])
    require(lo > _D0 and hi < _D1, f"theta4 out of (0,1): [{lo}, {hi}]")
    return (lo, hi)


def U_of_B_parts_iv(B_iv):
    """Certified 55-digit outward enclosures for the two terms (T_1(B), T_2(B)) of
    U(B) = T_1(B) + T_2(B), where
      T_1(B) = B*(1 - theta_4(q)^2),
      T_2(B) = 2*B * sum_{n>=1} (1 + n^2 B^2) / cosh^2(pi n B / 2).

    Tail bound (unconditionally rigorous for all q in (0, 1)):
      Since 1/cosh^2(pi j B / 2) = 4 q^(2j) / (1 + q^(2j))^2 < 4 q^(2j),
      putting x = q_hi^2 < 1 and m = J + 1 gives the exact closed-form upper bound
        sum_{j>=m} 4 (1 + j^2 B^2) x^j
          = 4 x^m * [ (1 + m^2 B^2)/(1 - x) + B^2 * (2 m x/(1 - x)^2 + x(1 + x)/(1 - x)^3) ],
      evaluated with every numerator rounded UP and every (1 - x) denominator rounded DOWN.
    """
    require(B_iv[0] > _D0, f"U_of_B domain error: {B_iv}")
    pi_iv = (_PI_LO, _PI_HI)
    pi_half = _iv_div_pos(pi_iv, (_D2, _D2))
    q_iv = _dec_exp_iv(_iv_neg(_iv_mul(pi_half, B_iv)))
    one_m_th4_sq = one_minus_theta4_sq_iv(q_iv)
    term1 = _iv_mul(B_iv, one_m_th4_sq)

    s_lo, s_hi = _D0, _D0
    x_up = _CTX_UP.multiply(q_iv[1], q_iv[1])
    omx_dn = _CTX_DN.subtract(_D1, x_up)
    require(omx_dn > _D0, "U_of_B tail domain failed: q_hi^2 >= 1")
    B_hi = B_iv[1]
    B2_hi = _CTX_UP.multiply(B_hi, B_hi)
    omx2_dn = _CTX_DN.multiply(omx_dn, omx_dn)
    omx3_dn = _CTX_DN.multiply(omx2_dn, omx_dn)
    rel_tol = _CTX_UP.multiply(one_m_th4_sq[0], Decimal("1e-53"))
    n = 1
    while True:
        nd = Decimal(n)
        nB = _iv_mul((nd, nd), B_iv)
        num = _iv_add((_D1, _D1), _iv_mul(nB, nB))
        arg = _iv_mul(pi_half, nB)
        ch = _dec_cosh_iv(arg)
        den = _iv_mul(ch, ch)
        t_iv = _iv_div_pos(num, den)
        s_lo = _CTX_DN.add(s_lo, t_iv[0])
        s_hi = _CTX_UP.add(s_hi, t_iv[1])
        if t_iv[1] <= rel_tol:
            m = n + 1
            xm_up = _pow_pos_iv((x_up, x_up), m)[1]
            m2 = Decimal(m * m)
            part0 = _CTX_UP.divide(_CTX_UP.add(_D1, _CTX_UP.multiply(m2, B2_hi)), omx_dn)
            part1 = _CTX_UP.divide(_CTX_UP.multiply(Decimal(2 * m), x_up), omx2_dn)
            part2 = _CTX_UP.divide(_CTX_UP.multiply(x_up, _CTX_UP.add(_D1, x_up)), omx3_dn)
            bracket = _CTX_UP.add(part0, _CTX_UP.multiply(B2_hi, _CTX_UP.add(part1, part2)))
            tail_up = _CTX_UP.multiply(_D4, _CTX_UP.multiply(xm_up, bracket))
            s_hi = _CTX_UP.add(s_hi, tail_up)
            break
        n += 1
        require(n < 500, "U_of_B series failed to converge")
    term2 = _iv_mul(_iv_mul((_D2, _D2), B_iv), (s_lo, s_hi))
    return term1, term2


def U_of_B_iv(B_iv):
    """Certified 55-digit outward enclosure for U(B) = T_1(B) + T_2(B)."""
    t1, t2 = U_of_B_parts_iv(B_iv)
    return _iv_add(t1, t2)


def U_pure_val_iv(b_iv, cs_iv, delta_iv):
    """Certified 55-digit outward enclosure for the pure-comb dual objective
    2 * [b * theta_4(e^(-pi*b/2))^2 * delta + U(b)]
      = 2 * [b * delta + c_s * T_1(b) + T_2(b)]
    (cancellation-free because T_1(b) = b*(1 - theta_4(q)^2) uses one_minus_theta4_sq_iv)."""
    t1, t2 = U_of_B_parts_iv(b_iv)
    inner = _iv_add(_iv_add(_iv_mul(b_iv, delta_iv), _iv_mul(cs_iv, t1)), t2)
    return _iv_mul((_D2, _D2), inner)


def _s1_iv(q_iv):
    """Certified outward enclosure for s_1(q) = sum_{k>=1} (-1)^(k-1) k^2 q^(k^2) on (0, 1)."""
    require(_D0 < q_iv[0] and q_iv[1] < _D1, f"s1 domain error: {q_iv}")
    s_lo, s_hi = _D0, _D0
    k = 1
    while True:
        k2 = k * k
        p_iv = _pow_pos_iv(q_iv, k2)
        t_iv = _iv_mul((Decimal(k2), Decimal(k2)), p_iv)
        if k % 2 == 1:
            s_lo = _CTX_DN.add(s_lo, t_iv[0])
            s_hi = _CTX_UP.add(s_hi, t_iv[1])
        else:
            s_lo = _CTX_DN.subtract(s_lo, t_iv[1])
            s_hi = _CTX_UP.subtract(s_hi, t_iv[0])
        if k >= 4 and t_iv[1] <= Decimal("1e-25"):
            ratio_chk = _CTX_UP.multiply(
                Decimal((k + 1) * (k + 1)),
                _pow_pos_iv((q_iv[1], q_iv[1]), 2 * k + 1)[1],
            )
            if ratio_chk < Decimal(k2):
                if k % 2 == 1:
                    s_lo = _CTX_DN.subtract(s_lo, t_iv[1])
                else:
                    s_hi = _CTX_UP.add(s_hi, t_iv[1])
                break
        k += 1
        require(k < 200, "s1 alternating series failed to converge")
    return (s_lo, s_hi)


def U_deriv_parts_iv(B_iv):
    """Certified 55-digit outward enclosures for (T_1'(B), T_2'(B)), where
    U'(B) = T_1'(B) + T_2'(B). Used for Mean-Value Form derivative pruning in Suite 5."""
    require(B_iv[0] > _D0, f"U_deriv domain error: {B_iv}")
    pi_iv = (_PI_LO, _PI_HI)
    pi_half = _iv_div_pos(pi_iv, (_D2, _D2))
    q_iv = _dec_exp_iv(_iv_neg(_iv_mul(pi_half, B_iv)))
    one_m_th4_sq = one_minus_theta4_sq_iv(q_iv)
    th4 = theta4_iv(q_iv)
    s1 = _s1_iv(q_iv)
    t1p = _iv_sub(
        one_m_th4_sq,
        _iv_mul(_iv_mul((_D2, _D2), pi_iv), _iv_mul(B_iv, _iv_mul(th4, s1))),
    )

    s_lo, s_hi = _D0, _D0
    B2 = _iv_mul(B_iv, B_iv)
    B3 = _iv_mul(B2, B_iv)
    x_up = _CTX_UP.multiply(q_iv[1], q_iv[1])
    omx_dn = _CTX_DN.subtract(_D1, x_up)
    require(omx_dn > _D0, "U_deriv tail domain failed")
    n = 1
    while True:
        nd = Decimal(n)
        n_iv = (nd, nd)
        n2_iv = (Decimal(n * n), Decimal(n * n))
        arg = _iv_mul(pi_half, _iv_mul(n_iv, B_iv))
        ch = _dec_cosh_iv(arg)
        sh = _dec_sinh_iv(arg)
        th = _iv_div_pos(sh, ch)
        ch2 = _iv_mul(ch, ch)
        part1 = _iv_div_pos(_iv_add((_D1, _D1), _iv_mul((_D3, _D3), _iv_mul(n2_iv, B2))), ch2)
        part2_num = _iv_mul(_iv_mul(pi_iv, n_iv), _iv_mul(_iv_add(B_iv, _iv_mul(n2_iv, B3)), th))
        part2 = _iv_div_pos(part2_num, ch2)
        gn = _iv_sub(part1, part2)
        s_lo = _CTX_DN.add(s_lo, gn[0])
        s_hi = _CTX_UP.add(s_hi, gn[1])
        if n >= 3 and max(gn[0].copy_abs(), gn[1].copy_abs()) <= Decimal("1e-22"):
            m = n + 1
            xm_up = _pow_pos_iv((x_up, x_up), m)[1]
            B_hi, B2_hi, B3_hi = B_iv[1], B2[1], B3[1]
            C_B = _CTX_UP.add(
                _CTX_UP.add(_CTX_UP.multiply(_PI_HI, B_hi), _CTX_UP.multiply(_D3, B2_hi)),
                _CTX_UP.multiply(_PI_HI, B3_hi),
            )
            omx2 = _CTX_DN.multiply(omx_dn, omx_dn)
            omx3 = _CTX_DN.multiply(omx2, omx_dn)
            omx4 = _CTX_DN.multiply(omx3, omx_dn)
            sum0 = _CTX_UP.divide(xm_up, omx_dn)
            p1 = _CTX_UP.divide(Decimal(m * m * m), omx_dn)
            p2 = _CTX_UP.divide(_CTX_UP.multiply(Decimal(3 * m * m), x_up), omx2)
            p3 = _CTX_UP.divide(
                _CTX_UP.multiply(Decimal(3 * m), _CTX_UP.multiply(x_up, _CTX_UP.add(_D1, x_up))),
                omx3,
            )
            poly4 = _CTX_UP.add(_CTX_UP.add(_D1, _CTX_UP.multiply(_D4, x_up)), _CTX_UP.multiply(x_up, x_up))
            p4 = _CTX_UP.divide(_CTX_UP.multiply(x_up, poly4), omx4)
            sum3 = _CTX_UP.multiply(xm_up, _CTX_UP.add(_CTX_UP.add(p1, p2), _CTX_UP.add(p3, p4)))
            tail_up = _CTX_UP.multiply(_D4, _CTX_UP.add(sum0, _CTX_UP.multiply(C_B, sum3)))
            s_lo = _CTX_DN.subtract(s_lo, tail_up)
            s_hi = _CTX_UP.add(s_hi, tail_up)
            break
        n += 1
        require(n < 300, "U_deriv series failed to converge")
    t2p = _iv_mul((_D2, _D2), (s_lo, s_hi))
    return t1p, t2p


def U_deriv_iv(B_iv):
    """Certified 55-digit outward enclosure for U'(B) = T_1'(B) + T_2'(B) on B_iv > 0."""
    t1p, t2p = U_deriv_parts_iv(B_iv)
    return _iv_add(t1p, t2p)


def U_pure_deriv_iv(b_iv, cs_iv, delta_iv):
    """Certified 55-digit outward enclosure for the derivative with respect to b of
    2 * [b * theta_4(e^(-pi*b/2))^2 * delta + U(b)] = 2 * [b * delta + c_s * T_1(b) + T_2(b)]."""
    t1p, t2p = U_deriv_parts_iv(b_iv)
    inner_p = _iv_add(_iv_add(delta_iv, _iv_mul(cs_iv, t1p)), t2p)
    return _iv_mul((_D2, _D2), inner_p)


def _c_eta_formula(eta):
    """Exact c(eta) = (4/pi^2) * (sinh(2*eta) - 2*eta) / sinh(eta)^3 in 55-digit midpoint Decimal."""
    ctx = Context(prec=55)
    sh = _dec_sinh_mid(eta)
    sh2 = _dec_sinh_mid(ctx.multiply(_D2, eta))
    num = ctx.subtract(sh2, ctx.multiply(_D2, eta))
    den = ctx.multiply(sh, ctx.multiply(sh, sh))
    four_pi2 = ctx.divide(_D4, ctx.multiply(_PI_MID, _PI_MID))
    return ctx.multiply(four_pi2, ctx.divide(num, den))


def _phi_real_mid(x, Omega, eps):
    """Evaluate phi(x) = eps * sin^2(Omega x / 2) / (sinh^2(x) * cosh^2(x/2)) on R (55-digit midpoint)."""
    ctx = Context(prec=55)
    if x == _D0:
        return ctx.divide(ctx.multiply(eps, ctx.multiply(Omega, Omega)), _D4)
    s_val, _ = _dec_sin_cos_point(ctx.multiply(ctx.multiply(Omega, x), _DHALF))
    sh = _dec_sinh_mid(x)
    ch_half = _dec_cosh_mid(ctx.multiply(x, _DHALF))
    num = ctx.multiply(eps, ctx.multiply(s_val, s_val))
    den = ctx.multiply(ctx.multiply(sh, sh), ctx.multiply(ch_half, ch_half))
    return ctx.divide(num, den)


def _re_phi_strip_top(xi, Omega, eps):
    """Evaluate Re phi(xi + i*pi/2) in 55-digit midpoint Decimal.

    At z = xi + i*pi/2 with a = Omega*xi/2 and b = pi*Omega/4:
      sinh(z)^2 = -cosh(xi)^2,
      cosh(z/2)^2 = (1 + i*sinh(xi)) / 2,
      sin(a + i*b)^2 = (1 - cos(2a)*cosh(2b))/2 + (i/2)*sin(2a)*sinh(2b).
    Hence 1 / (sinh(z)^2 * cosh(z/2)^2) = -2*(1 - i*sinh(xi)) / cosh(xi)^4, giving
      Re phi(xi + i*pi/2) = -eps * (1 - cos(2a)*cosh(2b) + sinh(xi)*sin(2a)*sinh(2b)) / cosh(xi)^4.
    """
    ctx = Context(prec=55)
    two_a = ctx.multiply(Omega, xi)
    two_b = ctx.multiply(ctx.multiply(_PI_MID, Omega), _DHALF)
    s2a, c2a = _dec_sin_cos_point(two_a)
    ch2b = _dec_cosh_mid(two_b)
    sh2b = _dec_sinh_mid(two_b)
    ch_xi = _dec_cosh_mid(xi)
    sh_xi = _dec_sinh_mid(xi)
    bracket = ctx.add(
        ctx.subtract(_D1, ctx.multiply(c2a, ch2b)),
        ctx.multiply(sh_xi, ctx.multiply(s2a, sh2b)),
    )
    ch2 = ctx.multiply(ch_xi, ch_xi)
    ch4 = ctx.multiply(ch2, ch2)
    return ctx.divide(ctx.multiply(eps, bracket.copy_negate()), ch4)


# ==============================================================================
# SUITE 1: 55-DIGIT CONSTANT ENCLOSURES & STRIP/REDUCTION CONSISTENCY CHECKS
# ==============================================================================
def suite_1_constants_and_c_eta(
    override_four_over_pi_e_hi=None,
    override_boundary_factor=None,
    override_c_eta_scale=None,
):
    pi_iv = (_PI_LO, _PI_HI)
    e_iv = (_E_LO, _E_HI)
    pi_e = _iv_mul(pi_iv, e_iv)
    four_over_pi = _iv_div_pos((_D4, _D4), pi_iv)
    four_over_pi_e = _iv_div_pos((_D4, _D4), pi_e)
    one_over_pi_e = _iv_div_pos((_D1, _D1), pi_e)
    e3_iv = _iv_mul(_iv_mul(e_iv, e_iv), e_iv)
    one_over_pi_e3 = _iv_div_pos((_D1, _D1), _iv_mul(pi_iv, e3_iv))

    # 1. Certified outward-rounded enclosures for the principal mathematical constants represented in verify.py
    hi_check = Decimal(str(override_four_over_pi_e_hi)) if override_four_over_pi_e_hi is not None else Decimal("0.468399")
    require(four_over_pi_e[0] > Decimal("0.4683986521"), f"4/(pi*e) LB failed: {four_over_pi_e[0]}")
    require(four_over_pi_e[1] < hi_check, f"4/(pi*e) UB failed: {four_over_pi_e[1]} >= {hi_check}")
    require(four_over_pi_e[0] > Decimal("0.4683985"), f"4/(pi*e) must round to 0.468399, got {four_over_pi_e[0]}")

    # Sharpened Proposition 4.2 prefactor (4/pi)*e^(1/3), baseline choice 28/(3*pi*e), and ratios e^(4/3), (3/7)*e^(4/3)
    e_cbrt_iv = _dec_cbrt_iv(e_iv)
    sharp_pref_iv = _iv_mul(four_over_pi, e_cbrt_iv)
    require(
        sharp_pref_iv[0] > Decimal("1.7769489") and sharp_pref_iv[1] < Decimal("1.7769490"),
        f"(4/pi)*e^(1/3) 7-decimal prefix bracket failed: {sharp_pref_iv}",
    )
    baseline_pref_iv = _iv_div_pos((_D28, _D28), _iv_mul((_D3, _D3), pi_e))
    require(
        baseline_pref_iv[0] > Decimal("1.0929295") and baseline_pref_iv[1] < Decimal("1.0929305"),
        f"28/(3*pi*e) 6-digit rounding bracket failed: {baseline_pref_iv}",
    )
    e_four_thirds_iv = _iv_mul(e_iv, e_cbrt_iv)
    require(
        e_four_thirds_iv[0] > Decimal("3.785") and e_four_thirds_iv[1] < Decimal("3.795"),
        f"e^(4/3) 2-digit rounding bracket failed: {e_four_thirds_iv}",
    )
    ratio_37_e43_iv = _iv_mul(_iv_div_pos((_D3, _D3), (_D7, _D7)), e_four_thirds_iv)
    require(
        ratio_37_e43_iv[0] > Decimal("1.6255") and ratio_37_e43_iv[1] < Decimal("1.6265"),
        f"(3/7)*e^(4/3) 3-digit rounding bracket failed: {ratio_37_e43_iv}",
    )

    require(one_over_pi_e[0] > Decimal("0.11709966") and one_over_pi_e[1] < Decimal("0.11709967"),
            f"1/(pi*e) bracket failed: {one_over_pi_e}")
    require(one_over_pi_e3[0] > Decimal("0.0158475") and one_over_pi_e3[1] < Decimal("0.0158485"),
            f"1/(pi*e^3) 6-digit rounding bracket failed: {one_over_pi_e3}")
    one_minus_thr_iv = _iv_sub((_D1, _D1), one_over_pi_e3)
    require(one_minus_thr_iv[0] > Decimal("0.98415") and one_minus_thr_iv[1] < Decimal("0.98425"),
            f"1 - 1/(pi*e^3) 4-digit rounding bracket failed: {one_minus_thr_iv}")

    # Asymptotic O(delta) corridor endpoints & widths (normalized and unnormalized, half-unit nearest checks)
    ln_pi = _dec_ln_iv(pi_iv)
    ln_four_over_pi = _dec_ln_iv(four_over_pi)
    four_thirds_iv = _iv_div_pos((_D4, _D4), (_D3, _D3))
    sharp_corridor_lo = _iv_add(four_thirds_iv, ln_four_over_pi)
    one_plus_ln4 = _iv_add((_D1, _D1), _dec_ln_iv((_D4, _D4)))
    sharp_width = _iv_sub(one_plus_ln4, sharp_corridor_lo)
    one_plus_ln_pi = _iv_add((_D1, _D1), ln_pi)
    unnorm_corridor_lo = _iv_mul(four_over_pi, sharp_corridor_lo)
    unnorm_corridor_hi = _iv_mul(four_over_pi, one_plus_ln4)
    unnorm_width_L = _iv_mul(four_over_pi, one_plus_ln_pi)
    unnorm_width_sharp = _iv_mul(four_over_pi, sharp_width)

    require(ln_four_over_pi[0] > Decimal("0.2415635") and ln_four_over_pi[1] < Decimal("0.2415645"),
            f"ln(4/pi) 6-digit rounding bracket failed: {ln_four_over_pi}")
    require(sharp_corridor_lo[0] > Decimal("1.5748975") and sharp_corridor_lo[1] < Decimal("1.5748985"),
            f"4/3 + ln(4/pi) 6-digit rounding bracket failed: {sharp_corridor_lo}")
    require(one_plus_ln4[0] > Decimal("2.3862935") and one_plus_ln4[1] < Decimal("2.3862945"),
            f"1 + ln(4) 6-digit rounding bracket failed: {one_plus_ln4}")
    require(sharp_width[0] > Decimal("0.8113965") and sharp_width[1] < Decimal("0.8113975"),
            f"ln(pi) - 1/3 6-digit rounding bracket failed: {sharp_width}")
    require(one_plus_ln_pi[0] > Decimal("2.1447295") and one_plus_ln_pi[1] < Decimal("2.1447305"),
            f"1 + ln(pi) 6-digit rounding bracket failed: {one_plus_ln_pi}")
    require(unnorm_corridor_lo[0] > Decimal("2.005215") and unnorm_corridor_lo[1] < Decimal("2.005225"),
            f"(4/pi)*(4/3 + ln(4/pi)) 5-digit rounding bracket failed: {unnorm_corridor_lo}")
    require(unnorm_corridor_hi[0] > Decimal("3.038315") and unnorm_corridor_hi[1] < Decimal("3.038325"),
            f"(4/pi)*(1 + ln(4)) 5-digit rounding bracket failed: {unnorm_corridor_hi}")
    require(unnorm_width_L[0] > Decimal("2.73075") and unnorm_width_L[1] < Decimal("2.73085"),
            f"(4/pi)*(1 + ln(pi)) 4-digit rounding bracket failed: {unnorm_width_L}")
    require(unnorm_width_sharp[0] > Decimal("1.03305") and unnorm_width_sharp[1] < Decimal("1.03315"),
            f"(4/pi)*(ln(pi) - 1/3) 4-digit rounding bracket failed: {unnorm_width_sharp}")

    # Proof threshold inequalities in Corollary 4.3 and boundary value 2*L(0)
    three_plus_ln_pi = _iv_add((_D3, _D3), ln_pi)
    two_minus_ln_4pi = _iv_sub((_D2, _D2), ln_four_over_pi)
    two_L0_iv = _iv_mul((_D2, _D2), L_of_B_iv((_D0, _D0)))
    require(three_plus_ln_pi[0] > Decimal("4.144"), f"3 + ln(pi) <= 4.144: {three_plus_ln_pi}")
    require(two_minus_ln_4pi[1] < Decimal("1.759"), f"2 - ln(4/pi) >= 1.759: {two_minus_ln_4pi}")
    require(two_L0_iv[0] > Decimal("0.3187345") and two_L0_iv[1] < Decimal("0.3187355"),
            f"2*L(0) 6-digit rounding bracket failed: {two_L0_iv}")

    # HSSW stiff gap 32/(3*pi) - pi and Remark 2.2 global (1-c_s)^(2/3) prefactor 2*(48*pi/5)^(1/3)
    hssw_gap = _iv_sub(_iv_div_pos((_D32, _D32), _iv_mul((_D3, _D3), pi_iv)), pi_iv)
    require(hssw_gap[0] > Decimal("0.2537125") and hssw_gap[1] < Decimal("0.2537135"),
            f"HSSW stiff gap 6-digit rounding bracket failed: {hssw_gap}")
    global_23_const = _dec_cbrt_iv(_iv_div_pos(_iv_mul((_D384, _D384), pi_iv), (_D5, _D5)))
    require(global_23_const[0] > Decimal("6.22535") and global_23_const[1] < Decimal("6.22545"),
            f"2*(48*pi/5)^(1/3) 4-digit rounding bracket failed: {global_23_const}")

    # 2. Midpoint 55-digit numerical check of boundary-atom identity: int_R cosh(xi) w(xi) dxi = 4/pi
    ctx = Context(prec=55)
    h = Decimal("0.09")
    N_grid = 680
    total_w_cosh = ctx.divide(_D2, _PI_MID)
    for k in range(1, N_grid + 1):
        xi = ctx.multiply(Decimal(k), h)
        ch = _dec_cosh_mid(xi)
        val = ctx.divide(_D4, ctx.multiply(_PI_MID, ctx.multiply(ch, ch)))
        total_w_cosh = ctx.add(total_w_cosh, val)
    total_w_cosh = ctx.multiply(total_w_cosh, h)
    expected_factor = Decimal(str(override_boundary_factor)) if override_boundary_factor is not None else _D4
    expected_boundary = ctx.divide(expected_factor, _PI_MID)
    err_boundary = ctx.subtract(total_w_cosh, expected_boundary).copy_abs()
    require(err_boundary < Decimal("1e-42"),
            f"Boundary-atom integral mismatch: got {total_w_cosh}, expected {expected_boundary}, err={err_boundary}")

    # 3. Midpoint 55-digit numerical check of c(eta) = 2*(K*w)(eta) at sample eta values
    scale_c = Decimal(str(override_c_eta_scale)) if override_c_eta_scale is not None else _D1
    max_c_err = _D0
    h_c = Decimal("0.09")
    N_c = 440
    for eta_str in ("0.5", "1.0", "2.5"):
        eta = Decimal(eta_str)
        acc = _D0
        for k in range(-N_c, N_c + 1):
            xi = ctx.multiply(Decimal(k), h_c)
            ch_xi = _dec_cosh_mid(xi)
            ch_diff = _dec_cosh_mid(ctx.subtract(xi, eta))
            w_val = ctx.divide(_D2, ctx.multiply(_PI_MID, ctx.multiply(ch_xi, ctx.multiply(ch_xi, ch_xi))))
            k_val = ctx.divide(_D1, ctx.multiply(_PI_MID, ch_diff))
            acc = ctx.add(acc, ctx.multiply(k_val, w_val))
        two_kw = ctx.multiply(_D2, ctx.multiply(acc, h_c))
        c_exact = ctx.multiply(scale_c, _c_eta_formula(eta))
        err = ctx.subtract(two_kw, c_exact).copy_abs()
        if err > max_c_err:
            max_c_err = err
    require(max_c_err < Decimal("1e-40"), f"c(eta) != 2*(K*w)(eta): max_err={max_c_err}")

    # 4. Midpoint check of Proposition 2.1 / Remark 2.2 fourth moment int u^4 dsigma_0 = 8/15
    # Under u = sech(xi), dsigma_0 = sech^2(xi) dxi on [0, infty), so int_0^1 u^4 dsigma_0 = (1/2) int_R sech^6(xi) dxi.
    acc_u4 = _D1
    for k in range(1, N_grid + 1):
        xi = ctx.multiply(Decimal(k), h)
        ch = _dec_cosh_mid(xi)
        ch2 = ctx.multiply(ch, ch)
        ch6 = ctx.multiply(ch2, ctx.multiply(ch2, ch2))
        acc_u4 = ctx.add(acc_u4, ctx.divide(_D2, ch6))
    int_u4 = ctx.multiply(_DHALF, ctx.multiply(acc_u4, h))
    err_u4 = ctx.subtract(int_u4, ctx.divide(_D8, _D15)).copy_abs()
    require(err_u4 < Decimal("1e-38"), f"int u^4 dsigma_0 != 8/15: err={err_u4}")

    return {
        "four_over_pi_e_lo": _fmt_dn(four_over_pi_e[0], _D1E_12),
        "sharpened_prefactor_4_over_pi_e13_lo": _fmt_dn(sharp_pref_iv[0], _D1E_12),
        "baseline_prefactor_28_over_3pie_lo": _fmt_dn(baseline_pref_iv[0], _D1E_12),
        "sharpened_corridor_outward": f"[{_fmt_dn(sharp_corridor_lo[0], _D1E_6)}, {_fmt_up(one_plus_ln4[1], _D1E_6)}]",
        "boundary_atom_err": _fmt_sci_up(err_boundary),
        "max_c_eta_err": _fmt_sci_up(max_c_err),
        "sigma0_u4_moment_err": _fmt_sci_up(err_u4),
    }


# ==============================================================================
# SUITE 2: PART A — JACOBI-DN UNIFORM COMB & UPPER BOUND U(B)
# ==============================================================================
def suite_2_partA_jacobi_comb(override_theta4_shift=None):
    ctx = Context(prec=55)
    pi_iv = (_PI_LO, _PI_HI)
    pi_half = _iv_div_pos(pi_iv, (_D2, _D2))

    # 1. Certified outward-rounded U(B) spot-checks at 8 sample values B in {1, 2, 4, 6, 8, 10, 15, 20}:
    #    strict upper-to-lower certified monotone decrease and upper-endpoint convergence bound < 4.000001
    prev_ratio_iv = None
    ratios_outward = {}
    ratio_b20_iv = None
    for B_int in (1, 2, 4, 6, 8, 10, 15, 20):
        B_iv = (Decimal(B_int), Decimal(B_int))
        U_iv = U_of_B_iv(B_iv)
        q_iv = _dec_exp_iv(_iv_neg(_iv_mul(pi_half, B_iv)))
        scale_iv = _iv_mul(B_iv, q_iv)
        ratio_iv = _iv_div_pos(U_iv, scale_iv)
        require(ratio_iv[0] > _D4, f"U(B)/scale not strictly above 4 at B={B_int}: {ratio_iv}")
        if prev_ratio_iv is not None:
            require(ratio_iv[1] < prev_ratio_iv[0],
                    f"U(B)/scale strict upper-to-lower monotonicity failed at B={B_int}: {ratio_iv[1]} >= {prev_ratio_iv[0]}")
        prev_ratio_iv = ratio_iv
        if B_int == 20:
            ratio_b20_iv = ratio_iv
        ratios_outward[B_int] = f"[{_fmt_dn(ratio_iv[0], _D1E_10)}, {_fmt_up(ratio_iv[1], _D1E_10)}]"
    require(ratio_b20_iv is not None and ratio_b20_iv[1] < Decimal("4.000001"),
            f"U(20)/scale upper endpoint did not approach 4: {ratio_b20_iv}")

    # 2. Midpoint 55-digit Fourier summation, half-period contact, and strip integral consistency checks
    max_comb_err = _D0
    max_int_err = _D0
    shift = Decimal(str(override_theta4_shift)) if override_theta4_shift is not None else _D0
    for B_int in (2, 4, 8):
        B_dec = Decimal(B_int)
        period = ctx.divide(ctx.multiply(_D2, _PI_MID), B_dec)
        q_iv = _dec_exp_iv(_iv_neg(_iv_mul(pi_half, (B_dec, B_dec))))
        th4_iv = theta4_iv(q_iv)
        th4_mid = ctx.multiply(ctx.add(th4_iv[0], th4_iv[1]), _DHALF)
        floor_val = ctx.add(ctx.multiply(B_dec, ctx.multiply(th4_mid, th4_mid)), shift)

        for frac in ("0", "0.5", "1.0", "0.37"):
            xi = ctx.multiply(Decimal(frac), ctx.divide(_PI_MID, B_dec))
            K_max = int(140 * B_int / 6) + 25
            s_direct = _D0
            for k in range(-K_max, K_max + 1):
                arg = ctx.subtract(xi, ctx.multiply(Decimal(k), period))
                if arg.copy_abs() < Decimal("135"):
                    s_direct = ctx.add(s_direct, ctx.divide(_D2, _dec_cosh_mid(arg)))
            s_fourier = B_dec
            n = 1
            while True:
                nd = Decimal(n)
                _, c_val = _dec_sin_cos_point(ctx.multiply(nd, ctx.multiply(B_dec, xi)))
                ch_val = _dec_cosh_mid(ctx.multiply(ctx.multiply(_PI_MID, _DHALF), ctx.multiply(nd, B_dec)))
                term = ctx.divide(ctx.multiply(_D2, ctx.multiply(B_dec, c_val)), ch_val)
                s_fourier = ctx.add(s_fourier, term)
                if ctx.divide(_D1, ch_val).copy_abs() < Decimal("1e-52"):
                    break
                n += 1
            err = ctx.subtract(s_direct, s_fourier).copy_abs()
            if err > max_comb_err:
                max_comb_err = err
            h_val = ctx.subtract(s_fourier, floor_val)
            require(h_val >= Decimal("-1e-45"),
                    f"h_comb({xi}) < 0 at B={B_int}: {h_val}")
            if frac == "1.0":
                require(h_val.copy_abs() < Decimal("1e-42"),
                        f"h_comb at half-period pi/B must vanish: got {h_val}")

        U_iv = U_of_B_iv((B_dec, B_dec))
        U_mid = ctx.multiply(ctx.add(U_iv[0], U_iv[1]), _DHALF)
        h_step = Decimal("0.1")
        N_int = 420
        acc = _D0
        a_coeffs = []
        n = 1
        while True:
            nd = Decimal(n)
            ch_val = _dec_cosh_mid(ctx.multiply(ctx.multiply(_PI_MID, _DHALF), ctx.multiply(nd, B_dec)))
            a_n = ctx.divide(ctx.multiply(_D2, B_dec), ch_val)
            a_coeffs.append((nd, a_n))
            if a_n.copy_abs() < Decimal("1e-50"):
                break
            n += 1
        c0 = ctx.subtract(B_dec, floor_val)
        for j in range(-N_int, N_int + 1):
            xi = ctx.multiply(Decimal(j), h_step)
            h_val = c0
            for nd, a_n in a_coeffs:
                _, cv = _dec_sin_cos_point(ctx.multiply(nd, ctx.multiply(B_dec, xi)))
                h_val = ctx.add(h_val, ctx.multiply(a_n, cv))
            ch_xi = _dec_cosh_mid(xi)
            w_val = ctx.divide(_D2, ctx.multiply(_PI_MID, ctx.multiply(ch_xi, ctx.multiply(ch_xi, ch_xi))))
            acc = ctx.add(acc, ctx.multiply(h_val, w_val))
        int_val = ctx.multiply(acc, h_step)
        err_int = ctx.subtract(int_val, U_mid).copy_abs()
        if err_int > max_int_err:
            max_int_err = err_int

    require(max_comb_err < Decimal("1e-45"), f"Comb Fourier identity failed: max_err={max_comb_err}")
    require(max_int_err < Decimal("1e-35"), f"int h_comb w dxi != U(B): max_err={max_int_err}")
    return {
        "max_comb_fourier_err": _fmt_sci_up(max_comb_err),
        "max_strip_integral_err": _fmt_sci_up(max_int_err),
        "U_over_scale_B10": ratios_outward[10],
        "U_over_scale_B20": ratios_outward[20],
    }


# ==============================================================================
# SUITE 3: PART B & PROPOSITION 4.2 — PRIMAL WITNESS sigma_Omega & SHARPENING
# ==============================================================================
def suite_3_partB_primal_witness(
    override_eps_scale=None,
    override_L_scale=None,
    override_poisson_shift=None,
):
    ctx = Context(prec=55)
    pi_iv = (_PI_LO, _PI_HI)
    e_iv = (_E_LO, _E_HI)
    pi_half = _iv_div_pos(pi_iv, (_D2, _D2))
    c1_iv = _iv_div_pos((_D4, _D4), _iv_mul(pi_iv, e_iv))

    eps_scale = Decimal(str(override_eps_scale)) if override_eps_scale is not None else _D1
    L_scale = Decimal(str(override_L_scale)) if override_L_scale is not None else _D1
    p_shift = Decimal(str(override_poisson_shift)) if override_poisson_shift is not None else _D0

    max_norm_err = _D0
    max_conv_err = _D0
    max_excess_err = _D0
    max_ratio_w = _D0

    # 1. Certified outward-rounded spot-checks of (4/(pi e)) B e^{-pi B/2} < L(B) < U(B)
    #    at 10 sample values B in {0.5, 1, 1.5, 2, 4, 6, 8, 10, 15, 20}
    for B_str in ("0.5", "1", "1.5", "2", "4", "6", "8", "10", "15", "20"):
        B_dec = Decimal(B_str)
        B_iv = (B_dec, B_dec)
        L_iv = L_of_B_iv(B_iv)
        U_iv = U_of_B_iv(B_iv)
        q_iv = _dec_exp_iv(_iv_neg(_iv_mul(pi_half, B_iv)))
        minorant_iv = _iv_mul(c1_iv, _iv_mul(B_iv, q_iv))
        require(minorant_iv[1] < L_iv[0], f"Global minorant failed at B={B_str}: {minorant_iv[1]} >= {L_iv[0]}")
        require(L_iv[1] < U_iv[0], f"L(B) >= U(B) at B={B_str}")

    # 2. Sampled 55-digit midpoint checks of primal witness sigma_Omega (Omega = B + 2/pi) at B in {1.5, 4, 8}
    for B_str in ("1.5", "4", "8"):
        B_dec = Decimal(B_str)
        Omega = ctx.add(B_dec, ctx.divide(_D2, _PI_MID))
        ch_om = _dec_cosh_mid(ctx.multiply(ctx.multiply(_PI_MID, Omega), Decimal("0.25")))
        eps = ctx.multiply(eps_scale, ctx.divide(_D1, ctx.multiply(_PI_MID, ctx.multiply(ch_om, ch_om))))

        for i in range(0, 201):
            xi = ctx.multiply(Decimal(i), Decimal("0.08"))
            re_val = _re_phi_strip_top(xi, Omega, eps)
            ch_xi = _dec_cosh_mid(xi)
            w_val = ctx.divide(_D2, ctx.multiply(_PI_MID, ctx.multiply(ch_xi, ctx.multiply(ch_xi, ch_xi))))
            ratio = ctx.divide(re_val.copy_abs(), w_val)
            if ratio > max_ratio_w:
                max_ratio_w = ratio
            require(re_val.copy_abs() <= w_val,
                    f"|Re phi(xi + i pi/2)| > w(xi) at B={B_str}, xi={xi}: ratio={ratio}")

        h_q = Decimal("0.09")
        N_q = 440
        acc_norm = _D0
        acc_exc = _D0
        tau_cache = []
        for j in range(-N_q, N_q + 1):
            xi = ctx.multiply(Decimal(j), h_q)
            re_val = _re_phi_strip_top(xi, Omega, eps)
            ch_xi = _dec_cosh_mid(xi)
            tau_cache.append((xi, re_val))
            acc_norm = ctx.add(acc_norm, ctx.multiply(ch_xi, re_val))
            obj_w = ctx.subtract(ctx.divide(_D2, ch_xi), B_dec)
            acc_exc = ctx.add(acc_exc, ctx.multiply(obj_w, re_val))
        norm_val = ctx.multiply(acc_norm, h_q)
        exc_strip = ctx.multiply(acc_exc, h_q)
        if norm_val.copy_abs() > max_norm_err:
            max_norm_err = norm_val.copy_abs()

        for eta_str in ("0.0", "0.4", "1.2", "3.0"):
            eta = Decimal(eta_str)
            acc_k = _D0
            for xi, re_val in tau_cache:
                ch_d = _dec_cosh_mid(ctx.subtract(xi, eta))
                acc_k = ctx.add(acc_k, ctx.divide(re_val, ctx.multiply(_PI_MID, ch_d)))
            conv_val = ctx.add(ctx.multiply(acc_k, h_q), p_shift)
            phi_eta = _phi_real_mid(eta, Omega, eps)
            require(conv_val >= Decimal("-1e-30") and phi_eta >= _D0,
                    f"Poisson domination failed at B={B_str}, eta={eta_str}: conv={conv_val}")
            err_c = ctx.subtract(conv_val, phi_eta).copy_abs()
            if err_c > max_conv_err:
                max_conv_err = err_c

        # Exact closed-form Cauchy excess 2*pi*phi_Omega(0) - B*eps*I(Omega) (zero numerical quadrature!)
        I_om_iv = I_of_Omega_iv((Omega, Omega))
        I_om_mid = ctx.multiply(ctx.add(I_om_iv[0], I_om_iv[1]), _DHALF)
        int_phi = ctx.multiply(eps, I_om_mid)
        phi0 = _phi_real_mid(_D0, Omega, eps)
        exc_cauchy = ctx.subtract(ctx.multiply(ctx.multiply(_D2, _PI_MID), phi0), ctx.multiply(B_dec, int_phi))
        err_e = ctx.subtract(exc_strip, exc_cauchy).copy_abs()
        if err_e > max_excess_err:
            max_excess_err = err_e
        L_iv = L_of_B_iv((B_dec, B_dec))
        L_scaled = ctx.multiply(L_scale, L_iv[1])
        require(exc_cauchy > L_scaled,
                f"Primal excess <= L(B) at B={B_str}: excess={exc_cauchy}, L={L_scaled}")

    require(max_norm_err < Decimal("1e-28"), f"Normalization integral nonzero: {max_norm_err}")
    require(max_conv_err < Decimal("1e-28"), f"Poisson convolution (K*dtau) != phi(eta): {max_conv_err}")
    require(max_excess_err < Decimal("1e-28"), f"Primal excess strip vs Cauchy mismatch: {max_excess_err}")

    # 3. Proposition 4.2 exact closed-form I(Omega) identity & shifted-witness verification:
    # (a) Cross-check exact closed-form I(Omega) = (pi*Om/2)*coth(pi*Om/2) - 4/3 + pi*Om*(1+Om^2)/(3*sinh(pi*Om))
    #     against independent 55-digit trapezoidal quadrature to < 1e-40 at Omega in {1.5, 4.0, 10.0}
    max_I_quad_err = _D0
    max_I_form_err = _D0
    for om_str in ("1.5", "4.0", "10.0"):
        om = Decimal(om_str)
        om_iv = (om, om)
        I_iv = I_of_Omega_iv(om_iv)
        # Cross-check cancellation-free R(Omega) form against direct coth/sinh formula
        po = _iv_mul(pi_iv, om_iv)
        half_po = _iv_mul((_DHALF, _DHALF), po)
        t1_coth = _iv_mul(half_po, _iv_div_pos(_dec_cosh_iv(half_po), _dec_sinh_iv(half_po)))
        t3_sinh = _iv_div_pos(
            _iv_mul(po, _iv_add((_D1, _D1), _iv_mul(om_iv, om_iv))),
            _iv_mul((_D3, _D3), _dec_sinh_iv(po)),
        )
        I_coth_iv = _iv_add(_iv_sub(t1_coth, _iv_div_pos((_D4, _D4), (_D3, _D3))), t3_sinh)
        require(I_iv[0] <= I_coth_iv[1] and I_coth_iv[0] <= I_iv[1],
                f"I(Omega) coth/sinh and R(Omega) enclosures disjoint at Omega={om_str}")
        form_gap = max(_CTX_UP.subtract(I_iv[1], I_coth_iv[0]), _CTX_UP.subtract(I_coth_iv[1], I_iv[0]))
        if form_gap > max_I_form_err:
            max_I_form_err = form_gap

        # Independent 55-digit trapezoidal quadrature cross-check (h = 0.04, N = 1200, cutoff x = 48)
        I_mid = ctx.multiply(ctx.add(I_iv[0], I_iv[1]), _DHALF)
        h_q_i = Decimal("0.04")
        N_q_i = 1200
        acc_i = ctx.divide(ctx.multiply(om, om), _D4)
        for k in range(1, N_q_i + 1):
            x = ctx.multiply(Decimal(k), h_q_i)
            sv, _ = _dec_sin_cos_point(ctx.multiply(ctx.multiply(om, x), _DHALF))
            sh = _dec_sinh_mid(x)
            ch_h = _dec_cosh_mid(ctx.multiply(x, _DHALF))
            den = ctx.multiply(ctx.multiply(sh, sh), ctx.multiply(ch_h, ch_h))
            acc_i = ctx.add(acc_i, ctx.divide(ctx.multiply(_D2, ctx.multiply(sv, sv)), den))
        I_quad = ctx.multiply(acc_i, h_q_i)
        err_i = ctx.subtract(I_mid, I_quad).copy_abs()
        if err_i > max_I_quad_err:
            max_I_quad_err = err_i
    require(max_I_quad_err < Decimal("1e-40"),
            f"Exact closed-form I(Omega) disagreed with quadrature: max_err={max_I_quad_err}")

    # (b) Shifted primal witness sigma_{Omega_*} with optimal shift t_* = -2/(3*pi):
    #     verify feasibility at B = 4 and 55-digit outward-rounded closed-form excess enclosures at B = 10, 20, 40
    t_star_iv = _iv_neg(_iv_div_pos((_D2, _D2), _iv_mul((_D3, _D3), pi_iv)))
    t_star_mid = ctx.divide(_D2, ctx.multiply(_D3, _PI_MID)).copy_negate()
    B_chk = _D4
    Om_chk = ctx.add(B_chk, t_star_mid)
    ch_om_chk = _dec_cosh_mid(ctx.multiply(ctx.multiply(_PI_MID, Om_chk), Decimal("0.25")))
    eps_chk = ctx.divide(_D1, ctx.multiply(_PI_MID, ctx.multiply(ch_om_chk, ch_om_chk)))
    for i in range(0, 101):
        xi = ctx.multiply(Decimal(i), Decimal("0.1"))
        re_val = _re_phi_strip_top(xi, Om_chk, eps_chk)
        ch_xi = _dec_cosh_mid(xi)
        w_val = ctx.divide(_D2, ctx.multiply(_PI_MID, ctx.multiply(ch_xi, ctx.multiply(ch_xi, ch_xi))))
        require(re_val.copy_abs() <= w_val, f"Shifted witness domination failed at B=4, xi={xi}")

    # Exact closed-form 55-digit outward-rounded enclosures for E(B, B+t_*)/(B e^{-pi B/2}) at B in {10, 20, 40}
    sharp_pref_iv = _iv_mul(_iv_div_pos((_D4, _D4), pi_iv), _dec_cbrt_iv(e_iv))
    shifted_ratios_outward = {}
    rescaled_40_iv = None
    for B_int in (10, 20, 40):
        B_iv = (Decimal(B_int), Decimal(B_int))
        rescaled_iv = witness_excess_rescaled_iv(B_iv, t_star_iv)
        require(rescaled_iv[0] > sharp_pref_iv[1],
                f"Shifted witness rescaled excess not strictly above (4/pi)e^(1/3) at B={B_int}: {rescaled_iv}")
        if B_int == 40:
            rescaled_40_iv = rescaled_iv
        shifted_ratios_outward[B_int] = f"[{_fmt_dn(rescaled_iv[0], _D1E_6)}, {_fmt_up(rescaled_iv[1], _D1E_6)}]"

    diff_40_up = _CTX_UP.subtract(rescaled_40_iv[1], sharp_pref_iv[0])
    require(diff_40_up < Decimal("0.005"),
            f"Shifted witness at B=40 did not approach (4/pi)e^(1/3): upper diff={diff_40_up}")

    return {
        "max_abs_re_phi_over_w_up": _fmt_up(max_ratio_w, _D1E_6),
        "max_norm_err": _fmt_sci_up(max_norm_err),
        "max_poisson_conv_err": _fmt_sci_up(max_conv_err),
        "max_excess_identity_err": _fmt_sci_up(max_excess_err),
        "prop42_I_omega_quad_err": _fmt_sci_up(max_I_quad_err),
        "prop42_I_omega_form_gap": _fmt_sci_up(max_I_form_err),
        "prop42_shifted_ratios_outward": shifted_ratios_outward,
    }


# ==============================================================================
# SUITE 4: COROLLARY 4.3 — FENCHEL-LEGENDRE MINIMIZATION & TWO-TERM LAW
# ==============================================================================
def suite_4_two_term_asymptotics(override_B_convexity=None):
    ctx = Context(prec=55)
    pi_iv = (_PI_LO, _PI_HI)
    e_iv = (_E_LO, _E_HI)
    four_over_pi = _iv_div_pos((_D4, _D4), pi_iv)
    c1_iv = _iv_div_pos((_D4, _D4), _iv_mul(pi_iv, e_iv))
    c1_mid = ctx.multiply(ctx.add(c1_iv[0], c1_iv[1]), _DHALF)
    sharp_c_iv = _iv_mul(four_over_pi, _dec_cbrt_iv(e_iv))
    sharp_c_mid = ctx.multiply(ctx.add(sharp_c_iv[0], sharp_c_iv[1]), _DHALF)
    e3_iv = _iv_mul(_iv_mul(e_iv, e_iv), e_iv)
    delta_thr_iv = _iv_div_pos((_D1, _D1), _iv_mul(pi_iv, e3_iv))

    # 1. Spot-check g''(B) = (pi*c1/2)*((pi/2)*B - 2)*exp(-pi B/2) > 0 at B = 1.28 > 4/pi
    #    (the analytic proof on all of (4/pi, infty) is in paper/main.pdf, Corollary 4.3).
    B_test = Decimal(str(override_B_convexity)) if override_B_convexity is not None else Decimal("1.28")
    gpp_factor = ctx.subtract(ctx.multiply(ctx.multiply(_PI_MID, _DHALF), B_test), _D2)
    require(gpp_factor > _D0, f"g''(B) not strictly positive at B={B_test}: factor={gpp_factor}")

    # 2. Certified outward-rounded small-B floor gap: L(4/pi) > 20/(pi^2 e^3) >= g(4/pi)
    L_at_4pi = L_of_B_iv(four_over_pi)
    twenty_over_pi2_e3 = _iv_div_pos((_D20, _D20), _iv_mul(_iv_mul(pi_iv, pi_iv), e3_iv))
    require(twenty_over_pi2_e3[1] < L_at_4pi[0],
            f"Small-B floor gap failed: {twenty_over_pi2_e3[1]} >= {L_at_4pi[0]}")

    # 2b. Certified 55-digit regression check of Corollary 4.3 Jacobi imaginary transformation
    #     asymptotic: b * theta_4(exp(-pi*b/2))^2 = 2 * theta_2(exp(-2*pi/b))^2 ~ 8 * exp(-pi/b)
    #     as b -> 0+ (verifies ratio -> 1.000000000000 at b in {0.4, 0.2, 0.1}).
    pi_half = _iv_div_pos(pi_iv, (_D2, _D2))
    modular_ratios = {}
    q12 = Decimal("0.000000000001")
    for b_str, tol_str in (("0.4", "1e-12"), ("0.2", "1e-25"), ("0.1", "1e-40")):
        b_d = Decimal(b_str)
        b_iv = (b_d, b_d)
        q_iv = _dec_exp_iv(_iv_neg(_iv_mul(pi_half, b_iv)))
        th4_iv = theta4_iv(q_iv)
        lhs_iv = _iv_mul(b_iv, _iv_mul(th4_iv, th4_iv))
        rhs_iv = _iv_mul((_D8, _D8), _dec_exp_iv(_iv_neg(_iv_div_pos(pi_iv, b_iv))))
        ratio_iv = _iv_div_pos(lhs_iv, rhs_iv)
        tol_d = Decimal(tol_str)
        require(
            ratio_iv[0] > _CTX_DN.subtract(_D1, tol_d)
            and ratio_iv[1] < _CTX_UP.add(_D1, tol_d),
            f"Jacobi modular asymptotic ratio failed at b={b_str}: {ratio_iv}",
        )
        ratio_mid = ctx.multiply(ctx.add(ratio_iv[0], ratio_iv[1]), _DHALF)
        modular_ratios[b_str] = str(ctx.quantize(ratio_mid, q12))

    # 3. Midpoint Newton illustrations for both global minorant c1 = 4/(pi*e) and sharpened C_* = (4/pi)*e^(1/3)
    ln_2_over_pi_lo = _dec_ln_iv(_iv_div_pos((_D2, _D2), pi_iv))[0]
    ln_4_over_pi_lo = _dec_ln_iv(four_over_pi)[0]
    sharp_corridor_lo = _iv_add(_iv_div_pos((_D4, _D4), (_D3, _D3)), _dec_ln_iv(four_over_pi))[0]
    one_plus_ln4_hi = _iv_add((_D1, _D1), _dec_ln_iv((_D4, _D4)))[1]
    two_over_pi = ctx.divide(_D2, _PI_MID)
    four_over_pi_mid = ctx.divide(_D4, _PI_MID)

    def _newton_y_star(c_coeff, d, l1, l2):
        y = ctx.add(l1, l2)
        for _ in range(40):
            ey = _dec_exp_mid(y.copy_negate())
            f_val = ctx.subtract(ctx.multiply(c_coeff, ctx.multiply(ctx.subtract(y, _D1), ey)), d)
            fp_val = ctx.multiply(c_coeff, ctx.multiply(ctx.subtract(_D2, y), ey))
            step = ctx.divide(f_val, fp_val)
            y = ctx.subtract(y, step)
            if step.copy_abs() < Decimal("1e-48"):
                break
        return y

    rem_lb_last = None
    rem_sharp_last = None
    rem_ub_last = None
    for delta_str in ("0.01", "0.001", "1e-5", "1e-10", "1e-20", "1e-100"):
        d = Decimal(delta_str)
        require(d <= delta_thr_iv[0], f"delta={delta_str} exceeds 1/(pi e^3)")
        inv_d = ctx.divide(_D1, d)
        l1 = _dec_ln_point_bounds(inv_d)[0]
        l2 = _dec_ln_point_bounds(l1)[0]

        y = _newton_y_star(c1_mid, d, l1, l2)
        require(y > _D2, f"Stationary y_* <= 2 at delta={delta_str}")
        two_g_star = ctx.multiply(
            four_over_pi_mid,
            ctx.multiply(d, ctx.add(y, ctx.divide(y, ctx.subtract(y, _D1)))),
        )
        lb_expl = ctx.multiply(four_over_pi_mid, ctx.multiply(d, ctx.add(ctx.add(l1, l2), ln_2_over_pi_lo)))
        require(lb_expl < two_g_star, f"Explicit LB >= 2g* at delta={delta_str}")

        y_sharp = _newton_y_star(sharp_c_mid, d, l1, l2)
        require(y_sharp > _D2, f"Sharpened stationary y_* <= 2 at delta={delta_str}")
        two_g_sharp = ctx.multiply(
            four_over_pi_mid,
            ctx.multiply(d, ctx.add(y_sharp, ctx.divide(y_sharp, ctx.subtract(y_sharp, _D1)))),
        )

        ln4_mid = _dec_ln_point_bounds(_D4)[0]
        B_u = ctx.multiply(two_over_pi, ctx.add(ctx.add(l1, l2), ln4_mid))
        U_u = U_of_B_iv((B_u, B_u))[1]
        ub_val = ctx.multiply(_D2, ctx.add(ctx.multiply(B_u, d), U_u))
        require(two_g_star < two_g_sharp and two_g_sharp < ub_val,
                f"Envelope ordering violated at delta={delta_str}")

        rem_lb = ctx.subtract(ctx.divide(two_g_star, ctx.multiply(four_over_pi_mid, d)), ctx.add(l1, l2))
        rem_sharp = ctx.subtract(ctx.divide(two_g_sharp, ctx.multiply(four_over_pi_mid, d)), ctx.add(l1, l2))
        rem_ub = ctx.subtract(ctx.divide(ub_val, ctx.multiply(four_over_pi_mid, d)), ctx.add(l1, l2))
        rem_lb_last, rem_sharp_last, rem_ub_last = rem_lb, rem_sharp, rem_ub

    require(
        rem_lb_last > ln_4_over_pi_lo and rem_lb_last < _CTX_UP.add(ln_4_over_pi_lo, Decimal("0.03")),
        f"Global-minorant asymptotic LB remainder out of corridor: {rem_lb_last}",
    )
    require(
        rem_sharp_last > sharp_corridor_lo and rem_sharp_last < _CTX_UP.add(sharp_corridor_lo, Decimal("0.03")),
        f"Sharpened asymptotic LB remainder out of corridor: {rem_sharp_last}",
    )
    require(
        rem_ub_last > _CTX_DN.subtract(one_plus_ln4_hi, Decimal("0.01"))
        and rem_ub_last < _CTX_UP.add(one_plus_ln4_hi, Decimal("0.04")),
        f"Asymptotic UB remainder out of corridor: {rem_ub_last}",
    )

    # 4. Separate binary64 (IEEE 754 float) dense v-grid two-atom diagnostic for
    #    (1 - q)*delta_0 + q*delta_{u_1} quoted in Section 5 (non-certified numerical evidence,
    #    isolated from decimal.getcontext()).
    two_atom_gaps = {}
    v_grid = [10.0 ** (-5.0 + 8.0 * j / 4000.0) for j in range(4001)]
    rhs_grid = [1.0 - (v * v / math.sqrt(1.0 + v * v)) * math.asinh(1.0 / v) for v in v_grid]
    for label, cs_f, q_val, gap_lo, gap_hi in (
        ("0.500", 0.5, 0.9999982842, 1.34e-6, 1.36e-6),
        ("1/sqrt(3)", 1.0 / math.sqrt(3.0), 0.9999558822, 4.61e-5, 4.63e-5),
    ):
        m_f = math.pi * cs_f / 4.0
        u1_f = m_f / q_val
        require(0.0 < u1_f < 1.0, f"Two-atom u1 out of (0,1) at cs={label}: {u1_f}")
        min_slack = min(
            rhs - q_val / (1.0 + (v / u1_f) ** 2) for v, rhs in zip(v_grid, rhs_grid)
        )
        require(min_slack >= 0.0, f"Two-atom dense-grid feasibility failed at cs={label}: {min_slack}")
        gap_f = math.pi * cs_f * cs_f * (1.0 - q_val) / q_val
        require(gap_lo < gap_f < gap_hi, f"Two-atom HSSW gap out of bracket at cs={label}: {gap_f}")
        two_atom_gaps[label] = f"{gap_f:.6e}"

    return {
        "jacobi_modular_ratios": modular_ratios,
        "two_atom_hssw_gaps": two_atom_gaps,
        "delta_1e-100_rem_lb_global_dn": _fmt_dn(rem_lb_last, _D1E_6),
        "delta_1e-100_rem_lb_sharp_dn": _fmt_dn(rem_sharp_last, _D1E_6),
        "delta_1e-100_rem_ub_up": _fmt_up(rem_ub_last, _D1E_6),
        "corridor_sharp_outward": f"[{_fmt_dn(sharp_corridor_lo, _D1E_6)}, {_fmt_up(one_plus_ln4_hi, _D1E_6)}]",
    }


# ==============================================================================
# SUITE 5: GLOBAL 55-DIGIT CERTIFICATION OF ALL 56 ENTRIES IN TABLE 1
# ==============================================================================
# Table 1 self-certified outward-rounded 6-decimal entries across all 7 proved bounds
# (every column proved in paper/main.pdf and certified to the displayed precision using
# 55-digit directed-rounding arithmetic: lower bounds rounded DOWN, upper bounds rounded UP):
#   (label, tex_cs, cs_dec, disp_chord_lb, disp_thm_lb, disp_wit_lb, wit_omega_str,
#    disp_pure_ub, disp_thm_ub, disp_global23_ub, disp_hssw_ub)
TABLE1_SELF_CERTIFIED_BOUNDS = [
    ("0.5",       "$0.500$",      Decimal("0.5"),   Decimal("1.697652"), Decimal("0.318735"), Decimal("0.712050"), "1.527478285750256", Decimal("2.624381"), Decimal("2.942690"), Decimal("3.921785"), Decimal("2.609908")),
    ("1/sqrt(3)", r"$1/\sqrt{3}$", None,            Decimal("1.435024"), Decimal("0.318735"), Decimal("0.712050"), "1.527478285750256", Decimal("2.368387"), Decimal("2.595638"), Decimal("3.506099"), Decimal("2.348108")),
    ("0.7",       "$0.700$",      Decimal("0.7"),   Decimal("1.018591"), Decimal("0.318735"), Decimal("0.712050"), "1.527478285750256", Decimal("1.880611"), Decimal("1.995863"), Decimal("2.789874"), Decimal("1.855926")),
    ("0.8",       "$0.800$",      Decimal("0.8"),   Decimal("0.679061"), Decimal("0.318735"), Decimal("0.712050"), "1.527478285750256", Decimal("1.397496"), Decimal("1.449540"), Decimal("2.129073"), Decimal("1.384687")),
    ("0.9",       "$0.900$",      Decimal("0.9"),   Decimal("0.339530"), Decimal("0.318735"), Decimal("0.661784"), "1.899046383301932", Decimal("0.811989"), Decimal("0.825424"), Decimal("1.341232"), Decimal("0.850616")),
    ("0.95",      "$0.950$",      Decimal("0.95"),  Decimal("0.169765"), Decimal("0.301912"), Decimal("0.395482"), "2.738783468690521", Decimal("0.459404"), Decimal("0.462853"), Decimal("0.844923"), Decimal("0.560019")),
    ("0.99",      "$0.990$",      Decimal("0.99"),  Decimal("0.033953"), Decimal("0.085806"), Decimal("0.103903"), "4.126957981585785", Decimal("0.115622"), Decimal("0.115764"), Decimal("0.288960"), Decimal("0.316231")),
    ("0.999",     "$0.999$",      Decimal("0.999"), Decimal("0.003395"), Decimal("0.011945"), Decimal("0.013715"), "5.865474408593738", Decimal("0.014843"), Decimal("0.014844"), Decimal("0.062255"), Decimal("0.259993")),
]


def _certify_global_inf_L_ge(delta_iv, target_lb):
    """Rigorous 55-digit directed-rounding branch-and-bound proof that
    2 * inf_{B > 0} [B * delta + L(B)] >= target_lb."""
    delta_lo = delta_iv[0]
    require(delta_lo > _D0, "delta_lo must be positive")
    pi_iv = (_PI_LO, _PI_HI)
    pi_over_4 = _iv_div_pos(pi_iv, (_D4, _D4))

    def _two_z_tanh_iv(b_val):
        z_iv = _iv_add(_iv_mul(pi_over_4, (b_val, b_val)), (_DHALF, _DHALF))
        sh_iv = _dec_sinh_iv(z_iv)
        ch_iv = _dec_cosh_iv(z_iv)
        return _iv_mul((_D2, _D2), _iv_mul(z_iv, _iv_div_pos(sh_iv, ch_iv)))

    b_inc = Decimal("0.34")
    b_dec = Decimal("0.35")
    require(_two_z_tanh_iv(b_inc)[1] < _D1, "Unimodality left check failed at B=0.34")
    require(_two_z_tanh_iv(b_dec)[0] > _D1, "Unimodality right check failed at B=0.35")

    # 1. [0, 0.34]: L strictly increasing, so inf attained at B = 0
    two_L0_dn = _CTX_DN.multiply(_D2, L_of_B_iv((_D0, _D0))[0])
    require(two_L0_dn >= target_lb,
            f"Global inf_L < target_lb={target_lb} at B=0: 2*L(0)={two_L0_dn}")

    # 2. [0.34, 0.35]: one-step monotonic numerator/denominator lower bound
    two_over_pi_dn = _CTX_DN.divide(_D2, _PI_HI)
    num_bridge = _CTX_DN.multiply(_CTX_DN.add(b_inc, two_over_pi_dn), two_over_pi_dn)
    arg_bridge = _CTX_UP.add(_CTX_UP.multiply(pi_over_4[1], b_dec), _DHALF)
    ch_bridge = _dec_cosh_iv((arg_bridge, arg_bridge))[1]
    L_bridge_dn = _CTX_DN.divide(num_bridge, _CTX_UP.multiply(_D2, _CTX_UP.multiply(ch_bridge, ch_bridge)))
    bridge_lb = _CTX_DN.multiply(_D2, _CTX_DN.add(_CTX_DN.multiply(b_inc, delta_lo), L_bridge_dn))
    require(bridge_lb >= target_lb,
            f"Global inf_L < target_lb={target_lb} on bridge [0.34, 0.35]: lb={bridge_lb}")

    # 3. [0.35, B_max]: L strictly decreasing; for B >= B_max = target_lb/(2*delta_lo), 2*B*delta >= target_lb
    B_max = _CTX_UP.divide(target_lb, _CTX_DN.multiply(_D2, delta_lo))
    if B_max <= b_dec:
        return 2

    def _dec_iv_lb(b_l, b_r):
        lin = _CTX_DN.multiply(b_l, delta_lo)
        L_r_dn = L_of_B_iv((b_r, b_r))[0]
        return _CTX_DN.multiply(_D2, _CTX_DN.add(lin, L_r_dn))

    n0 = 64
    span = _CTX_UP.subtract(B_max, b_dec)
    step = _CTX_UP.divide(span, Decimal(n0))
    stack = []
    for i in range(n0):
        bl = _CTX_DN.add(b_dec, _CTX_DN.multiply(Decimal(i), step))
        br = _CTX_UP.add(b_dec, _CTX_UP.multiply(Decimal(i + 1), step))
        if br > B_max:
            br = B_max
        stack.append((bl, br))
    visited = 2
    while stack:
        bl, br = stack.pop()
        visited += 1
        require(visited <= 12000, f"Global inf_L certification exceeded budget at target_lb={target_lb}")
        lb_val = _dec_iv_lb(bl, br)
        if lb_val >= target_lb:
            continue
        width = _CTX_UP.subtract(br, bl)
        require(width > Decimal("1e-9"),
                f"Global inf_L < target_lb={target_lb} near B in [{bl}, {br}]: lb={lb_val}")
        mid = _CTX_DN.multiply(_CTX_DN.add(bl, br), _DHALF)
        stack.append((mid, br))
        stack.append((bl, mid))
    return visited


def _certify_global_inf_U_ge(cs_iv, delta_iv, target_lb):
    """Rigorous 55-digit directed-rounding global branch-and-bound proof that
    2 * inf_{B > 0} [B * delta + U(B)] >= target_lb.

    Uses:
      - On (0, B_min]: by Theorem 4.1 and delta_0 in A, U(B) >= Delta_primal(B) >= 16/(3*pi) - B,
        so 2*(B*delta + U(B)) >= 32/(3*pi) - 2*c_s*B >= 32/(3*pi) - 2*cs_hi*B_min >= target_lb.
      - On [B_max, infty) with B_max = target_lb / (2 * delta_lo): 2*B*delta >= target_lb since U > 0.
      - On [B_min, B_max]: recursive bisection using certified derivative U_deriv_iv for
        monotonicity / Mean-Value Form centered lower bounds (falling back to plain U_of_B_iv[0]
        if a wide subinterval needs refinement).
    """
    delta_lo = delta_iv[0]
    require(delta_lo > _D0, "delta_lo must be positive")
    pi_iv = (_PI_LO, _PI_HI)
    c32_3pi_dn = _iv_div_pos((_D32, _D32), _iv_mul((_D3, _D3), pi_iv))[0]
    gap = _CTX_DN.subtract(c32_3pi_dn, target_lb)
    require(gap > _D0, f"Global inf_U target_lb={target_lb} >= 32/(3*pi)={c32_3pi_dn}")
    B_min = _CTX_DN.divide(gap, _CTX_UP.multiply(_D2, cs_iv[1]))
    if B_min > _D1:
        B_min = _D1
    lb_small = _CTX_DN.subtract(c32_3pi_dn, _CTX_UP.multiply(_D2, _CTX_UP.multiply(cs_iv[1], B_min)))
    require(lb_small >= target_lb, f"Small-B floor check failed for inf_U: {lb_small} < {target_lb}")

    B_max = _CTX_UP.divide(target_lb, _CTX_DN.multiply(_D2, delta_lo))
    if B_max <= B_min:
        return 1

    n0 = 16
    span = _CTX_UP.subtract(B_max, B_min)
    step = _CTX_UP.divide(span, Decimal(n0))
    stack = []
    for i in range(n0):
        bl = _CTX_DN.add(B_min, _CTX_DN.multiply(Decimal(i), step))
        br = _CTX_UP.add(B_min, _CTX_UP.multiply(Decimal(i + 1), step))
        if br > B_max:
            br = B_max
        stack.append((bl, br))

    visited = 1
    while stack:
        bl, br = stack.pop()
        visited += 1
        require(visited <= 4000, f"Global inf_U certification exceeded budget at target_lb={target_lb}")
        fp_iv = _iv_mul((_D2, _D2), _iv_add(delta_iv, U_deriv_iv((bl, br))))
        if fp_iv[0] >= _D0:
            val_lo = _CTX_DN.multiply(_D2, _CTX_DN.add(_CTX_DN.multiply(bl, delta_lo), U_of_B_iv((bl, bl))[0]))
        elif fp_iv[1] <= _D0:
            val_lo = _CTX_DN.multiply(_D2, _CTX_DN.add(_CTX_DN.multiply(br, delta_lo), U_of_B_iv((br, br))[0]))
        else:
            m = _CTX_DN.multiply(_CTX_DN.add(bl, br), _DHALF)
            h_up = max(_CTX_UP.subtract(m, bl), _CTX_UP.subtract(br, m))
            fm_lo = _CTX_DN.multiply(_D2, _CTX_DN.add(_CTX_DN.multiply(m, delta_lo), U_of_B_iv((m, m))[0]))
            slope_up = max(fp_iv[0].copy_negate(), fp_iv[1])
            val_lo = _CTX_DN.subtract(fm_lo, _CTX_UP.multiply(h_up, slope_up))
        if val_lo >= target_lb:
            continue
        width = _CTX_UP.subtract(br, bl)
        require(width > Decimal("1e-9"),
                f"Global inf_U < target_lb={target_lb} near B in [{bl}, {br}]: lb={val_lo}")
        mid = _CTX_DN.multiply(_CTX_DN.add(bl, br), _DHALF)
        stack.append((mid, br))
        stack.append((bl, mid))
    return visited


def _certify_global_inf_U_pure_ge(cs_iv, delta_iv, target_lb):
    """Rigorous 55-digit directed-rounding global branch-and-bound proof that
    2 * inf_{b > 0} [b * theta_4(e^(-pi*b/2))^2 * delta + U(b)] >= target_lb.

    Uses:
      - On (0, b_min]: U(b) is a valid dual cost at multiplier B = b*theta_4(q)^2, so testing
        delta_0 in A gives U(b) >= Delta_primal(B) >= 16/(3*pi) - B, whence
        2*(B*delta + U(b)) >= 32/(3*pi) - 2*c_s*B >= 32/(3*pi) - 2*cs_hi*b_min >= target_lb.
      - On [b_max, infty): since b -> b*theta_4(e^(-pi*b/2))^2 is strictly increasing on (0, infty)
        and U(b) > 0, choosing b_max with 2*b_max*theta_4(e^(-pi*b_max/2))^2*delta_lo >= target_lb
        certifies the entire right tail.
      - On [b_min, b_max]: recursive bisection with Mean-Value Form derivative pruning using
        U_pure_deriv_iv.
    """
    delta_lo = delta_iv[0]
    require(delta_lo > _D0, "delta_lo must be positive")
    pi_iv = (_PI_LO, _PI_HI)
    pi_half = _iv_div_pos(pi_iv, (_D2, _D2))
    c32_3pi_dn = _iv_div_pos((_D32, _D32), _iv_mul((_D3, _D3), pi_iv))[0]
    gap = _CTX_DN.subtract(c32_3pi_dn, target_lb)
    require(gap > _D0, f"Global inf_U_pure target_lb={target_lb} >= 32/(3*pi)={c32_3pi_dn}")
    b_min = _CTX_DN.divide(gap, _CTX_UP.multiply(_D2, cs_iv[1]))
    if b_min > _D1:
        b_min = _D1
    lb_small = _CTX_DN.subtract(c32_3pi_dn, _CTX_UP.multiply(_D2, _CTX_UP.multiply(cs_iv[1], b_min)))
    require(lb_small >= target_lb, f"Small-b floor check failed for inf_U_pure: {lb_small} < {target_lb}")

    # Certify right tail b_max where 2 * b_max * theta_4(e^(-pi*b_max/2))^2 * delta_lo >= target_lb
    b_max = _CTX_UP.divide(target_lb, _CTX_DN.multiply(_D2, delta_lo))
    if b_max < Decimal("1.5"):
        b_max = Decimal("1.5")
    for _ in range(30):
        q_max = _dec_exp_iv(_iv_neg(_iv_mul(pi_half, (b_max, b_max))))
        th4_max = theta4_iv(q_max)
        th4_sq_lo = _CTX_DN.multiply(th4_max[0], th4_max[0])
        tail_lb = _CTX_DN.multiply(_D2, _CTX_DN.multiply(_CTX_DN.multiply(b_max, th4_sq_lo), delta_lo))
        if tail_lb >= target_lb:
            break
        b_max = _CTX_UP.add(b_max, _D1)
    else:
        require(False, f"Failed to find right tail b_max for inf_U_pure at target_lb={target_lb}")

    if b_max <= b_min:
        return 1

    n0 = 16
    span = _CTX_UP.subtract(b_max, b_min)
    step = _CTX_UP.divide(span, Decimal(n0))
    stack = []
    for i in range(n0):
        bl = _CTX_DN.add(b_min, _CTX_DN.multiply(Decimal(i), step))
        br = _CTX_UP.add(b_min, _CTX_UP.multiply(Decimal(i + 1), step))
        if br > b_max:
            br = b_max
        stack.append((bl, br))

    visited = 1
    while stack:
        bl, br = stack.pop()
        visited += 1
        require(visited <= 4000, f"Global inf_U_pure certification exceeded budget at target_lb={target_lb}")
        fp_iv = U_pure_deriv_iv((bl, br), cs_iv, delta_iv)
        if fp_iv[0] >= _D0:
            val_lo = U_pure_val_iv((bl, bl), cs_iv, delta_iv)[0]
        elif fp_iv[1] <= _D0:
            val_lo = U_pure_val_iv((br, br), cs_iv, delta_iv)[0]
        else:
            m = _CTX_DN.multiply(_CTX_DN.add(bl, br), _DHALF)
            h_up = max(_CTX_UP.subtract(m, bl), _CTX_UP.subtract(br, m))
            fm_lo = U_pure_val_iv((m, m), cs_iv, delta_iv)[0]
            slope_up = max(fp_iv[0].copy_negate(), fp_iv[1])
            val_lo = _CTX_DN.subtract(fm_lo, _CTX_UP.multiply(h_up, slope_up))
        if val_lo >= target_lb:
            continue
        width = _CTX_UP.subtract(br, bl)
        require(width > Decimal("1e-9"),
                f"Global inf_U_pure < target_lb={target_lb} near b in [{bl}, {br}]: lb={val_lo}")
        mid = _CTX_DN.multiply(_CTX_DN.add(bl, br), _DHALF)
        stack.append((mid, br))
        stack.append((bl, mid))
    return visited


def _minimize_legendre_float(delta_f, fn_float, b_lo=0.05, b_hi=25.0):
    """Heuristic float search for an approximate minimizer B*; certification happens strictly in 55-digit intervals."""
    best_b = b_lo
    best_v = 1e300
    n_grid = 2500
    for i in range(n_grid + 1):
        b = b_lo + (b_hi - b_lo) * i / n_grid
        v = 2.0 * (b * delta_f + fn_float(b))
        if v < best_v:
            best_v = v
            best_b = b
    lo = max(b_lo, best_b - (b_hi - b_lo) / n_grid)
    hi = best_b + (b_hi - b_lo) / n_grid
    phi = (math.sqrt(5.0) - 1.0) / 2.0
    for _ in range(60):
        x1 = hi - phi * (hi - lo)
        x2 = lo + phi * (hi - lo)
        if 2.0 * (x1 * delta_f + fn_float(x1)) < 2.0 * (x2 * delta_f + fn_float(x2)):
            hi = x2
        else:
            lo = x1
    return 0.5 * (lo + hi)


def suite_5_table1_global_certification(override_table=None):
    pi_iv = (_PI_LO, _PI_HI)
    c32_3pi = _iv_div_pos((_D32, _D32), _iv_mul((_D3, _D3), pi_iv))
    g23_base = _iv_div_pos(_iv_mul((_D384, _D384), pi_iv), (_D5, _D5))
    rows = override_table if override_table is not None else TABLE1_SELF_CERTIFIED_BOUNDS

    def L_f(b):
        return (b + 2.0 / math.pi) * (2.0 / math.pi) / (2.0 * math.cosh(math.pi * b / 4.0 + 0.5) ** 2)

    def th4_f(b):
        q = math.exp(-math.pi * b / 2.0)
        return 1.0 + 2.0 * sum(((-1) ** k) * (q ** (k * k)) for k in range(1, 20) if k * k * math.pi * b / 2.0 < 700.0)

    def U_f(b):
        th4 = th4_f(b)
        s = sum(
            (1.0 + n * n * b * b) / (math.cosh(math.pi * n * b / 2.0) ** 2)
            for n in range(1, 30)
            if math.pi * n * b / 2.0 < 350.0
        )
        return b * (1.0 - th4 * th4) + 2.0 * b * s

    summary = {}
    total_L_iv = 0
    total_U_iv = 0
    total_U_pure_iv = 0
    for (
        label, _tex_cs, cs_dec, disp_chord_lb, disp_thm_lb,
        disp_wit_lb, wit_omega_str, disp_pure_ub, disp_thm_ub, disp_g23_ub, disp_hssw_ub,
    ) in rows:
        if cs_dec is None:
            s3_dn = _dec_sqrt_dn(_D3)
            s3_up = _dec_sqrt_up(_D3)
            cs_iv = (_CTX_DN.divide(_D1, s3_up), _CTX_UP.divide(_D1, s3_dn))
        else:
            cs_iv = (cs_dec, cs_dec)
        delta_iv = _iv_sub((_D1, _D1), cs_iv)
        delta_f = float(delta_iv[0])
        cs_f = float(cs_iv[0])

        # 1. Exact 6-decimal floor certification of Chord LB = (32/(3*pi))*(1 - c_s)
        chord_iv = _iv_mul(c32_3pi, delta_iv)
        require(chord_iv[0] >= disp_chord_lb and chord_iv[1] < _CTX_UP.add(disp_chord_lb, _D1E_6),
                f"Displayed Chord LB mismatch at cs={label}: iv={chord_iv}, disp={disp_chord_lb}")

        # 2. Global 6-decimal floor certification of Thm. LB = 2*inf_{B>0}[B*delta + L(B)]
        n_L = _certify_global_inf_L_ge(delta_iv, disp_thm_lb)
        total_L_iv += n_L
        b_lb = Decimal(f"{_minimize_legendre_float(delta_f, L_f, b_lo=0.0):.8f}")
        thm_lb_wit = _iv_mul((_D2, _D2), _iv_add(_iv_mul((b_lb, b_lb), delta_iv), L_of_B_iv((b_lb, b_lb))))
        require(thm_lb_wit[1] < _CTX_UP.add(disp_thm_lb, _D1E_6),
                f"Displayed Thm LB not tight to 1e-6 at cs={label}: wit_hi={thm_lb_wit[1]}, disp={disp_thm_lb}")

        # 3. Exact 55-digit directed-rounding certification of Proposition 4.2 parametric Witness LB:
        #    sigma_Omega in A obeys c_s(sigma_Omega) >= c_s (certified by wit_cs_iv[0] >= cs_iv[1]),
        #    so by Proposition 2.1(2) R*Gamma_s^max(c_s) >= R*Gamma_s(sigma_Omega) >= disp_wit_lb (zero quadrature).
        om_cert = Decimal(wit_omega_str)
        wit_cs_iv, wit_rg_iv = witness_cs_RG_iv((om_cert, om_cert))
        require(wit_cs_iv[0] >= cs_iv[1],
                f"Witness Omega={wit_omega_str} violates c_s(sigma_Omega) >= {label}: cs_lo={wit_cs_iv[0]} < {cs_iv[1]}")
        require(wit_rg_iv[0] >= disp_wit_lb,
                f"Displayed Witness LB violated at cs={label}: rg_lo={wit_rg_iv[0]} < {disp_wit_lb}")
        require(wit_rg_iv[1] < _CTX_UP.add(disp_wit_lb, _D1E_6),
                f"Displayed Witness LB not tight to 1e-6 at cs={label}: rg_hi={wit_rg_iv[1]}, disp={disp_wit_lb}")

        # 4a. Global 6-decimal ceiling certification of Pure-comb UB = 2*inf_{b>0}[b*theta_4(e^(-pi*b/2))^2*delta + U(b)]:
        #     BOTH upper witness (<= disp_pure_ub) AND strict global branch-and-bound floor (> disp_pure_ub - 1e-6)!
        def U_pure_residual_f(b, _cs=cs_f):
            th4 = th4_f(b)
            s = sum(
                (1.0 + n * n * b * b) / (math.cosh(math.pi * n * b / 2.0) ** 2)
                for n in range(1, 30)
                if math.pi * n * b / 2.0 < 350.0
            )
            return _cs * b * (1.0 - th4 * th4) + 2.0 * b * s

        b_pure = Decimal(f"{_minimize_legendre_float(delta_f, U_pure_residual_f):.8f}")
        pure_ub_wit = U_pure_val_iv((b_pure, b_pure), cs_iv, delta_iv)
        require(pure_ub_wit[1] <= disp_pure_ub,
                f"Displayed Pure-comb UB violated at cs={label}: pure_hi={pure_ub_wit[1]} > {disp_pure_ub}")
        pure_floor_target = _CTX_UP.add(_CTX_DN.subtract(disp_pure_ub, _D1E_6), _D1E_12)
        n_U_pure = _certify_global_inf_U_pure_ge(cs_iv, delta_iv, pure_floor_target)
        total_U_pure_iv += n_U_pure

        # 4b. Global 6-decimal ceiling certification of padded Thm. UB = 2*inf_{B>0}[B*delta + U(B)]:
        #     BOTH upper witness (<= disp_thm_ub) AND strict global branch-and-bound floor (> disp_thm_ub - 1e-6)!
        b_ub = Decimal(f"{_minimize_legendre_float(delta_f, U_f):.8f}")
        thm_ub_wit = _iv_mul((_D2, _D2), _iv_add(_iv_mul((b_ub, b_ub), delta_iv), U_of_B_iv((b_ub, b_ub))))
        require(thm_ub_wit[1] <= disp_thm_ub,
                f"Displayed Thm UB violated at cs={label}: ub_hi={thm_ub_wit[1]} > {disp_thm_ub}")
        ub_floor_target = _CTX_UP.add(_CTX_DN.subtract(disp_thm_ub, _D1E_6), _D1E_12)
        n_U = _certify_global_inf_U_ge(cs_iv, delta_iv, ub_floor_target)
        total_U_iv += n_U

        # 5. Exact 6-decimal ceiling certification of Global 2*(48*pi/5)^(1/3)*(1-c_s)^(2/3) UB
        g23_iv = _dec_cbrt_iv(_iv_mul(g23_base, _iv_mul(delta_iv, delta_iv)))
        require(g23_iv[1] <= disp_g23_ub and g23_iv[0] > _CTX_DN.subtract(disp_g23_ub, _D1E_6),
                f"Displayed Global (1-c_s)^(2/3) UB mismatch at cs={label}: iv={g23_iv}, disp={disp_g23_ub}")

        # 6. Exact 6-decimal ceiling certification of HSSW UB = 32/(3*pi) - pi*c_s^2
        hssw_iv = _iv_sub(c32_3pi, _iv_mul(pi_iv, _iv_mul(cs_iv, cs_iv)))
        require(hssw_iv[1] <= disp_hssw_ub and hssw_iv[0] > _CTX_DN.subtract(disp_hssw_ub, _D1E_6),
                f"Displayed HSSW UB mismatch at cs={label}: iv={hssw_iv}, disp={disp_hssw_ub}")

        # 7. Cross-bound ordering invariants
        require(disp_wit_lb > disp_thm_lb, f"Witness LB should strictly exceed L-env LB at cs={label}")
        require(disp_pure_ub < disp_thm_ub, f"Pure-comb UB should strictly beat padded U-env UB at cs={label}")
        require(max(disp_chord_lb, disp_wit_lb) < disp_pure_ub,
                f"Inverted Table 1 bracket at cs={label}")
        if cs_iv[0] >= Decimal("0.80"):
            require(disp_wit_lb > disp_chord_lb, f"Witness LB should beat Chord LB at cs={label}")
        if cs_iv[0] >= Decimal("0.90"):
            require(disp_pure_ub < disp_thm_ub and disp_thm_ub < disp_hssw_ub,
                    f"Comb UBs should beat HSSW at cs={label}")
        if cs_iv[0] >= Decimal("0.95"):
            require(disp_thm_lb > disp_chord_lb, f"Thm LB should beat Chord LB at cs={label}")

        summary[label] = {
            "chord_lb": str(disp_chord_lb),
            "thm_lb": str(disp_thm_lb),
            "witness_lb": str(disp_wit_lb),
            "pure_comb_ub": str(disp_pure_ub),
            "thm_ub": str(disp_thm_ub),
            "global23_ub": str(disp_g23_ub),
            "hssw_ub": str(disp_hssw_ub),
            "inf_L_intervals": n_L,
            "inf_U_pure_intervals": n_U_pure,
            "inf_U_intervals": n_U,
        }

    # Verify reported c_s = 0.999 comparison ratios (using Pure-comb UB and padded U-env UB)
    chord_999 = Decimal(summary["0.999"]["chord_lb"])
    lb_999 = Decimal(summary["0.999"]["thm_lb"])
    wit_999 = Decimal(summary["0.999"]["witness_lb"])
    pure_999 = Decimal(summary["0.999"]["pure_comb_ub"])
    ub_999 = Decimal(summary["0.999"]["thm_ub"])
    g23_999 = Decimal(summary["0.999"]["global23_ub"])
    hssw_999 = Decimal(summary["0.999"]["hssw_ub"])
    hssw_impr_iv = _iv_mul(
        (Decimal(100), Decimal(100)),
        _iv_sub((_D1, _D1), _iv_div_pos((pure_999, pure_999), (hssw_999, hssw_999))),
    )
    g23_factor_iv = _iv_div_pos((g23_999, g23_999), (pure_999, pure_999))
    wit_over_chord_iv = _iv_div_pos((wit_999, wit_999), (chord_999, chord_999))
    self_ratio_L_iv = _iv_div_pos((ub_999, ub_999), (lb_999, lb_999))
    self_ratio_wit_iv = _iv_div_pos((pure_999, pure_999), (wit_999, wit_999))
    require(hssw_impr_iv[0] > Decimal("94.285") and hssw_impr_iv[1] < Decimal("94.295"),
            f"cs=0.999 HSSW reduction 94.29% bracket failed: {hssw_impr_iv}")
    require(g23_factor_iv[0] > Decimal("4.185") and g23_factor_iv[1] < Decimal("4.195"),
            f"cs=0.999 Global23/PureCombUB 4.19x bracket failed: {g23_factor_iv}")
    require(wit_over_chord_iv[0] > Decimal("4.035") and wit_over_chord_iv[1] < Decimal("4.045"),
            f"cs=0.999 WitnessLB/ChordLB 4.04x bracket failed: {wit_over_chord_iv}")
    require(self_ratio_L_iv[0] > Decimal("1.2425") and self_ratio_L_iv[1] < Decimal("1.2435"),
            f"cs=0.999 ThmUB/ThmLB 1.243 bracket failed: {self_ratio_L_iv}")
    require(self_ratio_wit_iv[0] > Decimal("1.0815") and self_ratio_wit_iv[1] < Decimal("1.0825"),
            f"cs=0.999 PureCombUB/WitnessLB 1.082 bracket failed: {self_ratio_wit_iv}")
    return {
        "checked_speeds": len(rows),
        "certified_table_entries": 7 * len(rows),
        "global_inf_L_intervals": total_L_iv,
        "global_inf_U_pure_intervals": total_U_pure_iv,
        "global_inf_U_intervals": total_U_iv,
        "cs_0999_hssw_reduction_pct_dn": f"{_fmt_dn(hssw_impr_iv[0], _D1E_2)}%",
        "cs_0999_vs_global23_factor_dn": f"{_fmt_dn(g23_factor_iv[0], _D1E_2)}x",
        "cs_0999_witness_vs_chord_factor_dn": f"{_fmt_dn(wit_over_chord_iv[0], _D1E_2)}x",
        "cs_0999_ub_over_L_lb_up": _fmt_up(self_ratio_L_iv[1], _D1E_3),
        "cs_0999_pure_ub_over_witness_lb_up": _fmt_up(self_ratio_wit_iv[1], _D1E_3),
    }


# ==============================================================================
# SUITE 6: STATIC LEAN, THEOREM_MAP.json, TABLE 1 SYNC, AND BUNDLE HYGIENE
# ==============================================================================
EXPECTED_LEAN_HELPER_DECLS = frozenset({
    "sq_nonneg",
    "sq_pos",
    "inv_pos_of_pos",
    "div_pos_of_pos",
    "div_le_div_of_pos",
    "div_lt_div_of_pos",
})

EXPECTED_THEOREM_MAP_DECLS = frozenset({
    "poisson_to_stieltjes_denom",
    "stieltjes_complement_identity",
    "sound_attenuation_affine_rewrite",
    "strict_monotonicity_from_jensen",
    "cert_hssw_stiff_gap_bracket",
    "cert_global_23_constant_bracket",
    "fenchel_supergradient_strict_pos",
    "hyperbolic_kernel_identity",
    "boundary_atom_factor_four_over_pi",
    "weak_duality_algebraic_rearrangement",
    "primal_witness_envelope_algebra",
    "primal_excess_lower_algebra",
    "global_minorant_factor_algebra",
    "cert_four_over_pi_e_bracket",
    "cert_minorant_and_threshold_brackets",
    "cert_sharpened_prefactor_bracket",
    "legendre_convexity_second_deriv_pos",
    "legendre_optimal_value_rewrite",
    "legendre_small_B_floor_gap",
    "cert_cosh_3_2_gap_rational",
})

EXPECTED_LEAN_ALL_DECLS = EXPECTED_LEAN_HELPER_DECLS | EXPECTED_THEOREM_MAP_DECLS


def suite_6_lean_and_bundle_hygiene(root_dir=None, lean_text_override=None, theorem_map_override=None):
    """Static source and receipt hygiene smoke check (does NOT run Lean; reproduce `lake build` separately)."""
    root = Path(root_dir) if root_dir is not None else Path(__file__).resolve().parent
    lean_path = root / "lean" / "StiffSoundHydrohedron.lean"
    audit_path = root / "lean" / "StiffSoundHydrohedron" / "AxiomAudit.lean"
    receipt_path = root / "BUILD_RECEIPT.log"
    tmap_path = root / "THEOREM_MAP.json"
    tex_path = root / "paper" / "main.tex"

    lean_text = lean_text_override if lean_text_override is not None else lean_path.read_text(encoding="utf-8")
    audit_text = audit_path.read_text(encoding="utf-8")

    def _strip_lean_comments(src, strip_strings=False):
        src = re.sub(r"/-.*?-/", "", src, flags=re.S)
        src = re.sub(r"--[^\n]*", "", src)
        if strip_strings:
            src = re.sub(r's?"(?:\\.|[^"\\])*"', '""', src)
        return src

    code_only = _strip_lean_comments(lean_text, strip_strings=False)
    audit_code = _strip_lean_comments(audit_text, strip_strings=True)
    for bad in (r"\bsorry\b", r"\bnative_decide\b", r"^\s*axiom\b"):
        require(re.search(bad, code_only, flags=re.M) is None,
                f"Forbidden Lean token `{bad}` found in StiffSoundHydrohedron.lean")
        require(re.search(bad, audit_code, flags=re.M) is None,
                f"Forbidden Lean token `{bad}` found in AxiomAudit.lean")

    receipt = receipt_path.read_text(encoding="utf-8")
    require("[AXIOM GATE PASSED]" in receipt, "BUILD_RECEIPT.log missing [AXIOM GATE PASSED]")

    if theorem_map_override is not None:
        tmap = theorem_map_override
    else:
        require(tmap_path.exists(), f"Missing required THEOREM_MAP.json at {tmap_path}")
        tmap = json.loads(tmap_path.read_text(encoding="utf-8"))

    decl_names = set(re.findall(r"^\s*(?:theorem|def|lemma)\s+([A-Za-z0-9_']+)", code_only, flags=re.M))
    mapped_decls = set()
    checked_decls = 0
    for res in tmap.get("results", []):
        for full_name in res.get("lean_declarations", []):
            short = full_name.split(".")[-1]
            require(short in decl_names,
                    f"THEOREM_MAP.json references missing Lean declaration: {full_name}")
            mapped_decls.add(short)
            checked_decls += 1
    if lean_text_override is None and theorem_map_override is None:
        require(decl_names == EXPECTED_LEAN_ALL_DECLS,
                f"Lean declaration set mismatch: extra={sorted(decl_names - EXPECTED_LEAN_ALL_DECLS)}, "
                f"missing={sorted(EXPECTED_LEAN_ALL_DECLS - decl_names)}")
        require(mapped_decls == EXPECTED_THEOREM_MAP_DECLS,
                f"THEOREM_MAP.json declaration set mismatch: extra={sorted(mapped_decls - EXPECTED_THEOREM_MAP_DECLS)}, "
                f"missing={sorted(EXPECTED_THEOREM_MAP_DECLS - mapped_decls)}")
        require(checked_decls == len(EXPECTED_THEOREM_MAP_DECLS),
                f"THEOREM_MAP.json contains duplicate Lean declaration entries: {checked_decls} != {len(EXPECTED_THEOREM_MAP_DECLS)}")

    # Verify Table 1 numeric rows (INCLUDING the c_s speed column and all 7 bound columns) in paper/main.tex
    # match TABLE1_SELF_CERTIFIED_BOUNDS verbatim; require tex_path.exists() in non-override mode.
    tex_synced_rows = 0
    if lean_text_override is None and theorem_map_override is None:
        require(tex_path.exists(), f"Missing required paper/main.tex at {tex_path}")
        tex_text = tex_path.read_text(encoding="utf-8")
        m_tab = re.search(r"\\begin\{tabular\}.*?\\end\{tabular\}", tex_text, flags=re.S)
        require(m_tab is not None, "Could not locate Table 1 tabular block in paper/main.tex")
        tab_block = m_tab.group(0)
        for label, tex_cs, _, ch_lb, thm_lb, wit_lb, _, pure_ub, thm_ub, g23_ub, hssw_ub in TABLE1_SELF_CERTIFIED_BOUNDS:
            row_pat = (
                rf"{re.escape(tex_cs)}\s*&\s*"
                rf"\${re.escape(str(ch_lb))}\$\s*&\s*"
                rf"\${re.escape(str(thm_lb))}\$\s*&\s*"
                rf"\${re.escape(str(wit_lb))}\$\s*&\s*"
                rf"\${re.escape(str(pure_ub))}\$\s*&\s*"
                rf"\${re.escape(str(thm_ub))}\$\s*&\s*"
                rf"\${re.escape(str(g23_ub))}\$\s*&\s*"
                rf"\${re.escape(str(hssw_ub))}\$"
            )
            require(re.search(row_pat, tab_block) is not None,
                    f"paper/main.tex Table 1 row for cs={label} does not match verify.py")
            tex_synced_rows += 1

    return {
        "lean_decls_found": len(decl_names),
        "theorem_map_decls_checked": checked_decls,
        "table1_tex_rows_synced": tex_synced_rows,
        "receipt_axiom_gate": "PASSED",
    }


def run_all():
    results = {}
    results["suite_1_constants_and_c_eta"] = suite_1_constants_and_c_eta()
    results["suite_2_partA_jacobi_comb"] = suite_2_partA_jacobi_comb()
    results["suite_3_partB_primal_witness"] = suite_3_partB_primal_witness()
    results["suite_4_two_term_asymptotics"] = suite_4_two_term_asymptotics()
    results["suite_5_table1_global_certification"] = suite_5_table1_global_certification()
    results["suite_6_lean_and_bundle_hygiene"] = suite_6_lean_and_bundle_hygiene()
    return results


if __name__ == "__main__":
    out = run_all()
    print(json.dumps({"status": "ALL_SUITES_PASSED", "results": out}, indent=2))
