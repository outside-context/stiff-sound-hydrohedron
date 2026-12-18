"""Generate publication-grade vector PDF figures for
'Two-Term Logarithmic Asymptotics of the Stiff-Fluid Sound Hydrohedron'.

Run with:
  python3 -B -O paper/generate_figs.py
"""

import math
from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


OUT_DIR = Path(__file__).resolve().parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

PI = math.pi
E = math.e


def L_of_B(B):
    return (B + 2.0 / PI) * (2.0 / PI) / (2.0 * math.cosh(PI * B / 4.0 + 0.5) ** 2)


def theta4_of_b(b):
    s_q = 0.0
    for k in range(1, 30):
        arg = k * k * PI * b / 2.0
        if arg > 700.0:
            break
        term = 2.0 * math.exp(-arg)
        s_q += term if (k % 2 == 1) else -term
    return 1.0 - s_q


def U_of_B(B):
    # Cancellation-free 1 - theta_4(q)^2 = s(q)*(2 - s(q))
    s_q = 0.0
    for k in range(1, 30):
        arg = k * k * PI * B / 2.0
        if arg > 700.0:
            break
        term = 2.0 * math.exp(-arg)
        s_q += term if (k % 2 == 1) else -term
    t1 = B * s_q * (2.0 - s_q)
    t2 = 0.0
    for n in range(1, 60):
        arg = PI * n * B / 2.0
        if arg > 350.0:
            break
        t2 += (1.0 + n * n * B * B) / (math.cosh(arg) ** 2)
    return t1 + 2.0 * B * t2


def pure_comb_obj(b, delta):
    th4 = theta4_of_b(b)
    return 2.0 * (b * (th4 * th4) * delta + U_of_B(b))


def min_pure_comb(delta, b_lo=0.05, b_hi=30.0):
    bs = np.linspace(b_lo, b_hi, 3000)
    vals = np.array([pure_comb_obj(float(b), delta) for b in bs])
    idx = int(np.argmin(vals))
    lo = float(bs[max(0, idx - 1)])
    hi = float(bs[min(len(bs) - 1, idx + 1)])
    phi = (math.sqrt(5.0) - 1.0) / 2.0
    for _ in range(60):
        x1 = hi - phi * (hi - lo)
        x2 = lo + phi * (hi - lo)
        if pure_comb_obj(x1, delta) < pure_comb_obj(x2, delta):
            hi = x2
        else:
            lo = x1
    b_star = 0.5 * (lo + hi)
    return pure_comb_obj(b_star, delta)


def I_of_Omega(Omega):
    """Exact closed-form Proposition 4.2 witness integral (zero numerical quadrature):
    I(Omega) = (pi*Omega/2)*coth(pi*Omega/2) - 4/3 + pi*Omega*(1 + Omega^2)/(3*sinh(pi*Omega))
             = pi*Omega/2 - 4/3 + R(Omega), with positive remainder R(Omega) = O(Omega^3 e^{-pi Omega})."""
    po = PI * Omega
    if po > 700.0:
        R_val = 0.0
    else:
        em = math.exp(-po)
        one_m_em = -math.expm1(-po)
        one_m_em2 = -math.expm1(-2.0 * po)
        R_val = po * em / one_m_em + 2.0 * po * (1.0 + Omega * Omega) * em / (3.0 * one_m_em2)
    return 0.5 * po - 4.0 / 3.0 + R_val


def witness_cs_RG(Omega):
    """Exact closed-form parametric primal witness curve (c_s(sigma_Omega), R*Gamma_s(sigma_Omega))."""
    ch2 = math.cosh(0.25 * PI * Omega) ** 2
    cs_val = 1.0 - I_of_Omega(Omega) / (PI * ch2)
    rg_val = (Omega * Omega) / ch2
    return cs_val, rg_val


def primal_witness_excess(B, shift):
    """Exact closed-form primal excess 2*pi*phi_Omega(0) - B * int_R phi_Omega(x) dx
    for Omega = B + shift (> 0), using Proposition 4.2's closed-form I(Omega) (zero quadrature)."""
    Omega = B + shift
    po = PI * Omega
    em = math.exp(-po) if po < 700.0 else 0.0
    R_val = (
        po * em / (1.0 - em) + 2.0 * po * (1.0 + Omega * Omega) * em / (3.0 * (1.0 - em * em))
        if po < 700.0
        else 0.0
    )
    eps = 1.0 / (PI * (math.cosh(0.25 * PI * Omega) ** 2))
    return eps * (0.5 * PI * Omega * shift + (4.0 / 3.0) * B - B * R_val)


def witness_envelope_at_cs(cs_target):
    """Numerically evaluated high-frequency witness branch R*Gamma_s(sigma_Omega)
    (evaluated at the unconstrained peak Omega_peak ~ 1.5275 for c_s <= c_s(sigma_{Omega_peak}),
    and by bisection on the high-frequency branch Omega > Omega_peak above that speed)."""
    om_peak = 1.527478285750256
    cs_peak, rg_peak = witness_cs_RG(om_peak)
    if cs_target <= cs_peak:
        return rg_peak
    lo, hi = om_peak, 14.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if witness_cs_RG(mid)[0] < cs_target:
            lo = mid
        else:
            hi = mid
    return witness_cs_RG(hi)[1]


def min_legendre(delta, fn, b_lo=0.05, b_hi=30.0):
    bs = np.linspace(b_lo, b_hi, 3000)
    vals = np.array([2.0 * (b * delta + fn(b)) for b in bs])
    idx = int(np.argmin(vals))
    lo = float(bs[max(0, idx - 1)])
    hi = float(bs[min(len(bs) - 1, idx + 1)])
    phi = (math.sqrt(5.0) - 1.0) / 2.0
    for _ in range(60):
        x1 = hi - phi * (hi - lo)
        x2 = lo + phi * (hi - lo)
        if 2.0 * (x1 * delta + fn(x1)) < 2.0 * (x2 * delta + fn(x2)):
            hi = x2
        else:
            lo = x1
    b_star = 0.5 * (lo + hi)
    return 2.0 * (b_star * delta + fn(b_star))


def configure_style():
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Computer Modern Roman"],
        "mathtext.fontset": "cm",
        "font.size": 9.5,
        "axes.labelsize": 10.0,
        "axes.titlesize": 10.2,
        "legend.fontsize": 7.6,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
        "axes.linewidth": 0.8,
        "lines.linewidth": 1.6,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9), dpi=300)
    fig.subplots_adjust(wspace=0.28, left=0.075, right=0.985, top=0.90, bottom=0.145)

    B_grid = np.linspace(0.6, 16.0, 320)
    scale = B_grid * np.exp(-0.5 * PI * B_grid)
    L_vals = np.array([L_of_B(b) for b in B_grid])
    U_vals = np.array([U_of_B(b) for b in B_grid])
    W_unshifted = np.array([primal_witness_excess(b, 2.0 / PI) for b in B_grid])
    W_shifted = np.array([primal_witness_excess(b, -2.0 / (3.0 * PI)) for b in B_grid])

    L_rescaled = L_vals / scale
    U_rescaled = U_vals / scale
    Wu_rescaled = W_unshifted / scale
    Ws_rescaled = W_shifted / scale

    c_asymp_lo = 4.0 / (PI * E)
    c_asymp_sharp = (4.0 / PI) * (E ** (1.0 / 3.0))
    c_asymp_hi = 4.0

    # Panel (a): Rescaled sandwich for Delta_primal(B) <= Delta_dual(B)
    ax1.fill_between(B_grid, L_rescaled, U_rescaled, color="#d6e6f4", alpha=0.65,
                     label=r"Global Theorem 4.1 band $[L(B),\, U(B)]$")
    ax1.plot(B_grid, U_rescaled, color="#1b4f72", lw=1.8,
             label=r"Dual Jacobi-$\mathrm{dn}$ comb $U(B)$")
    ax1.plot(B_grid, Ws_rescaled, color="#0e6251", lw=1.65, ls="-.",
             label=r"Shifted witness $\sigma_{\Omega_*}$ ($\Omega_*=B-\frac{2}{3\pi}$)")
    ax1.plot(B_grid, Wu_rescaled, color="#27ae60", lw=1.25, ls=":",
             label=r"Baseline witness $\sigma_\Omega$ ($\Omega=B+\frac{2}{\pi}$)")
    ax1.plot(B_grid, L_rescaled, color="#922b21", lw=1.75,
             label=r"Global analytic minorant $L(B)$")
    ax1.axhline(c_asymp_hi, color="#1b4f72", lw=0.85, ls="--", alpha=0.75)
    ax1.axhline(c_asymp_sharp, color="#0e6251", lw=0.85, ls="--", alpha=0.75)
    ax1.axhline(c_asymp_lo, color="#922b21", lw=0.85, ls="--", alpha=0.75)

    ax1.text(15.7, c_asymp_hi + 0.14, r"asymptote $4$", color="#1b4f72",
             fontsize=8.0, ha="right", va="bottom")
    ax1.text(15.7, c_asymp_sharp + 0.14, r"Prop. 4.2: $\frac{4}{\pi}e^{1/3}\approx 1.7769$",
             color="#0e6251", fontsize=8.0, ha="right", va="bottom")
    ax1.text(15.7, c_asymp_lo - 0.10, r"Thm. 4.1: $\frac{4}{\pi e}\approx 0.4684$",
             color="#922b21", fontsize=8.0, ha="right", va="top")

    ax1.set_xlim(0.6, 16.0)
    ax1.set_ylim(0.0, 7.2)
    ax1.set_xlabel(r"Legendre multiplier $B$")
    ax1.set_ylabel(r"Rescaled excess / $(B e^{-\frac{\pi}{2}B})$")
    ax1.set_title(r"(a) Rescaled prefactor sandwich")
    ax1.grid(True, alpha=0.25, lw=0.6)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.93, edgecolor="#cccccc")

    # Panel (b): Log-scale exponential decay over 9 decades
    B_log = np.linspace(1.0, 16.0, 250)
    L_log = np.array([L_of_B(b) for b in B_log])
    U_log = np.array([U_of_B(b) for b in B_log])
    Ws_log = np.array([primal_witness_excess(b, -2.0 / (3.0 * PI)) for b in B_log])

    ax2.fill_between(B_log, L_log, U_log, color="#d6e6f4", alpha=0.68)
    ax2.semilogy(B_log, U_log, color="#1b4f72", lw=1.8, label=r"$U(B) \sim 4 B e^{-\frac{\pi}{2}B}$")
    ax2.semilogy(B_log, Ws_log, color="#0e6251", lw=1.6, ls="-.",
                 label=r"$\sigma_{\Omega_*}$ excess $\sim \frac{4}{\pi}e^{1/3} B e^{-\frac{\pi}{2}B}$")
    ax2.semilogy(B_log, L_log, color="#922b21", lw=1.75,
                 label=r"$L(B) \sim \frac{4}{\pi e} B e^{-\frac{\pi}{2}B}$")

    ax2.annotate(
        r"asymptotic rate $-\frac{\pi}{2}$" + "\n(natural log)",
        xy=(10.5, 4.0 * 10.5 * math.exp(-0.5 * PI * 10.5)),
        xytext=(3.2, 1.5e-8),
        fontsize=8.2,
        color="#333333",
        arrowprops=dict(arrowstyle="->", color="#555555", lw=0.9),
    )

    ax2.set_xlim(1.0, 16.0)
    ax2.set_ylim(1e-11, 5.0)
    ax2.set_xlabel(r"Legendre multiplier $B$")
    ax2.set_ylabel(r"Legendre excess bounds (log scale)")
    ax2.set_title(r"(b) Exponential decay over $9$ decades")
    ax2.grid(True, which="major", alpha=0.28, lw=0.6)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.93, edgecolor="#cccccc")

    out_path = OUT_DIR / "fig1_excess_sandwich.pdf"
    fig.savefig(out_path, metadata={"CreationDate": None})
    plt.close(fig)
    print(f"Wrote {out_path}")


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.95), dpi=300)
    fig.subplots_adjust(wspace=0.27, left=0.075, right=0.985, top=0.90, bottom=0.145)

    # Panel (a): Numerical evaluation of analytically proved bounds on c_s in [0.5, 1.0]
    cs_grid = np.concatenate([np.linspace(0.5, 0.98, 140), np.linspace(0.98, 0.9998, 80)])
    hssw = 32.0 / (3.0 * PI) - PI * (cs_grid ** 2)
    chord_lb = (32.0 / (3.0 * PI)) * (1.0 - cs_grid)
    stiff_23 = 2.0 * ((48.0 * PI / 5.0) ** (1.0 / 3.0)) * ((1.0 - cs_grid) ** (2.0 / 3.0))
    pure_ub = np.array([min_pure_comb(1.0 - c, b_lo=0.05, b_hi=15.0) for c in cs_grid])
    thm_lb = np.array([min_legendre(1.0 - c, L_of_B, b_lo=0.0, b_hi=15.0) for c in cs_grid])
    wit_lb = np.array([witness_envelope_at_cs(c) for c in cs_grid])

    best_lb = np.maximum(chord_lb, wit_lb)
    best_ub = np.minimum(hssw, pure_ub)

    ax1.fill_between(cs_grid, best_lb, best_ub, color="#d6e6f4", alpha=0.72,
                     label=r"Proved band (8 Table 1 speeds)")
    ax1.plot(cs_grid, hssw, color="#7f8c8d", lw=1.55, ls="--",
             label=r"HSSW $\frac{32}{3\pi} - \pi c_s^2$")
    ax1.plot(cs_grid, np.minimum(stiff_23, 4.0), color="#d35400", lw=1.35, ls=":",
             label=r"Rem. 2.2: $2(\frac{48\pi}{5})^{1/3}\delta^{2/3}$")
    ax1.plot(cs_grid, pure_ub, color="#1b4f72", lw=1.8,
             label=r"Pure-comb UB $2\inf_b[b\vartheta_4^2\delta+U(b)]$")
    ax1.plot(cs_grid, wit_lb, color="#0e6251", lw=1.7,
             label=r"Prop. 4.2 Witness $R\Gamma_s(\sigma_\Omega)$")
    ax1.plot(cs_grid, thm_lb, color="#922b21", lw=1.3, ls="--", alpha=0.85,
             label=r"$L$-env. LB $2\inf_B[B\delta+L(B)]$")
    ax1.plot(cs_grid, chord_lb, color="#1e8449", lw=1.4, ls="-.",
             label=r"Chord LB $\frac{32}{3\pi}(1-c_s)$")

    ax1.annotate(
        r"HSSW gap $\approx 0.2537$",
        xy=(0.998, 32.0 / (3.0 * PI) - PI),
        xytext=(0.62, 0.08),
        fontsize=7.8,
        color="#444444",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#cccccc", alpha=0.92),
        arrowprops=dict(arrowstyle="->", color="#666666", lw=0.85, connectionstyle="arc3,rad=-0.10"),
    )

    ax1.set_xlim(0.50, 1.005)
    ax1.set_ylim(0.0, 3.85)
    ax1.set_xlabel(r"Sound speed $c_s$")
    ax1.set_ylabel(r"Maximal attenuation $R\,\Gamma_s^{\max}(c_s)$")
    ax1.set_title(r"(a) Numerical evaluation of proved bounds")
    ax1.grid(True, alpha=0.25, lw=0.6)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#cccccc",
               fontsize=6.5, labelspacing=0.28, borderpad=0.35)

    # Panel (b): Stiff-fluid zoom R*Gamma_s / delta vs delta = 1 - c_s on log scale
    deltas = np.logspace(-6, -1, 140)
    ub_over_d = np.array([min_pure_comb(float(d), b_lo=0.05, b_hi=20.0) / d for d in deltas])
    lb_over_d = np.array([min_legendre(float(d), L_of_B, b_lo=0.0, b_hi=20.0) / d for d in deltas])
    # Parametric primal witness curve on the monotone high-frequency branch (delta <= 0.1)
    om_curve = np.linspace(1.899046, 11.2, 400)
    wit_pairs = [witness_cs_RG(om) for om in om_curve]
    wit_deltas = np.array([1.0 - c for c, _ in wit_pairs])
    wit_over_d = np.array([r / (1.0 - c) for c, r in wit_pairs])
    mask = (wit_deltas >= 1e-6) & (wit_deltas <= 1e-1)
    wit_deltas = wit_deltas[mask]
    wit_over_d = wit_over_d[mask]

    two_term = (4.0 / PI) * (np.log(1.0 / deltas) + np.log(np.log(1.0 / deltas)))
    sharp_asymp_ref = (4.0 / PI) * (
        np.log(1.0 / deltas) + np.log(np.log(1.0 / deltas)) + (4.0 / 3.0 + math.log(4.0 / PI))
    )
    stiff_23_over_d = 2.0 * ((48.0 * PI / 5.0) ** (1.0 / 3.0)) * (deltas ** (-1.0 / 3.0))

    ax2.fill_between(deltas, lb_over_d, ub_over_d, color="#d6e6f4", alpha=0.65,
                     label=r"Proved band $[L,\text{pure comb}]$ / $\delta$")
    ax2.semilogx(deltas, ub_over_d, color="#1b4f72", lw=1.8, label=r"Pure-comb UB / $\delta$")
    ax2.semilogx(wit_deltas, wit_over_d, color="#0e6251", lw=1.75,
                 label=r"Prop. 4.2 Witness LB / $\delta$")
    ax2.semilogx(deltas, sharp_asymp_ref, color="#117a65", lw=1.25, ls="-.", alpha=0.85,
                 label=r"Cor. 4.3 asymp. ref. ($\frac{4}{3}+\ln\frac{4}{\pi}$)")
    ax2.semilogx(deltas, two_term, color="#27ae60", lw=1.25, ls="--",
                 label=r"Leading $\frac{4}{\pi}(\ln\frac{1}{\delta} + \ln\ln\frac{1}{\delta})$")
    ax2.semilogx(deltas, lb_over_d, color="#922b21", lw=1.55, label=r"$L$-env. LB / $\delta$")
    ax2.semilogx(deltas, stiff_23_over_d, color="#d35400", lw=1.3, ls=":",
                 label=r"Remark 2.2: $2(\frac{48\pi}{5})^{1/3}\delta^{-1/3}$")

    ax2.set_xlim(1e-6, 1.05e-1)
    ax2.set_ylim(2.0, 32.0)
    ax2.invert_xaxis()
    ax2.set_xlabel(r"Stiff-fluid distance $\delta = 1 - c_s$ (log scale, $c_s \to 1^-$ right)")
    ax2.set_ylabel(r"Normalized attenuation $R\,\Gamma_s^{\max}(1-\delta) / \delta$")
    ax2.set_title(r"(b) Two-term logarithmic scaling as $\delta \downarrow 0$")
    ax2.grid(True, which="major", alpha=0.28, lw=0.6)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#cccccc",
               fontsize=6.5, labelspacing=0.28, borderpad=0.35)

    out_path = OUT_DIR / "fig2_stiff_sound_envelope.pdf"
    fig.savefig(out_path, metadata={"CreationDate": None})
    plt.close(fig)
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    configure_style()
    make_fig1()
    make_fig2()
