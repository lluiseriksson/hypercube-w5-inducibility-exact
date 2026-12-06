import json, math, pathlib
from fractions import Fraction
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

# Exact data from verified certificate & mu* closed form
def comb_int(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0

def mu_star_even(m):
    # Exact density of W_5 in mu* on Q_{2m}
    def pk(k):
        c = [0, 0, 0]
        for i in range(k + 1):
            c[i % 3] += comb_int(k, i)
        return [Fraction(x, 1 << k) for x in c]
    pa = pk(m - 2)
    pb = pk(m - 1)
    return float(Fraction(2 * comb_int(m, 2) * m, comb_int(2 * m, 3)) * (pa[0] + pa[2]) * (pb[1] + pb[2]))

def env_w5(n):
    return (1.0 / 3.0) + 2.48296 / (n - 2) + 4.51851 / (n - 3) + 0.49493 / (n - 4) + 1.29834 / ((n - 2) * (n - 3))

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

# Panel (a): Convergence of our exact all-n upper envelope envW5(n) to 1/3 vs Bodnar-Pikhurko Q4 wall & mu* lower bound
ns = np.logspace(np.log10(200), np.log10(2e6), 400)
gaps_env = np.array([env_w5(n) - 1.0 / 3.0 for n in ns])
ax1.loglog(ns, gaps_env, color="#1b4f72", lw=2.2, label=r"Exact $Q_5$ all-$n$ envelope $\mathrm{env}_{W_5}(n) - \frac{1}{3}$")
ax1.axhline(6.4e-5, color="#b03a2e", ls="--", lw=1.6, label=r"Bodnár–Pikhurko (2025) $Q_4$ wall ($6.4\times 10^{-5}$)")
ax1.axvline(117135, color="#196f3d", ls=":", lw=1.4)
ax1.scatter([117135], [6.4e-5], color="#196f3d", zorder=5, s=42, label=r"Sharp crossover $n_0 = 117{,}135$")
ax1.annotate(r"$n_0 = 117{,}135$" + "\n" + r"($< \frac{1}{3} + 6.4\times 10^{-5}$)",
             xy=(117135, 6.4e-5), xytext=(2200, 1.3e-5),
             arrowprops=dict(arrowstyle="->", color="#196f3d", lw=1.1),
             fontsize=8.3, color="#145a32", fontweight="bold")
# Also plot 9/(n-4) Lean asymptotic envelope
ax1.loglog(ns, 9.0 / (ns - 4.0), color="#7f8c8d", ls="-.", lw=1.1, alpha=0.8, label=r"Lean 4 certified bound $9/(n-4)$")
ax1.set_xlabel(r"Hypercube dimension $n$ (log scale)")
ax1.set_ylabel(r"Excess above exact limit $\frac{1}{3}$ (log scale)")
ax1.set_title(r"(a) All-$n$ convergence $\mathrm{ind}(W_5, Q_n) \to \frac{1}{3}$")
ax1.set_xlim(200, 2e6)
ax1.set_ylim(2e-6, 0.08)
ax1.grid(True, which="both", ls=":", alpha=0.35)
ax1.legend(loc="upper right", frameon=True, framealpha=0.95)

# Panel (b): Exact Q_5 certificate stability gap across all 3 dichotomy regimes!
cats = [
    "Tight Case 1\n(265 patterns;\n55/55 of $\\mu^*$)",
    "Non-tight Case 1\n(119,287 patterns)",
    "Case 2a\n($\\leq 1$ active $Q_4$)",
    "Case 2b\n(2,570 opposite\nactive pairs)",
]
max_vals = [1.0 / 3.0, 1.0 / 3.0 - 0.001995418, 1.0 / 3.0 - 0.001998199, 1.0 / 3.0 - 0.01879426]
slacks = [0.0, 1.9954e-3, 1.9982e-3, 1.8794e-2]
colors = ["#196f3d", "#2874a6", "#5499c7", "#85c1e9"]
bars = ax2.bar(range(4), max_vals, color=colors, width=0.58, edgecolor="#1c2833", lw=0.8)
ax2.axhline(1.0 / 3.0, color="#196f3d", ls="--", lw=1.4, label=r"Exact threshold $1/3 = 0.333\ldots$")
ax2.set_ylim(0.305, 0.342)
ax2.set_xticks(range(4))
ax2.set_xticklabels(cats, fontsize=8.0)
ax2.set_ylabel(r"Exact certified maximum $\max F_5(H)$")
ax2.set_title(r"(b) Exact zero-gap certification & stability gap across $2^{32}$ $Q_5$'s")
ax2.grid(True, axis="y", ls=":", alpha=0.4)
labels_top = [r"$= \frac{1}{3}$ exact", "$-1.995$\n" + r"$\times 10^{-3}$", "$-1.998$\n" + r"$\times 10^{-3}$", r"$-1.879\times 10^{-2}$"]
for i, (b, lbl) in enumerate(zip(bars, labels_top)):
    if i in (1, 2):
        ax2.text(b.get_x() + b.get_width() / 2.0, b.get_height() - 0.0018, lbl,
                 ha="center", va="top", fontsize=7.6, fontweight="bold", color="white", linespacing=1.15)
    else:
        ax2.text(b.get_x() + b.get_width() / 2.0, b.get_height() + 0.0008, lbl,
                 ha="center", va="bottom", fontsize=8.2, fontweight="bold",
                 color="#145a32" if i == 0 else "#1b4f72")
ax2.legend(loc="upper right", frameon=True, framealpha=0.95)

plt.tight_layout(w_pad=2.2)
out_dir = pathlib.Path(__file__).resolve().parent.parent / "paper" / "figures"
out_dir.mkdir(parents=True, exist_ok=True)
out_pdf = out_dir / "w5_exact_inducibility.pdf"
out_png = out_dir / "w5_exact_inducibility.png"
fig.savefig(out_pdf, bbox_inches="tight")
fig.savefig(out_png, bbox_inches="tight", dpi=200)
print("FIGURES_GENERATED_OK:", out_pdf, out_png)
