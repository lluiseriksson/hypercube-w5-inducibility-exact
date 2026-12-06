# Exact Resolution of the 3-Cube Cherry Inducibility $\lambda(W_5) = 1/3$

[![Verify W5 Exact Certificate & Lean 4](https://github.com/lluiseriksson/hypercube-w5-inducibility-exact/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/hypercube-w5-inducibility-exact/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** MIT (code, certificates, Lean 4 formalization) / CC-BY-4.0 (manuscript)

## Main Theorem

For the $3$-cube induced cherry configuration $W_5 := \{(0,0,0), (0,0,1), (0,1,0)\} \subseteq \{0,1\}^3$—one of the last three unresolved $3$-cube inducibility configurations of Goldwasser–Hansen (*J. Graph Theory* 105(4):501–522, 2024) and Bodnár–Pikhurko (`arXiv:2503.03408`, 2025, where $Q_4$ flag algebras stopped at $1/3 + 6.4\times 10^{-5}$)—we prove the exact zero-gap identity:

$$\lambda(W_5) = \frac{1}{3}.$$

More precisely, for all $n \ge 5$:

$$\mathrm{ind}(W_5, Q_n) \le \frac{1}{3} + \frac{31{,}037}{12{,}500(n-2)} + \frac{451{,}851}{100{,}000(n-3)} + \frac{49{,}493}{100{,}000(n-4)} + \frac{64{,}917}{50{,}000(n-2)(n-3)},$$

beating Bodnár–Pikhurko's $1/3 + 6.4\times 10^{-5}$ for every $n \ge 117{,}135$ and certifying $\mathrm{ind}(W_5, Q_n) < 1/3 + 9/(n-4)$ for all $n \ge 5$.

## Certificate & Verification Summary

- **Compact Exact Certificate (`certs/cert_w5_exact_one_third.json`, `41,717` bytes):**
  - Common integer denominator $D_Y = 27{,}753{,}076{,}800{,}000$, $D_5 = 3{,}840\,D_Y = 106{,}571{,}814{,}912{,}000{,}000 = 3 \times 35{,}523{,}938{,}304{,}000{,}000$.
  - $38$ active $Q_4$-orbits ($1{,}358$ masks), $17$ active $Q_3$-roots, $27$ strictly positive definite reduced blocks (`10` $Q_4$ + `17` $(3,4)$; block $(1,2)_0 \equiv 0$) with integer basis matrices $Z_b$ in $\{-4,\dots,4\}$ (and $\{-1,0,1\}$ across all $17$ $(3,4)$ blocks).
  - Exact rational Sylvester $LDL^\top$ positive definiteness for all `27/27` blocks (`min pivot > 8.1e-6`).
  - Exhaustive zero-float integer check across all $2^{32}$ colorings of $Q_5$: `0` violations above $1/3$, exactly `265` tight Case-1 patterns attaining $F_5(H) = 1/3$ (containing all `55/55` Case-1 realizations of $\mu^*$), strict stability gap `> 1.995e-3` on all `119,287` remaining Case-1 patterns, `> 1.998e-3` on Case 2a, and `> 1.879e-2` on all `2,570` Case-2b profiles.

## Reproducibility

```bash
# 1. Primary pure-stdlib AST-audited zero-float verifier (6/6 checks)
python3 verify/verify_zero_float.py

# 2. Independent cross-verifier: B_4 invariance + exact Fraction LHS - RHS == 0 on Q_5 & Q_6 (5/5 checks)
python3 verify/verify_cross_and_invariance.py

# 3. Zero-dependency Lean 4.31.0 formalization (0 sorry, 0 warnings, standard axioms only)
cd lean && lake build && .lake/build/bin/w5_exact_check
```
