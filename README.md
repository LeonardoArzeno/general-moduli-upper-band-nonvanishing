# Improving the 3/8-, 5/13-, and 2/5-Bounds for Central Non-Vanishing of Dirichlet L-Functions Modulo General Conductors

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))  
**Zenodo Preprint (v1.0.0):** [doi:10.5281/zenodo.25549202](https://doi.org/10.5281/zenodo.25549202) (Concept DOI: [10.5281/zenodo.25549201](https://doi.org/10.5281/zenodo.25549201))

## Main Results

Building on Sections 8–10 of Durkan–Pearce-Crump (`arXiv:2609.06167v3`, Oct 26, 2026), Čech–Matomäki (`arXiv:2501.12526v3`, §10), and the author's prime-modulus companion preprint (`doi:10.5281/zenodo.25547815`), this repository improves all four non-vanishing bounds of Durkan–Pearce-Crump for central values $L(\tfrac12, \chi)$ modulo general and structured composite conductors $q \not\equiv 2 \pmod{4}$ (both parities $j \in \{0,1\}$):

*(Note: as recorded in Remark 1.5 of the paper, our theorems depend on Sections 8–10 of `arXiv:2609.06167v3`, which those authors state were developed and written with AI assistance, and therefore inherit the status of those underlying estimates.)*

| Result | Conductor family ($q \not\equiv 2 \pmod 4$) | Prior record (`arXiv:2609.06167v3`) | New unconditional lower bound |
|---|---|---|---|
| **Theorem 1.1(i)** | **Every** sufficiently large admissible $q$ (linear weights, $\delta=\frac{1}{200},\,\theta_3=\frac{17}{50}$) | $\frac{3}{8} - \varepsilon = 0.375000$ | $\frac{743199}{1980064} - \varepsilon = \frac{3}{8} + \frac{675}{1980064} - \varepsilon \approx 0.3753409$ |
| **Theorem 1.1(ii)** | **Every** sufficiently large admissible $q$ (quadratic $P_{\mathrm{long}}$, $\alpha=-\frac{1}{32},\,\delta=\frac{1}{400},\,\theta_3=\frac{69}{200}$) | $\frac{3}{8} - \varepsilon = 0.375000$ | $\frac{1187024556659167399}{3161865267962841389} - \varepsilon \approx 0.3754191$ |
| **Theorem 1.2** | Every admissible $q$ with $P(q) \le q^{1/2}$ (all squarefree $q$; density $1$, $\ll_\varepsilon X^{3/4}$ exceptions) | $\frac{5}{13} - \varepsilon \approx 0.3846154$ | $\frac{2393605}{6223013} - \varepsilon = \frac{5}{13} + \frac{1800}{80899169} - \varepsilon \approx 0.3846376$ |
| **Theorem 1.3** | Admissible $q$ with $s \mid P(q)$ in $[q^{1/3-\eta}, q^{1/3+\eta}]$ (incl. $q=rp^2$, $p^{4-\eta}\le r\le p^{4+\eta}$) | $\frac{2}{5} - \varepsilon = 0.4000000$ | $\frac{123935}{309833} - \varepsilon$ (linear) / $\frac{495767755631}{1239400949417} - \varepsilon \approx 0.4000060$ (quad) |
| **Theorem 1.4** | Almost all $p^2$, $mp^2$, and hybrid $rp^2$ ($r \le p^a$, $0 \le a < 1$) | $\frac{5}{13}-\varepsilon$ / $\frac{2a+5}{6a+13}-\varepsilon$ | $\frac{2393605}{6223013}-\varepsilon$ / $\frac{2a+5}{6a+13}+\Delta(a)-\varepsilon$ ($\frac{667}{1778}$ at $a=\frac12$) |

*(Remark 1.6 reports the purely numerical smooth variational ceilings computed via both 80-node Gauss–Legendre and 48-node FEM quadrature: `0.3754677` at $\theta_3 = \frac{69}{200}$, `0.3755010` as $\theta_3 \to \frac{7}{20}$, and `0.4000066` for Theorem 1.3.)*

## Repository Contents

- `paper/general_moduli_upper_band_nonvanishing.tex` & `.pdf` — Complete manuscript.
- `scripts/verify_general_moduli_nonvanishing.py` & `_output.txt` — Independent Python/SymPy verification (exact Gram matrices & Schur complements, GL/FEM variational ceilings, 50,000-trial 4-case lemma audit, direct $p^2$ Schatten $S^4$ checks, composite-modulus primitive orthogonality for both parities, and primorial Euler cancellation).
- `lean/GeneralModuliNonvanishing.lean` & `_compile.log` — Lean 4 + Mathlib formal certification (zero `sorry`, zero warnings, standard axioms only) of the combinatorial and algebraic steps: Lemma 5.3 (4-case powerful-part partition), all uniform exponent-slack inequalities, universal Schur residual positivity, and all exact $3 \times 3$ rational Gram/Cauchy–Schwarz certificates. (The analytic moment estimates are proved on paper in Sections 3–6 on top of Bui 2012 and Durkan–Pearce-Crump v3.)

## Reproduction

```bash
python scripts/verify_general_moduli_nonvanishing.py
pdflatex -interaction=nonstopmode paper/general_moduli_upper_band_nonvanishing.tex
lake env lean lean/GeneralModuliNonvanishing.lean
```
