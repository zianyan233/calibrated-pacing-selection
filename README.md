# Calibrated Refinement Can Lower Revenue and Welfare at Every Pure Equilibrium

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Independent preprint, 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Problem source](SOURCE.md) · [Formalization guide](FORMALIZATION.md) · [Checks](verification/)

Can better predictions hurt both the seller and the allocation, even if the seller can pick the most favorable pure equilibrium? **Yes.** With three advertisers and three equally likely users, refining a single cluster into singletons forces both quantities down. Neither side of the comparison is empty.

| Per-user quantity | One pooled cluster, any pure equilibrium | Three singletons, unique pure equilibrium |
|---|---:|---:|
| Revenue | at least 13/21 | 10/21 |
| Welfare | 1 | 19/21 |

All nine values are strictly positive. Each advertiser chooses one nonnegative real multiplier across all clusters, including the option of bidding above value. One fixed priority order breaks highest-bid ties. The fine equilibrium multipliers are $(1/7,3/4,1)$.

## Problem source and scope

This answers the request for a stronger equilibrium-based characterization in [Ashwinkumar Badanidiyuru, ICML 2026, Appendix C, item 5](https://raw.githubusercontent.com/mlresearch/v306/main/assets/badanidiyuru26a/badanidiyuru26a.pdf#page=18). It is a result about **equilibrium selection** in the unbudgeted, single-slot, first-price MAX-CPA model. It is not a theorem guaranteeing a pure equilibrium in every market or an answer to every question in Appendix C.

* Three bidders and three fine clusters are both necessary for strict joint loss under **every** selection.
* With just three fine clusters the revenue ratio can approach zero uniformly across pure equilibrium choices.
* With $K$ fine clusters, every fine pure equilibrium has welfare at least $1-((K-1)/K)^K$ times the fine optimum, hence at least that fraction of any coarse allocation. For each $K\ge2$ this is a sharp infimum for strictly positive values, not an attained minimum.

The Lean proofs cover the concrete witness, including all real unilateral deviations, and the general welfare guarantee. The dimension barriers, parameter families, limits and nonattainment are mathematical arguments in the paper. See the [precise correspondence](FORMALIZATION.md).

## Reproduction

Verify the file inventory from a clean checkout using `sha256sum -c SHA256SUMS`. Run the following commands at the repository root. For the exact rational checks, use Python 3.10 or later with assertions enabled; no third-party packages are needed.

~~~sh
python3 -B verification/model.py
python3 -B verification/all_profiles.py
python3 -B verification/floor.py
~~~

[Reference output](verification/replay.txt). The all-profile checker projects rational polyhedra with strict facets over real multipliers. It handles six concrete instances, not infinitely many markets.

With Lean 4 and Lake installed:

~~~sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The toolchain and Mathlib revision are pinned. The [declaration list](lean/Audit.lean) has 48 probes; the [recorded axiom report](verification/axioms.txt) uses only `propext`, `Classical.choice` and `Quot.sound`. The [module log](verification/lean-runs.tsv) records direct single-threaded Lean compilation of the included source files; it is not a timing claim about Lake or a fresh dependency download.

To rebuild the manuscript with a standard TeX Live installation:

~~~sh
cd paper
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
~~~

## Citation and disclosure

This independent preprint is **not** an ICML publication. AI assistance was used extensively in the mathematical development, manuscript, formalization, programs and checks. Exact tests complement the proofs; they do not establish novelty or substitute for peer review.

See [CITATION.cff](CITATION.cff) for citation metadata and [LICENSE](LICENSE) for the MIT terms.
