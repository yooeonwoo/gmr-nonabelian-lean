# A Counterexample to the Gyarmati–Matolcsi–Ruzsa Conjecture

An original Lean 4 formalization of the paper by Chandra Nair, Aref Namayandeh and Zhaobang Zhu. The witness lives in the fourteenth direct power of the dihedral group of order eight. At this power the comparison reduces to $3375 > 3364$. [Paper on arXiv](https://arxiv.org/abs/2611.00156)

| Paper result | Lean declaration in `GmrNonabelian` |
| --- | --- |
| Table 1 for every positive power | `table_one` |
| Strict cardinality inequality in every power at least 14 | `counterexample_family` |
| Four explicit factors and the indexed-family formulation | `disproof_nonabelian_gmr_four`, `disproof_nonabelian_gmr` |
| All five entropy maxima, with upper bounds and attainment | `table_two`, `table_two_witnesses` |
| Exact entropy gap and strict failure for every $0 < ε < 1/17$ | `entropy_gap_exact`, `disproof_nonabelian_gmr_entropy` |
| Attainment of the general coupling optima | `entropy_maxima_attained` |
| Proposition B.1 for every $n ≥ 2$ | `cardinality_iff_entropy` |

The definitions use pointwise multiplication of finite sets, base-two Shannon entropy, and joint laws on products of finite supporting alphabets. For Table 2 a tuple of four bits labels the two elements of each prescribed support. Mathlib writes reflections as `sr i`, representing $sr^i$, so the paper's $r^3s$ is `sr 1`.

The entropy-to-cardinality proof lifts the uniform output distribution through a choice of representations. For the converse, the proof draws independent input tuples and groups their words by exact marginal counts. There are at most $(m+1)^{\sum_i |A_i|}$ such types. In a largest slice for each realized type, the proof chooses a uniform output word and one representation. Reading a uniformly chosen coordinate gives a coupling with the original marginals. This bounds the mean logarithmic slice size by the corresponding conditional entropy times $m$. The logarithmic cost of specifying a type vanishes after division by $m$.

Build with `lake build` using the pinned Lean and Mathlib release `v4.35.0-rc2`. The intentionally admitted declarations in `Challenge.lean` specify the comparison targets. `Solution.lean` imports the proofs and prints their axioms.

Formalization and maintenance by Eonwoo Yoo (yooeonwoo). Automation used `gpt-6.2-astra` with Codex inside Orca. Licensed under [Apache-2.0](LICENSE).
