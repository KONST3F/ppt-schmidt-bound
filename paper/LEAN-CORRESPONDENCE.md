# Paper-to-Lean map

[Main paper](main.pdf) · [Dimension four](dimension-four.pdf) · [Dimension five](dimension-five.pdf) · [Verification guide](../lean/README.md)

The links below identify the declarations for each part of the proof. See the [verification guide](../lean/README.md) for the separate steps of compilation, axiom audit and kernel replay.

## Theorem 1 and the matrix model

The main declaration is [`PPT.EndToEnd.ppt_schmidt_le_pred`](../lean/PPT/EndToEnd/Main.lean). For any integer $d \ge 2$ and complex matrix $\rho$ indexed by pairs in `Fin d × Fin d`, the only matrix hypotheses are positive semidefiniteness of $\rho$ and of its partial transpose.

[`EndToEndIndependentAudit.exact_published_spec`](../lean/VerifySpec.lean) gives an independent formulation of the statement. Its proof invokes the main declaration. The conclusion asks for finitely many vectors $v_t$ such that

$$
\rho_{p,q} = \sum_t v_t(p)\,\overline{v_t(q)},
\qquad \mathrm{rank}\bigl((v_t(i,j))_{i,j}\bigr) \le d-1 \quad \text{for every } t.
$$

- **Partial transpose.** `gamma` in [VerifySpec.lean](../lean/VerifySpec.lean) sends the entry at $((i,j),(k,l))$ to the entry at $((k,j),(i,l))$. The appendix transposes the second factor instead. The two results are full transposes of one another, so the two tests for positive semidefiniteness agree.
- **Positivity and rank.** [`PPT.Concrete.ppt_iff_posSemidef`](../lean/PPT/Concrete/Matrices.lean) relates the internal PPT predicate to the two matrix hypotheses. [`PPT.Concrete.schmidtNumberLE_iff_rank_ensemble`](../lean/PPT/Concrete/RankBridge.lean) identifies the internal rank bound with the displayed decomposition using `Matrix.rank`.
- **Normalization.** The paper and the Lean statement both cover unnormalized positive operators. [`PPT.Concrete.schmidt_zero` and `normalize_counterexample`](../lean/PPT/Concrete/Homogeneous.lean) handle zero and reduce a putative counterexample to trace one before constructing a normalized pencil. The matrix formulation allows the empty sum.

## Proof by dimension

[Main.lean](../lean/PPT/EndToEnd/Main.lean) combines the following cases. For $d \ge 5$, [`PPT.EndToEnd.region_from_normalized_contradiction`](../lean/PPT/EndToEnd/NormalizedBridge.lean) turns the impossibility of a normalized pencil into the desired bound.

| Paper | Lean declarations and their role |
| --- | --- |
| §1, $d=2$ | [`PPT.EndToEnd.concrete_two_region` and `exact_ppt2`](../lean/PPT/Low/TwoContract.lean) give the two-qubit case and its ordinary-rank formulation. |
| §1, $d=3$ | [`PPT.EndToEnd.concrete_two_by_three` and `concrete_three_region`](../lean/PPT/EndToEnd/ThreeContract.lean) use separability in size $2 \times 3$ to obtain the square bound. The same file gives `exact_ppt2x3` and `exact_ppt3`. |
| §1 and the [dimension-four supplement](dimension-four.pdf) | The paper invokes Lee's theorem. [`PPT.Four.PolarExistence.section_zero` and `ordinaryProductGate`](../lean/PPT/Four/PolarExistence.lean) establish the incidence hypothesis used by [`PPT.EndToEnd.four_region_from_product_incidence`](../lean/PPT/EndToEnd/FourProductContract.lean). |
| [Dimension-five supplement](dimension-five.pdf) | [`PPT.Concrete.NormalizedPencil.impossible_five`](../lean/PPT/Concrete/FiveFinal.lean) derives the necessary spectral data from the pencil and applies [`PPT.Five.exclusion_odd_signs`](../lean/PPT/Five/VerifiedScalar.lean). This is an analytic alternative to the topological proof in §2. |
| §§3–5, 6.1 and 7–8, $6 \le d \le 31$ | [`PPT.Concrete.NormalizedPencil.no_finite`](../lean/PPT/Concrete/FiniteTheorem.lean) rules out a pencil using the spectral estimates and the rational cover. |
| §§3–6, $d \ge 32$ | [`PPT.Concrete.NormalizedPencil.large_impossible`](../lean/PPT/Concrete/NormalizedMixed.lean) uses the analytic cutoff. |

### What the finite checks establish

- **Dimension five.** [`PPT.Five.finite_five_cover`](../lean/PPT/Five/Coverage.lean) treats the three sign imbalances $v=1,3,5$. The [Python calculation](../computations/dimension_five.py) counts 3,329, 5 and 1 terminal boxes, respectively. [`PPT.Five.exclusion_odd_signs_of_cover`](../lean/PPT/Five/Assembly.lean) needs only the cover for $v=1$. The same file rules out $v \ge 3$ analytically in `exclusion_large_imbalance`.
- **Dimensions 6–31.** [`PPT.Finite.certificate_size`, `finite_cover` and `finite_dimension_exclusion`](../lean/PPT/Finite.lean) give the counts, pointwise coverage and scalar contradiction. The [subdivision plans](../lean/PPT/Finite/Certificates.lean) have 260 initial boxes, 2,359 terminal boxes and maximum depth 25. [`PPT.Finite.leaf_exclusion`](../lean/PPT/Finite/Bridge.lean) connects a successful rational test to the underlying scalar inequalities. The [Python generator](../computations/finite_cover.py) runs separately.

Both covers use rational endpoints and apply to real parameter values, including points on subdivision boundaries. The Python scripts check the arithmetic. The reduction from matrices to the scalar hypotheses is a separate part of the mathematical argument and the Lean development.

## Appendix A. A rank-seven state in dimension four

The declarations below belong to `PPT.EndToEnd.ConcreteExample`.

| Claim about the example | Lean source |
| --- | --- |
| The specified matrix has trace one, is PPT, has positive definite partial transpose and has ordinary rank seven. | [ConcreteExample.lean](../lean/PPT/EndToEnd/ConcreteExample.lean) defines `state` and supplies `trace_one`, `standard_ppt`, `standard_partial_transpose_pd` and `standard_rank`. |
| The Schmidt number is exactly three. | [`not_schmidt_two`](../lean/PPT/EndToEnd/ConcreteExample.lean) gives the lower bound. [`standard_schmidt_three`](../lean/PPT/EndToEnd/ExampleFinal.lean) combines it with Theorem 1 at $d=4$. |

[rank_seven.py](../computations/rank_seven.py) checks rational matrix calculations, including the witness pairing $-217/100$. The step from this calculation to the lower bound on Schmidt number also requires a proof that no decomposition can use only vectors of Schmidt rank at most two. See [`PPT.Example.no_low_rank_ensemble`](../lean/PPT/Ensemble.lean) for the unnormalized matrix and [`PPT.Example.rho_not_schmidt_two`](../lean/PPT/ExampleBridge.lean) for the normalized state.

## Arguments presented in the paper only

The following arguments fall outside the scope of the Lean claims above.

- The decomposability and iteration corollaries in §1.1 and the preparation-cost argument there.
- The topological proof in §2 using two Schur complements and a nonzero characteristic class.
- The final minimal-rank argument in Appendix A. It requires **positive definite** partial transpose. The example alone does not determine the minimum rank among all PPT states of Schmidt number three on this space.
