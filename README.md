# Positive partial transpose excludes maximal Schmidt number in square systems

[![DOI: 10.5281/zenodo.25297431](https://zenodo.org/badge/DOI/10.5281/zenodo.25297431.svg)](https://doi.org/10.5281/zenodo.25297431)

[Read the paper (PDF)](paper/main.pdf) · [Main theorem in Lean](lean/PPT/EndToEnd/Main.lean) · [Matrix formulation](lean/VerifySpec.lean) · [Paper-to-Lean map](paper/LEAN-CORRESPONDENCE.md)

A pure state on two $d$-dimensional systems can have Schmidt rank $d$. Can a mixed state with positive partial transpose (PPT) require a vector of that rank in **every** pure-state decomposition? The paper gives a negative answer for all $d \ge 2$. This is the Schmidt-number form of [Conjecture II.1 of Christandl, Müller-Hermes and Wolf](https://arxiv.org/abs/1807.01266v2).

## Result

For any integer $d \ge 2$, let $\rho$ be a positive semidefinite operator on $\mathbb{C}^d \otimes \mathbb{C}^d$ and let $\rho^\Gamma$ denote its partial transpose. Then

$$
\rho^\Gamma \ge 0 \quad\Longrightarrow\quad \mathrm{SN}(\rho) \le d-1.
$$

In other words, $\rho$ is a finite sum of operators $v_i v_i^\ast$ in which every vector $v_i$ has a singular coefficient matrix. These matrices need not have a common kernel. The operator may be singular, and its trace need not be one. The zero operator admits the empty sum.

In dimension four, the [appendix](paper/sections/09-example.tex) constructs a rational state of rank seven with positive definite partial transpose and Schmidt number three. The Lean sources give the [matrix properties](lean/PPT/EndToEnd/ConcreteExample.lean) and [exact Schmidt number](lean/PPT/EndToEnd/ExampleFinal.lean). The paper also shows that rank seven is minimal under the extra condition $\rho^\Gamma > 0$. The general theorem does not establish that the bound is attained in every dimension.

## Guide to the proof

- The [main paper](paper/main.pdf) reviews the small dimensions, including Lee's theorem for $d=4$. For $d=5$ it uses a topological argument to find a separable compression. For $d \ge 6$ a hypothetical counterexample gives a matrix pencil whose spectral constraints are incompatible.
- The [dimension-four supplement](paper/dimension-four.pdf) gives an analytic proof of the common-kernel incidence used in Lee's argument.
- The [dimension-five supplement](paper/dimension-five.pdf) extends the matrix-pencil approach to $d=5$. The Lean development follows both supplements. The topological proof in §2 of the main paper lies outside its scope.

## Reproduce the checks

From the repository root, check the supplied files before rebuilding.

```sh
sha256sum -c SHA256SUMS.txt
```

### Lean

The [Lean guide](lean/README.md) explains how to prepare the dependencies and run the [verification script](lean/verify.py). The development targets **Lean 4.37.0** and a [pinned source port of Mathlib](lean/dependency-port/inputs.json). The dependency sources and ProofWidgets assets must be supplied separately.

Start with [`PPT.EndToEnd.ppt_schmidt_le_pred`](lean/PPT/EndToEnd/Main.lean). [`VerifySpec.lean`](lean/VerifySpec.lean) restates the conclusion as a finite sum using ordinary matrix rank. The verification script compiles the project from source, audits [selected declarations](lean/AUDIT-TARGETS.json) for axiom dependencies and requests a fresh kernel replay. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. All 486 Lean sources compiled from scratch with warnings treated as errors. Each of the 20 audited declarations used exactly these three axioms. The kernel replay is a separate step.

### Exact arithmetic

Use Python 3.9 or later. These scripts require only the standard library and run independently of Lean.

```sh
python3 computations/finite_cover.py
python3 computations/dimension_five.py
python3 computations/rank_seven.py
```

| Script | Expected checks |
| --- | --- |
| [finite_cover.py](computations/finite_cover.py) | Dimensions 6–31, with 260 initial boxes, 2,359 terminal boxes and maximum depth 25. |
| [dimension_five.py](computations/dimension_five.py) | Dimension five, with 3,335 terminal boxes across the three sign imbalances $v=1,3,5$. |
| [rank_seven.py](computations/rank_seven.py) | Rank and trace of the unnormalized matrix, 16 bounds on leading principal minors of the partial-transpose blocks and the pairing $-217/100$. |

The two covers test scalar inequalities. The paper and the Lean sources supply the argument that a matrix counterexample would have to satisfy those inequalities.

### Build the PDFs

The [typesetting guide](paper/README.md) gives the Tectonic commands for the paper and both supplements.

## AI use and review status

The research, mathematical proof, Lean formalization and manuscript were developed with a multi-agent AI system under human direction. Independent external peer review has yet to take place. Feedback is welcome.

## Citation

Please cite the [archived version](https://zenodo.org/records/25297431) by title and DOI.

> *Positive partial transpose excludes maximal Schmidt number in square systems* (2026). Version 1.0.0 [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25297431](https://doi.org/10.5281/zenodo.25297431)

<details>
<summary>Copy BibTeX</summary>

```bibtex
@misc{PPTSchmidtBound2026,
  title        = {{Positive partial transpose excludes maximal Schmidt number in square systems}},
  year         = {2026},
  version      = {1.0.0},
  howpublished = {Zenodo preprint},
  doi          = {10.5281/zenodo.25297431},
  url          = {https://doi.org/10.5281/zenodo.25297431}
}
```

</details>

## License

- The original text and illustrations, including the manuscript, supplements, LaTeX sources and documentation, are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt).
- The original Lean formalization and supporting code are licensed under [Apache 2.0](LICENSES/Apache-2.0.txt).

See [license scope](LICENSE.md) and [third-party notices](NOTICE.md) for attribution and the terms that apply to third-party materials.
