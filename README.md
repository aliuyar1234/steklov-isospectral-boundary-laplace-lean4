> **Preprint DOI:** [10.5281/zenodo.25419114](https://doi.org/10.5281/zenodo.25419114) · **PDF:** [PAPER.pdf](PAPER.pdf) · **Web page:** https://aliuyar.dev/math/steklov-isospectral-different-boundary-laplace-spectra/

# Steklov isospectral manifolds with different boundary Laplace spectra

**The implication is false.** The answer to the existence question in [Girouard, Parnovski, Polterovich and Sher, Question 1.11](https://arxiv.org/pdf/1311.5533v1#page=3) is yes. The examples use the ordinary unweighted condition on the entire boundary, at frequency zero. They compare multiplicities at every real Steklov parameter, including zero.

[Manuscript](PAPER.tex) · [Lean theorem: Question 1.11](Steklov.lean#L110-L197) · [Verification](verify.sh) · [Metadata](metadata.json)

| Construction | Dimension | Components on each side: manifold / boundary | Boundary multiplicity difference, left minus right | Proof |
|---|---|---|---|---|
| Theorem 1 | 4 | 3 / 6 | +1 at 1 | Lean and paper |
| Products of Theorem 1 | ≥ 5 | 3 / 6 | +1 at 1 | Paper |
| Theorem 4 | ≥ 7 | 1 / 2 | +1 at 6 | Paper, [finite pairing](Steklov/Pairs.lean) in Lean |
| Theorem 5 | ≥ 7 | 1 / 1 | +1 at 6 | Paper |

The four-dimensional pair settles the question. Each manifold has Steklov nullity three and boundary Laplace nullity six. Question 1.11 imposes no connectedness assumption. Example 1.9 of the same paper explicitly uses disjoint unions of cylinders.

Theorem 5 gives a separate comparison when both the manifold and its boundary must be connected. These arguments leave dimension three and connected manifolds in dimensions four through six undecided.

## The same interior equations give different boundary equations

Each side of Theorem 1 is a union of three free quotients of cylinders. The covers and the quotient choices are explicit in (1)–(4). The half-turn in the $x$ coordinate prevents fixed points, even at the ends. No boundary face carries a different condition.

1. Multiply the unknown by $Hh$. The term $Q=H''/H$ enters the interior equation. The normal derivative condition is unchanged because $H'$ vanishes at both ends. In the intrinsic boundary Laplacian the entire normal term is absent.
2. Compare the fixed dimensions for the two quotient involutions. First $\partial_z$, then $Jf=(h^3(f''+f))'$ on the $z$-independent space, interchange both reflection signs. Each operator is invertible on its image. Only its kernel can affect the difference. In the final kernel the $h$ term cancels, leaving cosine and sine.
3. For each of the three covers the two remaining scalar equations have opposite signs in the difference. Their potentials match in a cycle on the entire interval. This proves equality at each Steklov parameter even if there are coincidences elsewhere in the spectrum.
4. Without $Q$, only the cosine term on cover 23 at $t=0$ reaches the threshold 1. Its constant $x$ coefficient descends on the left only. This proves an exact multiplicity gap, without assuming that 1 is absent on the right.

Theorem 4 uses one connected cover. Two independent half-turns in four angles leave 25 of the 81 kernel products. The two quotient choices give different signs on eight products. Swapping the active pair and reversing the interval identifies their interior equations. Removing $Q$ leaves one extra boundary coefficient at 6.

Theorem 5 uses a quarter turn in $x$ to pair the equations instead. A free involution reversing the interval and shifting $z$ identifies the two ends. The surviving boundary coefficient at 6 is now $f(x)=\exp(\cos(2x)/8)$. A weighted energy identity shows that its span accounts for the entire difference.

In each construction the product argument adds the same torus Laplacian to the scalar equations. It does not assume that ordinary Steklov isospectrality passes to arbitrary products.

## The main theorem compares all smooth eigenspaces on actual manifolds

Read the type of [`Steklov.question_1_11`](Steklov.lean#L110-L174) first. It has no hypotheses and uses only Lean and Mathlib constants. The conclusion `realizes s l ∧ realizes s r` requires two manifolds with the **same** function `s : ℝ → ℕ` of Steklov multiplicities. The boundary multiplicities satisfy `l 1 = r 1 + 1`. The theorem also gives `s 0 = 3`, `l 0 = 6` and `r 0 = 6`.

1. Each `realizes` fixes a smooth compact four-manifold `M = Y × [0,π]` and a smooth Riemannian metric `g` **before** quantifying over parameters. The model is a three-dimensional vector space times a one-dimensional half-space. The proof identifies `Y × {0,π}` with the entire manifold boundary, and proves that it is nonempty and meets every component.
2. The metric `γ t` is the pullback of `g` by the slice inclusion. In the order $(x,\theta,z,t)$ the tensor in every atlas chart is diagonal with entries `1, a, k, 1`. Here `a` and `k` denote the two spatial metric coefficients, not the warping function $a_e$ in (3). Both densities are $\sqrt{ak}$. The type spells out the Laplace–Beltrami divergence formulas; `lap` omits just the normal term and allows independent data on both faces.
3. The predicate `st` uses the smooth harmonic problem [(1.1), p. 1](https://arxiv.org/pdf/1311.5533v1#page=1). Smooth up to the boundary means locally smoothly extendible. The interior equation has right side zero. At **every** boundary point the manifold differential applied to the outward unit normal is `σ * φ`. The sign of the normal is certified by applying the differential of the time coordinate. No extra boundary weight or frequency occurs.
4. For each real parameter, membership of a trace in the subspace is an **equivalence** with the corresponding eigenproblem. Lean proves uniqueness of smooth harmonic extensions and finite dimensionality of each space, so neither a chosen subset of eigenfunctions nor the `finrank` convention on infinite-dimensional spaces can determine the result.

The proof uses the multiplicity function as the full spectrum, including zeros at absent parameters. This is the smooth eigenproblem of the source. It needs no assumption about arbitrary Dirichlet data. The usual general results on discreteness, weak regularity and the operator on $L^2$ are outside the formalization. Independent human review is pending.

## From the quotient to the three covers

The intermediate [`Steklov.witness`](Steklov.lean#L34-L98) describes the three invariant trace spaces in periodic coordinates. Here `j` chooses a reflection, reversed for the third cover, and `S` selects Steklov (`true`) or boundary Laplace (`false`). The proof lifts solutions from the quotient and descends arbitrary triples of invariant solutions. It uses a partition of unity for extension across the boundary and averages extensions before descent. The resulting linear equivalence transfers the count to the manifolds.

| Step | Lean sources |
|---|---|
| Free involutions, compact Hausdorff quotients and smooth atlases | [Orbit](Steklov/Orbit.lean), [Atlas](Steklov/Atlas.lean) |
| Tangent bundle metrics, pullback to slices, boundary and normals | [Cylinder](Steklov/Cylinder.lean), [Tensor](Steklov/Tensor.lean), [Realize](Steklov/Realize.lean) |
| Extension, descent and the two divergence formulas | [Extension](Steklov/Extension.lean), [Descent](Steklov/Descent.lean), [Spectra](Steklov/Spectra.lean), [Laplace](Steklov/Laplace.lean) |
| Both directions of the eigenspace identification and the dimension equality | [Correspondence](Steklov/Correspondence.lean), [Multiplicity](Steklov/Multiplicity.lean) |
| Metric coefficients, endpoint derivatives and matching potentials | [Metric](Steklov/Metric.lean), [Divergence](Steklov/Divergence.lean) |
| Change of unknown, including the two normal signs | [Conjugation](Steklov/Conjugation.lean), [Quotients](Steklov/Quotients.lean) |
| Angular commutation, kernel, trivial kernel-image intersection | [Operator](Steklov/Operator.lean), [Kernel](Steklov/Kernel.lean) |
| Fixed dimensions, stability and successive reduction | [Fixed](Steklov/Fixed.lean), [Actions](Steklov/Actions.lean), [Cover](Steklov/Cover.lean) |
| Exact separation, scalar dimensions and cancellation | [Separation](Steklov/Separation.lean), [Comparison](Steklov/Comparison.lean), [Ends](Steklov/Ends.lean), [Count](Steklov/Count.lean) |
| Maximum tests, finite sampling and trace injectivity | [Box](Steklov/Box.lean), [Normal](Steklov/Normal.lean), [Peak](Steklov/Peak.lean), [Estimates](Steklov/Estimates.lean), [Finite](Steklov/Finite.lean), [Traces](Steklov/Traces.lean) |
| Flux integrals, vanishing derivatives and exact nullities | [Green](Steklov/Green.lean), [Nullity](Steklov/Nullity.lean) |

## Ordered eigenvalue-list audit (`v1.1.0`)

- [`SpectrumAudit.lean`](SpectrumAudit.lean) (Mathlib-only): defines `Lists m a` (nondecreasing enumeration with multiplicity `m`) and proves `ordered_eq_iff` and `compare_lists`.
- [`QuestionLists.lean`](QuestionLists.lean): applies `compare_lists` directly to the witnesses of `Steklov.question_1_11`, showing that for any nondecreasing enumerations of the Steklov and boundary-Laplace multiplicities, the Steklov lists agree at every index while the boundary-Laplace lists differ.

## Reproduction

Use the official Linux x86-64 Lean 4.37.0 distribution with Elan, Git, Bash, `jq` and `sha256sum`. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and Mathlib. From this directory:

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=1
lake exe cache get $(awk '/import Mathlib\./{print $NF}' Steklov/*.lean | sort -u)
lake build
```

The main theorem's axiom check is reproducible separately:

```sh
printf 'import Steklov\n#print axioms Steklov.question_1_11\n' | lake env lean --stdin
```

```text
'Steklov.question_1_11' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For the full check, run the commands below sequentially. `lake clean steklov` discards only the project build. The replay script rebuilds the proof, checks actual axiom dependencies and the constants in all three theorem types, replays the project modules, exports all three targets and checks their transitive dependencies. It ends by replaying the root and all imports in a fresh kernel environment. The default export directory is `.lake/replay`.

```sh
lake clean steklov
bash verify.sh
```

On 19 December 2026 a clean build passed all 39 project module replays and `leanchecker --fresh`. None of the 223 constants in the type of `Steklov.question_1_11` came from this project. The auxiliary `Steklov.witness` uses the same three axioms as the main theorem. `Steklov.connected_pairing` uses `propext` alone.

The combined export passed `leanchecker`, `leanchecker-paranoid`, Lean4Lean (51,547 declarations), Nanoda (53,681), Con-Ron and Con-Leche (51,550 each). The SHA-256 of `question_1_11.ndjson` in that run was `6bc3fab39263ce1c39a531d86d398f4725ca31bc2a92b3b3867bbf236a31e55e`.

The paper uses pdfLaTeX, Latin Modern and the packages in its preamble. Compile it from this directory:

```sh
export SOURCE_DATE_EPOCH=1797638400
for pass in 1 2 3; do pdflatex -halt-on-error -interaction=nonstopmode PAPER.tex || exit 1; done
```

## Source comparison

The original [Example 1.9 and Question 1.11](https://arxiv.org/pdf/1311.5533v1#page=3) distinguish individual boundary areas from the full Laplace spectrum. The product cylinders in that example still have Laplace isospectral boundaries. Corollary 1.12 treats dimension two. The full-boundary question also appears in [Girouard–Polterovich, Open Problem 7](https://ems.press/content/serial-article-files/33609#page=24) and [Colbois–Girouard–Gordon–Sher, Open Question 9.1](https://doi.org/10.1007/s13163-023-00480-3).

The [AIM catalogue entry 1027](https://github.com/MColbrook/AIM/blob/main/problems/1027-does-the-steklov-spectrum-determine-the-boundary-laplace-spectrum.md) records a partial status as of 30 October 2026 and spells out the component and frequency conventions. The [planar construction of Hu–Shi–Tang](https://arxiv.org/abs/2608.10557) concerns surfaces, whose boundary Laplace spectra agree. The literature and project checks on 19 December 2026 located no prior resolution or overlapping project. These checks cannot establish priority.
