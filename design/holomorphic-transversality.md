# Holomorphic quantitative transversality

The detailed design of part 78 of `DESIGN.md`, *Holomorphic quantitative
transversality*. It fixes the files of the part, their definitions and
API, the Lean form of its milestone, what it takes from Tau Ceti, Mathlib
and the other parts, and the building issues in the order they can be
done.

The part proves one milestone, *Quantitatively transverse holomorphic
functions on Stein manifolds* (`5RWTG`, statement `PRC31@1`). Its source is
Giroux–Pardon [GirouxPardon2017], Theorem 1.7 and its proof in §§2–4, read
in the authors' arXiv version (arXiv:1411.6176v3). That proof is
Donaldson's method [Donaldson1996] in Auroux's form [Auroux2000],
[Auroux2002], for holomorphic functions with the weight $e^{-k\phi}$ and
with transversality along a real hypersurface. Its two inputs from real
algebraic geometry are Auroux's lemma on images of polynomial maps
([GirouxPardon2017], Lemma 4.3) and Wongkew's bound on the volume of tubes
around real algebraic sets [Wongkew1993] ([GirouxPardon2017], Lemma 4.4),
whose proof uses Milnor's bound on the number of connected components of
a real algebraic set [Milnor1964].

All names below are in the namespace `SymplecticGeometry` unless written
with another one. Paths are under `SymplecticGeometry/`; Tau Ceti paths are
relative to `.lake/packages/TauCeti/TauCeti/`.

## Conventions

- **The manifold.** $\bar V$ is a complex manifold `M` modelled on a
  finite-dimensional complex space `E`, with
  `[TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]`,
  seen as a real manifold through Tau Ceti's
  `TauCeti.ComplexManifold.isManifold_real`, as in `Plurisubharmonic.lean`
  and `Dbar/Existence.lean`. The Stein structure is
  `φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯` with `IsSteinFunction E φ`, whose fields `isProperMap`
  and `bddBelow` say that φ exhausts `M`. A proper function on a
  Hausdorff manifold makes it σ-compact and so second countable; the files
  that call `Dbar/Existence.lean` derive `SecondCountableTopology M` and
  install the measurable structure and a Riemannian metric locally, so
  that the milestone asks for none of them.
- **The form and the metric.** $\omega_\phi$ is the library's
  `mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))`,
  that is $d(-d\phi\circ J)=2i\partial\bar\partial\phi$, as in the
  conventions of `DESIGN.md`; the metric is
  $g_\phi(v,w)=\omega_\phi(v,Jw)$, positive by
  `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.pos_eval₂`. Giroux–Pardon's
  form is $i\partial\bar\partial\phi$, half of this one, so their metric is
  half of $g_\phi$ and their constant $\eta$ is $\sqrt2$ times the plan's.
  The plan notes this; no entry in `ERRATA.md` is due.
- **The level.** $Y=\phi^{-1}(0)$, with $0$ a regular value:
  `TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0`. The field of complex
  tangencies is $\xi_x=\ker d\phi_x\cap\ker(d\phi_x\circ J_x)$, the largest
  complex subspace of $\ker d\phi_x$: $\ker\lambda_\phi=\ker(d\phi\circ J)$
  since $\lambda_\phi=-d\phi\circ J$.
- **The parameter $k$.** The plan and Giroux–Pardon take $k$ real, so the
  part does too: every $k$-dependent estimate is `∀ᶠ k : ℝ in Filter.atTop`
  or `∃ k₀, ∀ k ≥ k₀`, with powers `k ^ (-1 / 2 : ℝ)`. This is part 64's
  choice of writing the estimates through `Filter.atTop` with explicit
  powers, for a real parameter in place of its natural one. No line
  bundle is needed: the sections of $L^k$ with the metric
  $e^{-k\phi/2}|\cdot|$ are functions $f$, measured by $|f|e^{-k\phi/2}$,
  and on $Y$ the weight is $1$. On $\xi$, which lies in
  $\ker\partial\phi$, the Chern connection of that metric is $df$, so
  Giroux–Pardon's Theorem 3.2 for sections is the milestone for functions
  with no translation beyond this.
- **Constants.** "Only on $n$" is a quantifier order: `∀ n : ℕ, ∃ η > 0`,
  and then for every `E` of complex dimension `n` and every `M` and `φ`.
  Every lemma whose constant feeds $\eta$ states it this way, or on
  `EuclideanSpace ℂ σ` with a constant that depends on `Fintype.card σ`
  only; thresholds on $k$ may depend on `M` and `φ`, as in
  Giroux–Pardon §3.
- **Dimensions zero and one.** For $n=0$ the tangent spaces are zero, so no
  point is regular for a real function and $Y$ is empty; `f = 0` proves the
  milestone, and `Global.lean` treats this case first. For $n\ge1$ the
  local files work on `EuclideanSpace ℂ (Option τ)` with
  `Fintype.card τ = n - 1`: the coordinate `none` is the normal one, $z_1$
  of Giroux–Pardon, and the coordinates `some j` span $\xi$ at the centre.
  For $n=1$, `τ` is empty, $\xi=0$, and the local step perturbs by
  constants only.

## What exists, and what the part adds

- **Stein functions and their forms** (`Geometry/Manifold/Complex/Plurisubharmonic.lean`):
  `IsSteinFunction`, `IsSteinFunction.isKahler`, `IsSteinFunction.comp`
  (used for the weights $\phi+\lambda\circ\phi$ of `RungeApproximation.lean`),
  `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.pos_eval₂`.
- **Weighted $L^2$ theory.** `exists_mdifferentiableOn_lintegral_sub_le`
  (`Geometry/Manifold/Complex/Dbar/Existence.lean`): on an open `Ω` with
  compact closure cut out by a strictly plurisubharmonic `ρ`, a smooth
  `F₀` is approximated in $L^2(e^{-t\rho})$ by a function holomorphic on
  `Ω`, with the error bounded by $C/(t-A)$ times the weighted integral of
  $|\bar\partial F_0|^2$. Giroux–Pardon use the global version on all of
  $\bar V$ (their Proposition 2.5, with a modified exhausting function).
  The library's theorem is for relatively compact domains, so the part
  builds the peak functions on $\Omega=\{\phi<3\}$ and passes to all of
  $\bar V$ once, at the end, by a Runge approximation
  (`RungeApproximation.lean`), proved from the same theorem. This answers
  the first note of the review of #33647.
- **Pointwise bounds.** The one-ball step
  `DiffContOnCl.norm_sub_sq_le_and_norm_fderiv_sub_sq_le_of_setLIntegral_le`
  (`Analysis/Complex/WeightedMeanValue.lean`), for any weight bounded on
  the ball, gives value and derivative bounds at scale $k^{-1/2}$ in a
  chart. `IsCompact.exists_norm_sub_sq_le_and_norm_fderiv_comp_sub_sq_le_of_setLIntegral_le`
  (`Geometry/Manifold/Complex/WeightedPointwise.lean`) needs the weight to
  vanish on the set where it bounds, so it gives the bound at the centre
  of a peak function only; the Gaussian decay away from the centre uses
  the one-ball step.
- **Charts.** `IsIntegrable.exists_partialDiffeomorph_fderiv_gramInChart_eq_zero`
  (`Geometry/Manifold/Complex/KahlerCoordinates.lean`) gives holomorphic
  charts in which $g_\phi$ is constant to first order at a point, more
  than the $g_{\mathbb C^n}+O(|z|)$ that Giroux–Pardon ask for.
- **Riemannian distance.** Mathlib's `riemannianEDist`, with
  `Manifold.riemannianEDist_le_of_norm_mfderiv_le` and
  `PartialDiffeomorph.ofReal_norm_sub_le_mul_riemannianEDist`
  (`Geometry/Manifold/Riemannian/Distance.lean`), the two comparisons of a
  distance with a chart norm that part 64's `RescaledChart/Distance.lean`
  uses.
- **Part 64, the avoidance estimate** (`Analysis/Complex/Avoidance.lean`
  and its inputs). These apply as they are:
  `exists_mvPolynomial_norm_sub_eval_ofLp_le` (Taylor truncation of a map
  on polydiscs; for a holomorphic map its $\bar\partial$ hypothesis holds
  with $0$), `exists_finset_polydisc_cover` (a cover of a compact set by
  polydiscs), `exists_pos_forall_mul_div_log_pow_le` (absorbing constants
  into a power of $\log(1/\delta)$);
  `exists_mvPolynomial_ne_zero_eval_eq_zero`
  (`RingTheory/MvPolynomial/ImageHypersurface.lean`), which holds over any
  field, taken over `ℝ` with $2n-1$ variables and $2n$ polynomials;
  `MvPolynomial.exists_re_im_eval`
  (`Analysis/Complex/MvPolynomial/RealCoordinates.lean`), the real and
  imaginary parts of a complex polynomial as real polynomials of no larger
  degree. These do not apply: `exists_infDist_iUnion_image_ge` and the
  estimates after it are for images of complex $n$-space in complex
  $(n+1)$-space, of real codimension two, and their tube bound
  (`MeasureTheory/Measure/AlgebraicTube.lean`) is for complex
  hypersurfaces. Here the image of the real hypersurface
  $\{\operatorname{Re}z_1=0\}$ in $\mathbb C^n$ has real codimension one,
  and lies in a real algebraic hypersurface. The part adds Wongkew's real
  bound and the real avoidance estimate beside them; it does not
  generalize the complex ones, whose proof (averages of $\log|P|$ along
  complex lines) has no real analogue.
- **Part 64, local transversality** (`LocalTransversality.lean`).
  `transversalityMap` perturbs by all $n$ linear terms and pairs $f$ with
  its full Wirtinger derivative, and `exists_norm_le_max_ge_of_dbar_le`
  covers the whole ball. Giroux–Pardon perturb by $w_0+\sum_{j\ge2}w_jz_j$
  and bound $f$ with $df|_\xi$ on the real hypersurface only. Neither
  statement applies; `Local.lean` follows the same pattern with the map
  of Giroux–Pardon's (4.2).
- **Part 64, nets and colouring.** These apply as they are:
  `exists_forall_le_sum_of_coloring` (`Combinatorics/ColoringInduction.lean`,
  the induction over colours for any quantity), `exists_coloring_iteration_constants`
  (`AsymptoticallyHolomorphic/GlobalTransversality.lean`, the sequence of
  sizes $\delta_j$ and lower bounds $b_j$, a statement about real numbers
  only), `Finset.exists_coloring_le_of_card_le_mul_pow`
  (`Combinatorics/SimpleGraph/GreedyColoring.lean`),
  `Finset.exists_separated_forall_exists_lt` (`Combinatorics/SeparatedSet.lean`),
  Tau Ceti's `TauCeti.card_le_of_le_dist_of_subset_closedBall`
  (`Analysis/Normed/Module/CoveringNumber.lean`), and
  `Real.eventually_mul_rpow_neg_half_lt`
  (`Analysis/SpecialFunctions/Pow/Asymptotics.lean`). These do not:
  the theorems of `SeparatedNet.lean` and
  `exists_eventually_forall_le_of_coloring_of_rescaledEDist` are stated
  for `RescaledUnitaryCharts` of a compact symplectic manifold with a
  circle bundle, a natural power `k` and the distance
  $\sqrt{2\pi k}\,d$. `Net.lean` redoes their few steps for the compact
  level $Y$ inside a noncompact `M`, with the generic lemmas above.
- **Several variables.** Tau Ceti's
  `TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace`
  (`Analysis/Complex/UniformLimit.lean`): a locally uniform limit of
  holomorphic functions is holomorphic, used in charts for the Runge
  series.
- **Not in Tau Ceti, Mathlib or the library:** a bound on the number of
  connected components of a real algebraic set in terms of its degree
  (Tau Ceti's `Geometry/RealAlgebraic/` has cylindrical decompositions
  and finiteness of components, `TauCeti.IsSemialgebraic.finite_image_connectedComponentIn`,
  with no degree bound), volumes of tubes around real algebraic sets,
  Oka–Weil or Runge approximation on a Stein manifold (Tau Ceti's
  `Geometry/Manifold/Complex/Stein/` has none), and holomorphic peak
  functions for a weight $e^{-k\phi}$.

Refactors of part 64: none. Every statement of part 64 that the part uses
applies as it is; the others are replaced, not generalized, for the
reasons above.

## Files

### `Geometry/RealAlgebraic/ComponentCount.lean`

A bound on the number of bounded connected components of the zero set of a
real polynomial. For a finite type `ι`:

- `MvPolynomial.exists_ncard_compact_connectedComponents_zeroLocus_le`:
  there are `C` and `N`, depending on `Fintype.card ι` only, such that for
  every nonzero `Q : MvPolynomial ι ℝ` of total degree at most `D`, the
  connected components of `{x | MvPolynomial.eval x Q = 0}` that are
  compact number at most `C * (D + 1) ^ N`, as an `ncard` of a set of
  subsets of `ι → ℝ`.

Milnor's bound $D(2D-1)^{m-1}$ [Milnor1964] is the sharp form; the part
needs only some bound polynomial in $D$ for a fixed number of variables,
since $D$ will be a power of $\log(1/\delta)$. Milnor's route replaces
each compact component by a component of a nearby compact nonsingular
level of $Q^2$, and counts the critical points of a generic linear form
on it, which solve a polynomial system of degree at most $2D$. A Bézout
bound for such systems is in neither Mathlib nor Tau Ceti, so the issue
of this file first searches Tau Ceti's `Geometry/RealAlgebraic/` again
(its cylindrical decompositions with degrees tracked would also give a
bound of this form) and splits off the count it lacks. The statement
above is fixed either way. It
cites [Milnor1964].

### `MeasureTheory/Measure/RealAlgebraicTube.lean`

Wongkew's bound for real hypersurfaces. For a finite type `ι`:

- `MvPolynomial.exists_volume_thickening_realZeroLocus_inter_le`: there are
  `C` and `N`, depending on `Fintype.card ι` only, such that for every
  nonzero `Q : MvPolynomial ι ℝ` of total degree at most `D`, every
  `t > 0` and every `r > 0`, the part in `Metric.ball 0 r` of the
  `t`-thickening of the zero set of `Q` in `EuclideanSpace ℝ ι` has volume
  at most `C * (D + 1) ^ N * r ^ (card ι) * (t / r)`;
- `MvPolynomial.encard_setOf_isAffineHyperplane_subset_zeroLocus_le`, or
  its closest Mathlib form: for each coordinate, at most `D` values `c`
  make the hyperplane `x i = c` lie in the zero set, since then `X i - c`
  divides `Q`.

The proof is Giroux–Pardon's (Lemma 4.4) for a hypersurface, by induction
on `card ι`: cut space by the hyperplanes of a grid of step `t`, shifted
so that none lies in the zero set (the previous lemma, in place of their
appeal to Bertini's theorem); a point near the zero set is near its trace
on a grid hyperplane, a zero set of a nonzero polynomial in one variable
fewer, or in a cube whose interior meets the zero set while its boundary
does not. Such a cube holds a whole compact component, so
`ComponentCount.lean` bounds their number. It reads the volumes with
Mathlib's `EuclideanSpace.volume_ball` and
`MeasureTheory.measure_iUnion_fintype_le`, and the restriction of a
polynomial to a hyperplane by `MvPolynomial.eval₂Hom` of the affine
substitution, of no larger degree. It cites [Wongkew1993] and
[GirouxPardon2017], Lemma 4.4.

### `Analysis/Complex/HyperplaneAvoidance.lean`

The avoidance estimate along a real hyperplane. For `σ` finite and
`i₀ : σ`, write `H = {z | (z i₀).re = 0}` in `EuclideanSpace ℂ σ`.

- `exists_infDist_image_realHyperplane_ge`: for `1 < R` there are `c > 0`,
  `p : ℕ` and `δ₀ > 0`, depending on `Fintype.card σ` and `R` only, such
  that for `0 < δ < δ₀` every `F : EuclideanSpace ℂ σ → EuclideanSpace ℂ σ`
  with `DifferentiableOn ℂ F (ball 0 R)` and `‖F z‖ ≤ 1` there has a point
  `w` with `‖w‖ ≤ δ` and
  `c * δ / Real.log (1 / δ) ^ p ≤ infDist w (F '' (closedBall 0 1 ∩ H))`;
- `exists_norm_le_lt_infDist_image_realHyperplane_of_norm_le`: the same for
  `‖F‖ ≤ K` with any `K`, by dividing by `max K 1` and absorbing the factor
  with `exists_pos_forall_mul_div_log_pow_le`, as part 64's
  `exists_norm_le_lt_infDist_image_of_norm_le` does.

The proof follows Giroux–Pardon's proof of Proposition 4.1 and Auroux's
of his Proposition 2: cover `closedBall 0 1` by polydiscs
(`exists_finset_polydisc_cover`), replace `F` by its Taylor polynomials of
degree $d\approx\log(1/\delta)$ on each (`exists_mvPolynomial_norm_sub_eval_ofLp_le`),
read their restriction to `H` as a real polynomial map of $2n-1$ real
variables to $\mathbb R^{2n}$ (`MvPolynomial.exists_re_im_eval` and the
substitution of $0$ for the real part of `z i₀`), put its image in a real
hypersurface of degree polynomial in $d$
(`exists_mvPolynomial_ne_zero_eval_eq_zero` over `ℝ`), and compare the
volume of the union of the tubes (`RealAlgebraicTube.lean`) with that of
`ball 0 δ`. It cites [GirouxPardon2017], §4, and [Auroux2000],
Proposition 2.

### `Geometry/Manifold/Complex/Transversality/Local.lean`

Giroux–Pardon's Proposition 4.1. On `EuclideanSpace ℂ (Option τ)`, with the
normal coordinate `none`, the hyperplane `{z | (z none).re = 0}` and its
complex tangencies `{v | v none = 0}`:

- `hyperplaneTransversalityMap f z : EuclideanSpace ℂ (Option τ)`, with
  `hyperplaneTransversalityMap_none` and `hyperplaneTransversalityMap_some`:
  the map $F$ of Giroux–Pardon's (4.2),
  $F(z)=\big(-(f-\sum_jz_j\partial_jf),\,-\partial_jf\big)$, $j$ over the
  coordinates `some j`;
- `differentiableOn_hyperplaneTransversalityMap` and
  `norm_hyperplaneTransversalityMap_le`: $F$ is holomorphic where `f` is,
  and bounded by a constant times the $C^1$ bound of `f`, with Cauchy's
  estimate (Mathlib's `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`
  on complex lines) for $\partial_jf$ on a smaller ball;
- `max_norm_le_norm_sub_hyperplaneTransversalityMap`: for
  $f_w=f+w_{\mathrm{none}}+\sum_jw_jz_j$, the quantity
  $\max(|f_w(z)|,\|(\partial_jf_w(z))_j\|)$ is at least $|w-F(z)|$ divided by
  a constant of `Fintype.card τ` and the radius;
- `exists_norm_le_forall_le_max_of_differentiableOn`: for `1 < R` and a
  bound `A`, there are `p`, `c > 0` and `δ₀ > 0`, depending on `card τ`,
  `R` and `A` only, such that for `0 < δ < δ₀` every `f` holomorphic on
  `ball 0 R` with `‖f‖ ≤ A` there has `w` with `‖w‖ ≤ δ` and
  `c * δ / log (1 / δ) ^ p ≤ max ‖f_w z‖ ‖(∂_j f_w z)_j‖` for every `z` in
  `closedBall 0 1` with `(z none).re = 0`.

It cites [GirouxPardon2017], Proposition 4.1.

### `Geometry/Manifold/Complex/Transversality/Basic.lean`

The quantity of the milestone. For `φ` as in *Conventions* and `x : M`:

- `levelTangency φ x : Submodule ℂ E`: the $v$ with
  `mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x v = 0` and
  `mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x (Complex.I • v) = 0`, the tangent space of
  `M` at `x` being `E`; `mem_levelTangency_iff`; at a regular point it has
  complex codimension one (`finrank_levelTangency_add_one`), and
  `levelTangency_eq_top_of_mfderiv_eq_zero` at a critical point;
- `levelCovectorNorm φ x ℓ : ℝ`, for `ℓ : E →L[ℝ] ℂ`: the supremum of
  `‖ℓ v‖` over `v ∈ levelTangency φ x` with $\omega_\phi(v,Jv)\le1$, as an
  `sSup`; `levelCovectorNorm_def`, `norm_apply_le_levelCovectorNorm`,
  `lt_levelCovectorNorm_iff` (it exceeds `a ≥ 0` iff some such `v` has
  `a < ‖ℓ v‖`; the set contains `0`, and is bounded since $g_\phi$ is
  positive at `x`), `levelCovectorNorm_nonneg`, `levelCovectorNorm_add_le`,
  `levelCovectorNorm_smul`, and `levelCovectorNorm_le_of_forall` (a bound
  checked on vectors).

The norm is the operator norm of $\ell|_{\xi_x}$ for $g_\phi$, written
without a Riemannian structure on `M`, so that the milestone asks for none.

### `Geometry/Manifold/Complex/Transversality/Chart.lean`

Giroux–Pardon's coordinates at points of a compact set. For `φ` a Stein
function and `K ⊆ M` compact, with $n\ge1$ and `Fintype.card τ = n - 1`:

- `IsSteinFunction.exists_chart_family`: there are `r₁ > 0`, a constant
  `C`, and for each `p ∈ K` a holomorphic chart `ψ p` from `ball 0 r₁` in
  `EuclideanSpace ℂ (Option τ)` to `M` (a `PartialDiffeomorph` whose
  derivative is complex linear) with `ψ p 0 = p`, and a function `u p`
  holomorphic on its image, such that, uniformly in `p ∈ K`:
  $\psi_p^*g_\phi=g_{\mathbb C^n}+O(|z|)$; if `φ p = 0`,
  $\phi\circ\psi_p=a\operatorname{Re}z_{\mathrm{none}}+O(|z|^2)$ with
  $a=|d\phi(p)|>0$, and $d\psi_p(0)$ sends `{v | v none = 0}` onto
  `levelTangency φ p`; and
  $\phi-c_1|z|^2\le\operatorname{Re}u_p\le\phi-c_2|z|^2$ on the image,
  read in $\psi_p$, for universal $0<c_2<c_1$ (Giroux–Pardon have
  $\frac34$ and $\frac14$ of their squared distance; the factor between
  their metric and $g_\phi$ only rescales these).
- `exists_holomorphic_re_sub_le`: the local form of Giroux–Pardon's
  Lemma 2.6 in one chart: for a smooth strictly plurisubharmonic germ at
  `0` of `EuclideanSpace ℂ (Option τ)` whose Levi form at `0` is the
  identity, and `ε > 0`, the real part of the holomorphic part of its
  2-jet (constant, linear and $z_iz_j$ terms) differs from $\phi$ minus its
  Hermitian quadratic part by at most `ε |z|²` near `0`.

The charts are affine normalizations of finitely many fixed holomorphic
charts covering `K`, which makes the constants uniform; the osculating
charts of `KahlerCoordinates.lean` are not needed for first-order
agreement. The file states the data as the conclusion of one existence
theorem, not as a structure, unless the building issue finds that the
three later files repeat more than a few fields; a structure then needs
no entry here. It cites [GirouxPardon2017], Lemma 2.6 and the start of
§3.

### `Geometry/Manifold/Complex/RungeApproximation.lean`

Runge approximation on a Stein manifold, from the weighted $L^2$ theory.

- `IsSteinFunction.exists_mdifferentiableOn_norm_sub_lt_of_lt`: for
  `c < c₁ < c₂`, `H` holomorphic on `{x | φ x < c₁}` and `ε > 0`, some
  function holomorphic on `{x | φ x < c₂}` is within `ε` of `H` on
  `{x | φ x ≤ c}`;
- `IsSteinFunction.exists_mdifferentiable_norm_sub_lt`: for `c < c₁`, `H`
  holomorphic on `{x | φ x < c₁}` and `ε > 0`, some `f` with
  `MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f` is within `ε` of `H` on
  `{x | φ x ≤ c}`;
- `IsCompact.exists_levelCovectorNorm_mfderiv_le` or a chart form of it:
  Cauchy's estimate on a compact set, a bound by `C * ε` on the derivative
  along $\xi$ of a function holomorphic and bounded by `ε` on an open
  neighbourhood, `C` depending on the two sets.

The first is Hörmander's argument ([Hormander1990], the proof of
Theorem 4.3.2, adapted to the manifold): cut `H` off near
`{φ ≤ c + κ}`, and apply `exists_mdifferentiableOn_lintegral_sub_le` on
`Ω = {φ < c₂}` with the weight `t (φ + λ ∘ φ)`, for a convex
nondecreasing `λ` that vanishes up to `c + κ` and is positive on the
support of $\bar\partial$ of the cut-off (strictly plurisubharmonic by
`IsSteinFunction.comp`); as `t → ∞` the $L^2$ error on `{φ < c + κ}` tends
to `0`, and the one-ball mean value bound turns it into a uniform one on
`{φ ≤ c}`. The second sums corrections on `{φ < c₁ + m}` with errors
`ε / 2 ^ (m + 1)`, and the limit is holomorphic by Tau Ceti's
`TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace` in
charts. *Stein Lefschetz fibrations*' `Stein/OfSteinFunction.lean`, which
also needs global holomorphic functions from the $L^2$ theory, can use
this file. It cites [Hormander1990], §4.3 and §5.2.

### `Geometry/Manifold/Complex/Transversality/PeakFunction.lean`

Giroux–Pardon's Lemma 3.1, for functions holomorphic on
`Ω = {x | φ x < 3}`. With `K = {φ ≤ 1}`, the charts of `Chart.lean`, the
distance $d_k=\sqrt k\,d$ of `Net.lean` and the rescaled charts
$\psi_{p,k}(z)=\psi_p(k^{-1/2}z)$, there are `ε > 0` and, for all large real
`k` and every `p ∈ Y`, functions $\tilde\sigma_p$ and $\tilde\sigma_{p,j}$,
$j$ in `τ`, holomorphic on `Ω`, with:

- `IsSteinFunction.exists_holomorphicPeak` (the name avoids part 64's
  `peakFunction`, as the second note of the review of #33647 asks):
  $|\tilde\sigma(q)|e^{-k\phi(q)/2}\le e^{-c\,d_k(q,p)^2}+e^{-\varepsilon k}$
  on `{φ ≤ 1}`, the same for each $\tilde\sigma_{p,j}$, and on the ball of
  radius 2 of $\psi_{p,k}$, $|\tilde\sigma-e^{ku_p/2}|$ and
  $|\tilde\sigma_{p,j}-e^{ku_p/2}z_j|$ at most $e^{-\varepsilon k}e^{k\phi/2}$,
  together with the same bounds for their derivatives along $\xi$, at most
  a constant of `n` times these.

`ε` and the threshold on `k` depend on `M` and `φ`; the constant $c>0$
(Giroux–Pardon's $1/9$) and those of the derivative bounds do not. The proof is Giroux–Pardon's:
$F_0=\chi e^{ku_p/2}$ (and $\chi e^{ku_p/2}z_j$) for a cut-off $\chi$,
`exists_mdifferentiableOn_lintegral_sub_le` on `Ω` with `ρ = φ` and
`t = k`, which bounds the $L^2$ error by $e^{-\varepsilon k}$ since
$\bar\partial F_0$ lives where $\operatorname{Re}u_p\le\phi-c$; and the
one-ball step of `WeightedMeanValue.lean` on balls of radius $k^{-1/2}$,
where the weight $k\phi$ varies by a bounded amount. It cites
[GirouxPardon2017], Lemma 3.1.

### `Geometry/Manifold/Complex/Transversality/Net.lean`

Separated nets of the compact level at scale $k^{-1/2}$. With a metric on
`M` whose inner product is $g_\phi$ (hypothesis `hg`, as part 64 writes
it) and $d_k=\sqrt k\cdot$`riemannianEDist`:

- `exists_separated_net_level`: for all large real `k` there is a finite
  `S ⊆ Y` whose distinct points are at $d_k\ge1$ and which meets every
  $d_k$-ball of radius $1$ about a point of `Y`
  (`Finset.exists_separated_forall_exists_lt`, once finiteness is known
  from the count below);
- `card_filter_le_of_separated_level`: a universal `C(n)` such that, for
  all large `k`, every such `S` has at most $C(n)(1+r)^{2n}$ points in any
  $d_k$-ball of radius `r` about a point of `{φ ≤ 1}`, for $r\le r_1\sqrt k$,
  and a number of points in all bounded by a power of `k`, from the charts of `Chart.lean`,
  the two distance comparisons of `Geometry/Manifold/Riemannian/Distance.lean`
  and `TauCeti.card_le_of_le_dist_of_subset_closedBall`;
- `sum_exp_neg_sq_le_of_separated_level`: the Gaussian sums
  $\sum_{p\in S}e^{-c\,d_k(q,p)^2}$ and their shifted forms are at most a
  constant of `n` for every `q` in `{φ ≤ 1}`;
- `exists_coloring_of_separated_level`: for `R ≥ 1`, a colouring of `S` by
  at most $C(n)R^{2n}$ colours with points of one colour at $d_k\ge R$, by
  `Finset.exists_coloring_le_of_card_le_mul_pow`.

It cites [GirouxPardon2017], Theorem 3.2, Part I, and [Auroux2002].

### `Geometry/Manifold/Complex/Transversality/Global.lean`

Giroux–Pardon's Theorem 3.2 and the milestone.

- `exists_mdifferentiableOn_lowerBound_level`: for all large real `k`
  there is `H` holomorphic on `Ω = {φ < 3}` with
  $|H|\le\frac12e^{k\phi/2}$ on `{φ ≤ 1}` and
  $2\eta<|H(p)|+k^{-1/2}$`levelCovectorNorm φ p (mfderiv … H p)` on `Y`,
  $\eta$ depending on `n` only. The proof is Giroux–Pardon's Part II:
  $H=\sum_{p\in S}\big(w_{p,0}\tilde\sigma_p+\sum_jw_{p,j}\tilde\sigma_{p,j}\big)$,
  coefficients chosen colour by colour with
  `exists_forall_le_sum_of_coloring`, each colour by `Local.lean` read in
  the rescaled charts, the sizes and bounds by
  `exists_coloring_iteration_constants`, the interference between centres
  of one colour by `sum_exp_neg_sq_le_of_separated_level`, and the factor
  $\frac12$ by scaling;
- the milestone:

```lean
theorem exists_mdifferentiable_lt_norm_add_levelCovectorNorm (n : ℕ) :
    ∃ η > 0, ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E], Module.finrank ℂ E = n →
      ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
        [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
        IsSteinFunction E φ → TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0 →
        ∃ k₀ : ℝ, ∀ k ≥ k₀, ∃ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f ∧
          (∀ x, φ x ≤ 1 → ‖f x‖ ≤ Real.exp (k * φ x / 2)) ∧
          ∀ x, φ x = 0 → η < ‖f x‖ +
            k ^ (-1 / 2 : ℝ) * levelCovectorNorm φ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x)
```

  written with the instance `TauCeti.ComplexManifold.isManifold_real` that
  `Plurisubharmonic.lean` uses. Its docstring ends with the line
  "Milestone: *Quantitatively transverse holomorphic functions on Stein
  manifolds* (`5RWTG`, `PRC31@1`)." The proof treats $n=0$ first, then
  takes `H` from the previous theorem and `f` from
  `IsSteinFunction.exists_mdifferentiable_norm_sub_lt` with $c=1$, $c_1=3$
  and $\varepsilon$ at most $\frac12e^{k\min\phi/2}$ and less than
  $\eta/(1+C)$, for the constant $C$ of the Cauchy estimate of
  `RungeApproximation.lean` on `Y`; then, for $k\ge1$,
  $|f-H|+k^{-1/2}$`levelCovectorNorm` of $d(f-H)$ is less than $\eta$ on
  `Y`, and $|f|\le e^{k\phi/2}$ on `{φ ≤ 1}`.

It cites [GirouxPardon2017], Theorems 1.7 and 3.2, [Donaldson1996] and
[Auroux2002].

## What the part uses

- From Mathlib: `riemannianEDist`, `MDifferentiable`, `mfderiv`,
  `MvPolynomial`, `EuclideanSpace.volume_ball`, `Metric.infDist`,
  `Metric.thickening`, Cauchy's estimates in one variable.
- From Tau Ceti: `TauCeti.IsRegularValue`,
  `TauCeti.IsManifoldStrictlyPlurisubharmonicAt` and `pos_eval₂`,
  `TauCeti.ComplexManifold.isManifold_real`,
  `TauCeti.card_le_of_le_dist_of_subset_closedBall`,
  `TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace`,
  and its real algebraic tools where `ComponentCount.lean` needs them.
- From the library: the merged files named under *What exists*, of
  *Stein and Weinstein structures* (`Plurisubharmonic.lean`, `Dbar/`,
  `WeightedPointwise.lean`, `WeightedMeanValue.lean`,
  `KahlerCoordinates.lean`) and of *Asymptotically holomorphic sections*
  (`Avoidance.lean`, `ImageHypersurface.lean`, `RealCoordinates.lean`,
  `ColoringInduction.lean`, `GreedyColoring.lean`, `SeparatedSet.lean`,
  `GlobalTransversality.lean` for `exists_coloring_iteration_constants`),
  and `Geometry/Manifold/Riemannian/Distance.lean`.

## Differences from the source

Giroux–Pardon's Theorem 1.7 does not ask that $0$ be a regular value of
$\phi$; the plan's statement does, and so does the milestone. Their proof
uses it: the coordinates of §3 at a point of $Y$ put $\phi$ in the form
$a\operatorname{Re}z_1+O(|z|^2)$ with $a=|d\phi|$, and Proposition 4.1 is
applied along $\operatorname{Re}z_1=0$. `ERRATA.md` records this as a
`difference`. Everything else of the theorem, real $k$, $\eta$ depending on
$n$ only and $f$ holomorphic on all of $\bar V$, the milestone has.

## Issues

In order; each waits only for those it names. The sizes are estimates.

1. **`Geometry/RealAlgebraic/ComponentCount.lean`**: the count of compact
   components. Waits for nothing. The largest piece; split it if its
   route needs a Bézout-type count of its own.
2. **`MeasureTheory/Measure/RealAlgebraicTube.lean`**: Wongkew's bound
   for hypersurfaces. Waits for issue 1.
3. **`Analysis/Complex/HyperplaneAvoidance.lean`**: the avoidance estimate
   along a real hyperplane. Waits for issue 2.
4. **`Geometry/Manifold/Complex/Transversality/Local.lean`**:
   Giroux–Pardon's Proposition 4.1. Waits for issue 3.
5. **`Geometry/Manifold/Complex/Transversality/Basic.lean`**: the level
   tangencies and `levelCovectorNorm`. Waits for nothing.
6. **`Geometry/Manifold/Complex/Transversality/Chart.lean`**: the
   coordinates and Lemma 2.6. Waits for issue 5.
7. **`Geometry/Manifold/Complex/RungeApproximation.lean`**: Runge
   approximation and Cauchy's estimate along $\xi$. Waits for issue 5.
8. **`Geometry/Manifold/Complex/Transversality/Net.lean`**: nets,
   counts and colourings of the level. Waits for issue 6.
9. **`Geometry/Manifold/Complex/Transversality/PeakFunction.lean`**: the
   holomorphic peak functions. Waits for issue 6.
10. **`Geometry/Manifold/Complex/Transversality/Global.lean`**: Theorem 3.2
    on `Ω` and the milestone. Waits for issues 4, 7, 8 and 9.
