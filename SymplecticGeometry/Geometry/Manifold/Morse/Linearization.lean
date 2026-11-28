/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Geometry.Manifold.Morse.Index
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.VectorField.Regularity
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.LocalCoordinates
import SymplecticGeometry.Analysis.Calculus.FDeriv.SecondOrder
import SymplecticGeometry.Analysis.Normed.Operator.Functional
import SymplecticGeometry.Topology.Algebra.Module.BilinearForm
import TauCeti.Analysis.Calculus.Morse.Index
import TauCeti.Analysis.ODE.ExponentialDichotomy
import SymplecticGeometry.Analysis.ODE.LyapunovBilinForm
import SymplecticGeometry.Analysis.InnerProductSpace.Ellipsoid
import TauCeti.Analysis.Calculus.Bilinear

/-!
# The linearization of a gradient-like field at a critical point

Let `X` satisfy the gradient-like inequality for `f` near a critical point `p` of `f`, on a
manifold modelled on a finite-dimensional real space `E`, and let `X` be differentiable at `p`.
In the chart at `p`, write `B` for the second derivative of `f` and `A` for the linearization of
`X` at its zero `p` (Tau Ceti's `TauCeti.sectionLinearization`). Taken at second order at `p`,
the inequality bounds `‖A v‖ ^ 2 + ‖B v‖ ^ 2` by a multiple of `B v (A v)`. At a nondegenerate
critical point, where `B` is invertible, this makes `v ↦ B v (A v)` positive definite: the
Hessian is then a Lyapunov form for `A`. It follows that `A` is hyperbolic, and that its stable
subspace has dimension the Morse index of `f` at `p`.

Conversely, a field `X` that vanishes at a critical point `p` is gradient-like near `p` as soon as
`c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0`, with `B` and `A` as above. In particular a field that
reads in the chart as a linear field `z ↦ A (z - φ p)` is gradient-like near `p`, both for `f` and
for its quadratic model `a + B (z - φ p) (z - φ p) / 2`.

Nothing here uses a symplectic or Weinstein structure; the index bound for a Weinstein structure
and the analysis of its stable discs build on these results.

## Main results

* `TauCeti.exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv`: at any critical point `p` of a
  function `f` that is `C²` in the chart, if `X` is differentiable at `p` and satisfies the
  gradient-like inequality near `p`, there is `c > 0` with
  `c * (‖A v‖ ^ 2 + ‖B v‖ ^ 2) ≤ B v (A v)` for every `v`.
* `TauCeti.exists_pos_mul_norm_sq_add_sq_le_of_fderiv_fderiv_apply_eq_zero`: at such a point, if
  `f` is `C⁴` and `X` is `C³`, and `B e = 0`, the inequality read along the parabolas
  `t ↦ t • e + t ^ 2 • w` at order `t ^ 4`, in the same form
  `c * (‖β‖ ^ 2 + ‖α‖ ^ 2) ≤ α β`.
* `TauCeti.IsGradientLike.exists_pos_mul_norm_sq_le_hessian`: for `X` gradient-like and `p`
  nondegenerate, there is `c > 0` with `c * ‖v‖ ^ 2 ≤ H v (A v)` for every `v`, where `H` is the
  bilinear form of the Hessian in the chart.
* `TauCeti.IsGradientLike.exists_pos_mul_norm_sq_le_fderiv_fderiv`: the same bound for the second
  derivative `B`.
* `TauCeti.IsGradientLike.exists_projection_exponential_bounds`: the flow of `A` has an
  exponential dichotomy.
* `TauCeti.IsGradientLike.finrank_stableSubspace_eq_manifoldMorseIndex` and
  `TauCeti.IsGradientLike.finrank_range_eq_manifoldMorseIndex`: the stable subspace of `A`, which
  is the range of the projection of any such dichotomy, has dimension the Morse index of `f` at
  `p`.
* `TauCeti.IsGradientLike.exists_continuousLinearEquiv_stableSubspace`: at a critical point of
  index `m`, a continuous linear equivalence `L` from `EuclideanSpace ℝ (Fin m)` onto the stable
  subspace of `A` with `-B (L u) (L u) = ‖u‖ ^ 2`.
* `TauCeti.isGradientLikeAt_of_hasFDerivAt_of_le_apply`, on a normed space, and
  `TauCeti.isGradientLikeAt_of_hasFDerivAt_mpullback_of_le_apply`, in the chart at `p` of a
  manifold: if the field vanishes at the critical point `p` and `c * ‖v‖ ^ 2 ≤ B v (A v)` for some
  `c > 0`, the field is gradient-like near `p`.
* `TauCeti.isGradientLikeAt_apply_sub_of_le_apply` and
  `TauCeti.isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub`: the case of a linear field
  `z ↦ A (z - p)`, on a normed space and read in the chart.
* `TauCeti.isGradientLikeAt_add_apply_sub_apply_sub_div_two` and
  `TauCeti.isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq`: the same
  linear field is gradient-like for the quadratic model `a + B (z - p) (z - p) / 2` of a symmetric
  `B`.

In the statements at a nondegenerate critical point, `A : E →L[ℝ] E` comes with a hypothesis
`A = sectionLinearization …`, since the linearization itself is a map between tangent spaces,
which carry no norm.

## Implementation notes

The gradient-like inequality in the chart at `p`,
`TauCeti.IsGradientLikeAt.exists_mul_le_fderiv_comp_symm`, gives near `p` an inequality
`κ * (‖X u‖ ^ 2 + (df_u e) ^ 2) ≤ df_u (X u)` in the chart, with `κ > 0` independent of `e` for
`‖e‖ ≤ 1`. It passes to second order by
`HasFDerivAt.mul_norm_sq_add_sq_apply_le_apply_apply_of_eventually`, and the supremum over such
`e` gives the bound with the norm of `B v`
(`ContinuousLinearMap.mul_norm_sq_add_opNorm_sq_le_of_forall_norm_le_one`). Nondegeneracy is not
needed for this; at a nondegenerate critical point, the invertibility of the Hessian then bounds
`‖v‖` by `‖B v‖`.

With `B` a symmetric bilinear Lyapunov form for `A`, the dichotomy and the index come from
`ContinuousLinearMap.exists_projection_exponential_bounds_of_le_apply` and
`ContinuousLinearMap.sigNeg_toQuadraticMap_eq_finrank_stableSubspace`, which transfer Tau Ceti's
inertia theorem to bilinear forms on a normed space. The Euclidean coordinate on the stable
subspace is `QuadraticMap.PosDef.exists_continuousLinearEquiv_euclideanSpace` applied to `-B`,
which is positive definite there by `ContinuousLinearMap.apply_self_neg_of_mem_stableSubspace`.

The converse is a first-order Taylor estimate of the derivative of `f` and of the field at `p`,
`HasFDerivAt.exists_pos_eventually_mul_norm_sq_add_norm_sq_le_apply`, after which
`TauCeti.isGradientLikeAt_of_eventually_mul_le` and
`TauCeti.isGradientLikeAt_of_mul_le_fderiv_comp_symm` turn the inequality of the normed space or
of the chart into the gradient-like condition. The derivative of the quadratic model comes from
Tau Ceti's `ContinuousLinearMap.hasFDerivAt_apply_self`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23 (a), whose proof uses the second-order inequality at a critical point that
  need not be nondegenerate; Lemma 9.9, for the splitting of the linearization and the sign of
  the Hessian on its parts; Proposition 12.12, whose proof replaces a field near a
  nondegenerate critical point by its linearization, for the converse
-/

public section

open Bundle Filter Module NormedSpace Set TauCeti.Manifold
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- The gradient-like inequality near `p` in the chart at `p`, read against a vector `e` of the
chart with `‖e‖ ≤ 1`: with `Y` the field in the chart and a constant `κ > 0` that does not depend
on `e`, `κ * (‖Y u‖ ^ 2 + (df_u e) ^ 2) ≤ df_u (Y u)` near the image of `p`. -/
private theorem IsGradientLikeAt.exists_pos_eventually_mul_norm_sq_add_sq_le {p : M}
    (hX : IsGradientLikeAt f X p) {Y : E → E}
    (hY : Y = VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X) :
    ∃ κ > 0, ∀ e : E, ‖e‖ ≤ 1 → ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℝ, E) p p),
      κ * (‖Y u‖ ^ 2 + fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) u e ^ 2) ≤
        fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) u (Y u) := by
  obtain ⟨r₀, hr₀, c, hc, hball, h⟩ := hX.exists_mul_le_fderiv_comp_symm
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) p) (mem_chart_source E p)
  refine ⟨c, hc, fun e he ↦ ?_⟩
  set φ := extChartAt 𝓘(ℝ, E) p
  have hφ : (φ : M → E) = chartAt E p := by simp [φ]
  have hφs : (φ.symm : E → M) = (chartAt E p).symm := by simp [φ]
  have hball' : Metric.ball (φ p) r₀ ∈ 𝓝 (φ p) := Metric.ball_mem_nhds _ hr₀
  filter_upwards [hball'] with u hu
  rw [hφ] at hu
  have hu' : u ∈ φ.target := by simpa [φ] using hball hu
  -- The field in the chart is the image of `X (φ.symm u)` by the differential of the chart.
  have hXY : Y u = mvfderiv 𝓘(ℝ, E) φ (φ.symm u) (X (φ.symm u)) := by
    have h : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm X (φ (φ.symm u)) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm u) (X (φ.symm u)) :=
      VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv X (φ.map_target hu') (by simp)
    rw [φ.right_inv hu'] at h
    rw [hY, mvfderiv_apply_eq_mfderiv_apply]
    -- The two sides are stated in `E` and in the tangent space at `u`, which is `E`.
    exact h
  have hu := h u hu
  rw [← hφ, ← hφs, ← hXY] at hu
  have hDe : fderiv ℝ (f ∘ φ.symm) u e ^ 2 ≤ ‖fderiv ℝ (f ∘ φ.symm) u‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  exact le_trans (by gcongr) hu

/-- **The gradient-like inequality at second order.** Let `X` be gradient-like for `f` near a
critical point `p` of `f` (`TauCeti.IsGradientLikeAt`). Let `f` be `C²` in the chart
at `p`, with second derivative `B` there, and let `X` be differentiable at `p`, with linearization
`A`. Then there is `c' > 0` with `c' * (‖A v‖ ^ 2 + ‖B v‖ ^ 2) ≤ B v (A v)` for every `v`. -/
theorem exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv {p : M}
    (hX : IsGradientLikeAt f X p) (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p p))
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) :
    ∃ c > 0, ∀ v : E, c * (‖A v‖ ^ 2 +
      ‖fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) v‖ ^ 2) ≤
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) v (A v) := by
  -- At the critical point `p`, the inequality forces `X p = 0`.
  have hX₀ : X p = 0 := hX.eq_zero_iff.2 hp
  set φ := extChartAt 𝓘(ℝ, E) p
  set Y : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm X
  set B := fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ p)
  obtain ⟨κ, hκ, hev⟩ :=
    hX.exists_pos_eventually_mul_norm_sq_add_sq_le (Y := Y) rfl
  have hB : HasFDerivAt (fderiv ℝ (f ∘ φ.symm)) B (φ p) := hf.hasFDerivAt_fderiv le_rfl
  have hD₀ : fderiv ℝ (f ∘ φ.symm) (φ p) = 0 :=
    fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints hp
  have hY : HasFDerivAt Y A (φ p) := hA ▸ hXp.hasFDerivAt_mpullback_extChartAt_symm
  have hY₀ : Y (φ p) = 0 := (VectorField.mpullback_extChartAt_symm_self X p).trans hX₀
  -- The inequality at second order, for each `e` with `‖e‖ ≤ 1`.
  have hBe (v e : E) (he : ‖e‖ ≤ 1) : κ * (‖A v‖ ^ 2 + B v e ^ 2) ≤ B v (A v) :=
    hB.mul_norm_sq_add_sq_apply_le_apply_apply_of_eventually hD₀ hY hY₀ (hev e he) v
  exact ⟨κ, hκ, fun v ↦ (B v).mul_norm_sq_add_opNorm_sq_le_of_forall_norm_le_one (hBe v)⟩

/-- **The gradient-like inequality at fourth order, along the kernel of the Hessian.** Let `X` be
gradient-like for `f` near a critical point `p` of `f` (`TauCeti.IsGradientLikeAt`), let `f` be
`C⁴` in the chart at `p`, with derivatives `B = D²F` and `D³F` there, and let `X` be `C³` at `p`,
with `Y` its expression in the chart. Let `B e = 0`. Then there is `c > 0` such that, for every
`w`, with `α = B w + D³F e e / 2` and `β = DY w + D²Y e e / 2`,
`c * (‖β‖ ^ 2 + ‖α‖ ^ 2) ≤ α β`. This is the inequality read along the parabolas
`t ↦ t • e + t ^ 2 • w` of the chart, at order `t ^ 4`. -/
theorem exists_pos_mul_norm_sq_add_sq_le_of_fderiv_fderiv_apply_eq_zero {p : M}
    (hX : IsGradientLikeAt f X p) (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (hf : ContDiffAt ℝ 4 (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p p))
    (hXp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 3
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p) {e : E}
    (he : fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) e = 0) :
    ∃ c > 0, ∀ w : E,
      c * (‖fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X)
            (extChartAt 𝓘(ℝ, E) p p) w + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ
            (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X))
            (extChartAt 𝓘(ℝ, E) p p) e e‖ ^ 2 +
        ‖fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) w +
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)))
            (extChartAt 𝓘(ℝ, E) p p) e e‖ ^ 2) ≤
      (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) w +
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)))
            (extChartAt 𝓘(ℝ, E) p p) e e)
        (fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X)
            (extChartAt 𝓘(ℝ, E) p p) w + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ
            (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X))
            (extChartAt 𝓘(ℝ, E) p p) e e) := by
  have hX₀ : X p = 0 := hX.eq_zero_iff.2 hp
  set φ := extChartAt 𝓘(ℝ, E) p
  set Y : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm X
  obtain ⟨κ, hκ, hev⟩ :=
    hX.exists_pos_eventually_mul_norm_sq_add_sq_le (Y := Y) rfl
  have hXd := hXp.mdifferentiableAt (by norm_num)
  have hY : ContDiffAt ℝ 3 Y (φ p) := hXp.contDiffAt_mpullback_extChartAt_symm
  have hY₀ : Y (φ p) = 0 := (VectorField.mpullback_extChartAt_symm_self X p).trans hX₀
  have hD₀ : fderiv ℝ (f ∘ φ.symm) (φ p) = 0 :=
    fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints hp
  -- The linearization of `X` vanishes on `e`: at second order, it has the kernel of `B`.
  have hYe : fderiv ℝ Y (φ p) e = 0 := by
    set A : E →L[ℝ] E := sectionLinearization (F := E) 𝓘(ℝ, E) id X p
    obtain ⟨c₂, hc₂, h₂⟩ := exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv hX hp
      (hf.of_le (by norm_num)) hXd (A := A) rfl
    have hA : HasFDerivAt Y A (φ p) := hXd.hasFDerivAt_mpullback_extChartAt_symm
    rw [hA.fderiv]
    exact (ContinuousLinearMap.ker_eq_ker_of_mul_norm_sq_add_norm_sq_le hc₂ h₂).le he
  exact ⟨κ, hκ, fun w ↦
    ContinuousLinearMap.mul_norm_sq_add_opNorm_sq_le_of_forall_norm_le_one fun e' he' ↦
      (hf.fderiv_right (m := 3) (by norm_num))
        |>.mul_norm_sq_add_sq_le_of_eventually_of_fderiv_apply_eq_zero
        hD₀ he hY hY₀ hYe (hev e' he') w⟩

/-- **The gradient-like inequality at second order.** Let `X` be gradient-like for `f`, let `p` be
a nondegenerate critical point of `f`, and let `X` be differentiable at `p`. Write `H` for the
bilinear form of the Hessian of `f` read in the chart at `p`, and `A` for the linearization of `X`
at `p`. Then there is `c > 0` with `c * ‖v‖ ^ 2 ≤ H v (A v)` for every `v`. -/
theorem IsGradientLike.exists_pos_mul_norm_sq_le_hessian (hX : IsGradientLike f X) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤
      QuadraticMap.associated (hessianQuadraticForm (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (extChartAt 𝓘(ℝ, E) p p)) v (sectionLinearization (F := E) 𝓘(ℝ, E) id X p v) := by
  have hp' := (isManifoldNondegenerateCriticalPoint_iff _).1 hp
  set φ := extChartAt 𝓘(ℝ, E) p
  set B := fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ p)
  obtain ⟨κ, hκ, hκB⟩ := exists_pos_mul_norm_sq_add_norm_sq_le_fderiv_fderiv
    (hX.isGradientLikeAt p) hp.mem_criticalPoints hp'.contDiffAt hXp rfl
  obtain ⟨L, hL⟩ := hp'.isInvertible
  replace hL : (L : E →L[ℝ] E →L[ℝ] ℝ) = B := hL
  set C := ‖(L.symm : (E →L[ℝ] ℝ) →L[ℝ] E)‖
  refine ⟨κ / (C + 1) ^ 2, by positivity, fun v ↦ ?_⟩
  rw [associated_hessianQuadraticForm hp'.contDiffAt]
  refine le_of_le_of_eq ?_ (B.toBilinForm_apply v _).symm
  have hv : ‖v‖ ≤ C * ‖B v‖ := by
    have h := (L.symm : (E →L[ℝ] ℝ) →L[ℝ] E).le_opNorm (L v)
    rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h
    rwa [← hL]
  have hC : 0 ≤ C := norm_nonneg (L.symm : (E →L[ℝ] ℝ) →L[ℝ] E)
  have hv' : ‖v‖ ≤ (C + 1) * ‖B v‖ := hv.trans (by nlinarith [norm_nonneg (B v)])
  calc κ / (C + 1) ^ 2 * ‖v‖ ^ 2 ≤ κ / (C + 1) ^ 2 * ((C + 1) * ‖B v‖) ^ 2 := by gcongr
    _ = κ * ‖B v‖ ^ 2 := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hκ.le).trans (hκB v)

/-- **The gradient-like inequality at second order, for the second derivative.** Under the
hypotheses of `TauCeti.IsGradientLike.exists_pos_mul_norm_sq_le_hessian`, with `A` the
linearization of `X` at `p`, there is `c > 0` with `c * ‖v‖ ^ 2 ≤ D²(f ∘ φ⁻¹)(φ p) v (A v)` for
every `v`, where `φ` is the chart at `p`. -/
theorem IsGradientLike.exists_pos_mul_norm_sq_le_fderiv_fderiv (hX : IsGradientLike f X) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p) v (A v) := by
  subst hA
  obtain ⟨c, hc, h⟩ := hX.exists_pos_mul_norm_sq_le_hessian hp hXp
  rw [associated_hessianQuadraticForm
    ((isManifoldNondegenerateCriticalPoint_iff _).1 hp).contDiffAt] at h
  exact ⟨c, hc, fun v ↦ (h v).trans_eq (ContinuousLinearMap.toBilinForm_apply _ _ _)⟩

/-! ### The exponential dichotomy and the Morse index -/

/-- **Exponential dichotomy at a nondegenerate critical point.** Let `X` be gradient-like for `f`,
let `p` be a nondegenerate critical point of `f`, let `X` be differentiable at `p`, and let `A` be
the linearization of `X` at `p`. Then the flow of `A` has an exponential dichotomy: a projection
`P` commuting with `A`, and `K, α > 0`, such that `exp (t • A)` contracts the range of `P` at rate
`α` forward in time, and the kernel of `P` at rate `α` backward in time. -/
theorem IsGradientLike.exists_projection_exponential_bounds (hX : IsGradientLike f X) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧ Commute A P ∧ ∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) := by
  obtain ⟨c, hc, hcB⟩ := hX.exists_pos_mul_norm_sq_le_fderiv_fderiv hp hXp hA
  have hB := ((isManifoldNondegenerateCriticalPoint_iff _).1 hp).contDiffAt.isSymmSndFDerivAt
    (by simp)
  exact ContinuousLinearMap.exists_projection_exponential_bounds_of_le_apply hB hc hcB

/-- **The stable dimension of the linearization is the Morse index.** Let `X` be gradient-like
for `f`, let `p` be a nondegenerate critical point of `f`, let `X` be differentiable at `p`, and
let `A` be the linearization of `X` at `p`. Then the stable subspace of `A` has dimension the Morse
index of `f` at `p`. -/
theorem IsGradientLike.finrank_stableSubspace_eq_manifoldMorseIndex (hX : IsGradientLike f X)
    {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) :
    finrank ℝ A.stableSubspace = manifoldMorseIndex 𝓘(ℝ, E) f p := by
  obtain ⟨c, hc, hcB⟩ := hX.exists_pos_mul_norm_sq_le_fderiv_fderiv hp hXp hA
  have hB := ((isManifoldNondegenerateCriticalPoint_iff _).1 hp).contDiffAt.isSymmSndFDerivAt
    (by simp)
  rw [manifoldMorseIndex_def, morseIndex_def, hessianQuadraticForm_def,
    ContinuousLinearMap.sigNeg_toQuadraticMap_eq_finrank_stableSubspace hB hc hcB]

/-- **The Morse index from an exponential dichotomy.** Let `X` be gradient-like for `f`, let `p` be
a nondegenerate critical point of `f`, let `X` be differentiable at `p`, and let `A` be the
linearization of `X` at `p`. For every exponential dichotomy `P` of `A`, as in
`TauCeti.IsGradientLike.exists_projection_exponential_bounds`, the range of `P` has dimension the
Morse index of `f` at `p`. -/
theorem IsGradientLike.finrank_range_eq_manifoldMorseIndex (hX : IsGradientLike f X) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p)
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    finrank ℝ P.range = manifoldMorseIndex 𝓘(ℝ, E) f p := by
  rw [ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds hα hP hAP hs hu,
    hX.finrank_stableSubspace_eq_manifoldMorseIndex hp hXp hA]

/-- **Euclidean coordinates on the stable subspace.** Let `X` be gradient-like for `f`, let `p`
be a nondegenerate critical point of `f` of Morse index `m`, let `X` be differentiable at `p`,
and let `A` be the linearization of `X` at `p`. Write `H` for the second derivative of `f` read
in the chart at `p`, which is negative definite on the stable subspace of `A`. Then some
continuous linear equivalence `L` from `EuclideanSpace ℝ (Fin m)` onto the stable subspace
satisfies `-H (L u) (L u) = ‖u‖ ^ 2` for every `u`. -/
theorem IsGradientLike.exists_continuousLinearEquiv_stableSubspace
    (hX : IsGradientLike f X) {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hXp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) {m : ℕ}
    (hm : manifoldMorseIndex 𝓘(ℝ, E) f p = m) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] A.stableSubspace, ∀ u,
      -fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p)
        (L u) (L u) = ‖u‖ ^ 2 := by
  obtain ⟨c, hc, hcB⟩ := hX.exists_pos_mul_norm_sq_le_fderiv_fderiv hp hXp hA
  have hB := ((isManifoldNondegenerateCriticalPoint_iff _).1 hp).contDiffAt.isSymmSndFDerivAt
    (by simp)
  set H := fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) (extChartAt 𝓘(ℝ, E) p p)
  set Q : QuadraticForm ℝ A.stableSubspace :=
    -(H.toBilinForm.toQuadraticMap.comp A.stableSubspace.subtype)
  have hQ (v : A.stableSubspace) : Q v = -H v v := by
    simp [Q, LinearMap.BilinMap.toQuadraticMap_apply]
  have hQpos : Q.PosDef := fun v hv ↦ by
    rw [hQ, neg_pos]
    exact ContinuousLinearMap.apply_self_neg_of_mem_stableSubspace hB hc hcB v.property
      (by simpa using hv)
  obtain ⟨L, hL⟩ := hQpos.exists_continuousLinearEquiv_euclideanSpace
    ((hX.finrank_stableSubspace_eq_manifoldMorseIndex hp hXp hA).trans hm)
  exact ⟨L, fun u ↦ (hQ _).symm.trans (hL u)⟩

/-! ### A field is gradient-like when the Hessian is a Lyapunov form of its linearization -/

/-- **A Lyapunov form at second order makes a field gradient-like, on a normed space.** On a
finite-dimensional real normed space, let `p` be a critical point of `f`, where the derivative of
`f` has derivative `B`, and let `Y` vanish at `p` with derivative `A` there. If
`c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0` and every `v`, then `Y` is gradient-like for `f` near
`p`. -/
theorem isGradientLikeAt_of_hasFDerivAt_of_le_apply {f : E → ℝ} {Y : E → E} {p : E}
    {A : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] ℝ} (hf : HasFDerivAt (fderiv ℝ f) B p)
    (hfp : fderiv ℝ f p = 0) (hY : HasFDerivAt Y A p) (hYp : Y p = 0) {c : ℝ} (hc : 0 < c)
    (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) :
    IsGradientLikeAt f (fun x ↦ Y x : (x : E) → TangentSpace 𝓘(ℝ, E) x) p := by
  obtain ⟨K, hK, h⟩ := hf.exists_pos_eventually_mul_norm_sq_add_norm_sq_le_apply hfp hY hYp hc hcB
  exact isGradientLikeAt_of_eventually_mul_le hK h

/-- **A linear field is gradient-like near a critical point whose Hessian is a Lyapunov form of
it, on a normed space.** On a finite-dimensional real normed space, let `p` be a critical point of
`f`, where the derivative of `f` has derivative `B`. If `c * ‖v‖ ^ 2 ≤ B v (A v)` for some
`c > 0` and every `v`, then the linear field `x ↦ A (x - p)` is gradient-like for `f` near
`p`. -/
theorem isGradientLikeAt_apply_sub_of_le_apply {f : E → ℝ} {p : E} {A : E →L[ℝ] E}
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hf : HasFDerivAt (fderiv ℝ f) B p) (hfp : fderiv ℝ f p = 0) {c : ℝ}
    (hc : 0 < c) (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) :
    IsGradientLikeAt f (fun x ↦ A (x - p) : (x : E) → TangentSpace 𝓘(ℝ, E) x) p :=
  isGradientLikeAt_of_hasFDerivAt_of_le_apply hf hfp
    (by simpa only [map_sub] using A.hasFDerivAt.sub_const (A p)) (by simp) hc hcB

/-- For a symmetric continuous bilinear form `B`, the function `x ↦ B (x - p) (x - p) / 2` has
derivative `B (y - p)` at every `y`. -/
theorem _root_.ContinuousLinearMap.hasFDerivAt_apply_sub_apply_sub_div_two {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : F →L[ℝ] F →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    (p y : F) : HasFDerivAt (fun x ↦ B (x - p) (x - p) / 2) (B (y - p)) y := by
  have h := ((B.hasFDerivAt_apply_self (y - p)).comp y
    (hasFDerivAt_sub_const (𝕜 := ℝ) p)).const_smul (2⁻¹ : ℝ)
  convert h using 1
  · ext x
    simp [div_eq_inv_mul]
  · ext v
    simp [hB v]
    ring

/-- **A linear field is gradient-like for the quadratic model of a Lyapunov form, on a normed
space.** On a finite-dimensional real normed space, let `B` be a symmetric continuous bilinear
form with `c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0` and every `v`. Then for every `a` and `p`,
the linear field `x ↦ A (x - p)` is gradient-like near `p` for `x ↦ a + B (x - p) (x - p) / 2`,
the function with critical point `p`, value `a` there, and second derivative `B`. -/
theorem isGradientLikeAt_add_apply_sub_apply_sub_div_two {A : E →L[ℝ] E}
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u) {c : ℝ} (hc : 0 < c)
    (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) (a : ℝ) (p : E) :
    IsGradientLikeAt (fun x ↦ a + B (x - p) (x - p) / 2)
      (fun x ↦ A (x - p) : (x : E) → TangentSpace 𝓘(ℝ, E) x) p := by
  have hD : fderiv ℝ (fun x ↦ a + B (x - p) (x - p) / 2) = fun y ↦ B (y - p) :=
    funext fun y ↦ ((B.hasFDerivAt_apply_sub_apply_sub_div_two hB p y).const_add a).fderiv
  refine isGradientLikeAt_apply_sub_of_le_apply ?_ (by rw [hD]; simp) hc hcB
  rw [hD]
  simpa only [map_sub] using B.hasFDerivAt.sub_const (B p)

variable [T2Space M] [SigmaCompactSpace M]

/-- **A Lyapunov form at second order makes a field gradient-like.** On a σ-compact Hausdorff
manifold, read `f` and `X` in the chart `φ` at `p`, as `f ∘ φ.symm` and the field `Y` that `X`
pulls back to. Let the derivative of `f ∘ φ.symm` vanish at `φ p` and have derivative `B` there,
let `X p = 0`, and let `Y` have derivative `A` at `φ p`. If `c * ‖v‖ ^ 2 ≤ B v (A v)` for some
`c > 0` and every `v`, then `X` is gradient-like for `f` near `p`. -/
theorem isGradientLikeAt_of_hasFDerivAt_mpullback_of_le_apply {p : M} {A : E →L[ℝ] E}
    {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hf : HasFDerivAt (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) B (extChartAt 𝓘(ℝ, E) p p))
    (hfp : fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p p) = 0)
    (hX : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X) A
      (extChartAt 𝓘(ℝ, E) p p))
    (hXp : X p = 0) {c : ℝ} (hc : 0 < c) (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) :
    IsGradientLikeAt f X p := by
  set φ := extChartAt 𝓘(ℝ, E) p
  set Y := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm X
  have hY₀ : Y (φ p) = 0 := (VectorField.mpullback_extChartAt_symm_self X p).trans hXp
  obtain ⟨K, hK, h⟩ := hf.exists_pos_eventually_mul_norm_sq_add_norm_sq_le_apply hfp hX hY₀ hc hcB
  have hφ : (φ : M → E) = chartAt E p := by simp [φ]
  have hφs : (φ.symm : E → M) = (chartAt E p).symm := by simp [φ]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h.and (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) p))
  refine isGradientLikeAt_of_mul_le_fderiv_comp_symm
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) p) (mem_chart_source E p) hr hK
    fun u hu ↦ ?_
  rw [← hφ] at hu
  obtain ⟨hu, hu'⟩ := hball u hu
  -- The field in the chart is the image of `X (φ.symm u)` by the differential of the chart.
  have hXY : Y u = mvfderiv 𝓘(ℝ, E) φ (φ.symm u) (X (φ.symm u)) := by
    have h := VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv (I := 𝓘(ℝ, E)) X
      (φ.map_target hu') (by simp)
    rw [φ.right_inv hu'] at h
    rw [mvfderiv_apply_eq_mfderiv_apply]
    -- The two sides are stated in `E` and in the tangent space at `u`, which is `E`.
    exact h
  rw [← hφ, ← hφs, ← hXY]
  exact hu

/-- **A linear field read in a chart is gradient-like near a critical point whose Hessian is a
Lyapunov form of it.** On a σ-compact Hausdorff manifold, let the derivative of `f ∘ φ.symm`
vanish at `φ p`, for the chart `φ` at `p`, and have derivative `B` there. Let `X` read in `φ` as
the linear field `z ↦ A (z - φ p)` near `φ p`. If `c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0` and
every `v`, then `X` is gradient-like for `f` near `p`. -/
theorem isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub {p : M} {A : E →L[ℝ] E}
    {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hf : HasFDerivAt (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) B (extChartAt 𝓘(ℝ, E) p p))
    (hfp : fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p p) = 0)
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) p p)] fun z ↦ A (z - extChartAt 𝓘(ℝ, E) p p))
    {c : ℝ} (hc : 0 < c) (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) :
    IsGradientLikeAt f X p := by
  have hA : HasFDerivAt (fun z ↦ A (z - extChartAt 𝓘(ℝ, E) p p)) A (extChartAt 𝓘(ℝ, E) p p) := by
    simpa only [map_sub] using A.hasFDerivAt.sub_const (A (extChartAt 𝓘(ℝ, E) p p))
  refine isGradientLikeAt_of_hasFDerivAt_mpullback_of_le_apply hf hfp
    (hA.congr_of_eventuallyEq hX) ?_ hc hcB
  have h := VectorField.mpullback_extChartAt_symm_self X p
  rw [hX.eq_of_nhds] at h
  -- `h` is stated in the tangent space at `φ p`, the goal at `p`; both are `E`.
  simp only [sub_self, map_zero] at h
  exact h.symm

/-- **A linear field read in a chart is gradient-like for the quadratic model of a Lyapunov
form.** On a σ-compact Hausdorff manifold, let `φ` be the chart at `p`, let `B` be a symmetric
continuous bilinear form with `c * ‖v‖ ^ 2 ≤ B v (A v)` for some `c > 0` and every `v`, and let
`X` read in `φ` as the linear field `z ↦ A (z - φ p)` near `φ p`. Then `X` is gradient-like near
`p` for `x ↦ a + B (φ x - φ p) (φ x - φ p) / 2`, for every `a`. -/
theorem isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq {p : M}
    {A : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm X
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) p p)] fun z ↦ A (z - extChartAt 𝓘(ℝ, E) p p))
    {c : ℝ} (hc : 0 < c) (hcB : ∀ v, c * ‖v‖ ^ 2 ≤ B v (A v)) (a : ℝ) :
    IsGradientLikeAt (fun x ↦ a + B (extChartAt 𝓘(ℝ, E) p x - extChartAt 𝓘(ℝ, E) p p)
      (extChartAt 𝓘(ℝ, E) p x - extChartAt 𝓘(ℝ, E) p p) / 2) X p := by
  set φ := extChartAt 𝓘(ℝ, E) p
  set q : E → ℝ := fun z ↦ a + B (z - φ p) (z - φ p) / 2
  -- In the chart, the function is the quadratic model `q` near `φ p`.
  have hq : (fun x ↦ a + B (φ x - φ p) (φ x - φ p) / 2) ∘ φ.symm =ᶠ[𝓝 (φ p)] q := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) p] with z hz
    simp only [Function.comp_apply, q, φ.right_inv hz]
  have hD : fderiv ℝ q = fun y ↦ B (y - φ p) :=
    funext fun y ↦ ((B.hasFDerivAt_apply_sub_apply_sub_div_two hB (φ p) y).const_add a).fderiv
  have hB' : HasFDerivAt (fun y ↦ B (y - φ p)) B (φ p) := by
    simpa only [map_sub] using B.hasFDerivAt.sub_const (B (φ p))
  refine isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub
    ((hD ▸ hB').congr_of_eventuallyEq hq.fderiv) ?_ hX hc hcB
  rw [hq.fderiv_eq, hD]
  simp

end TauCeti

end
