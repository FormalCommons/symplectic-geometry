/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import SymplecticGeometry.Topology.VectorBundle.Hom
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Constancy

/-!
# An almost complex structure is bounded on a compact set

Let `M` be a manifold whose tangent spaces carry a continuous Riemannian metric, which need not
be invariant under a smooth almost complex structure `J`. On a compact set `K`, the operator norm
of `J x` for that metric is bounded: `J` is a smooth, hence continuous, section of the
endomorphism bundle of `TM`, and the library's `IsCompact.exists_bound_of_continuousOn_bundle`
bounds the operator norm of such a section on a compact set.

For a complex-valued `C¹` function `f` with compact support, it follows that the expression
`df(v) + i df(J v)`, twice the `(0, 1)`-part `∂̄f` of `df` when `J` is the complex structure
of a complex manifold, is bounded by a constant times `‖v‖` on all of `M`: `df` is bounded
(`HasCompactSupport.exists_pos_bound_norm_mvfderiv`) and vanishes off the support of `f`, where
`J` is bounded.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.exists_pos_norm_toEndomorphism_le_of_isCompact`: on a
  compact set there is `C > 0` with `‖J x‖ ≤ C` for the operator norm.
* `TauCeti.SmoothAlmostComplexStructure.exists_pos_norm_apply_le_of_isCompact`: on a compact set
  there is `C > 0` with `‖J x v‖ ≤ C * ‖v‖`.
* `TauCeti.SmoothAlmostComplexStructure.exists_norm_mvfderiv_add_I_smul_mvfderiv_apply_sq_le`:
  for `f : M → ℂ`, `C¹` with compact support, there is `C ≥ 0` with
  `‖df(v) + i df(J v)‖ ^ 2 ≤ C * ‖v‖ ^ 2` at every point.
-/

public section

open _root_.Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (J : SmoothAlmostComplexStructure I M)

/-- **A smooth almost complex structure is bounded on a compact set.** For a continuous
Riemannian metric on `TM` and a compact set `K`, there is `C > 0` bounding the operator norm of
`J x` for that metric at every point `x` of `K`. -/
theorem exists_pos_norm_toEndomorphism_le_of_isCompact {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ x ∈ K, ‖J.toEndomorphism x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn_bundle (b := id)
    J.toEndomorphism.contMDiff.continuous.continuousOn
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right C 1),
    fun x hx ↦ (hC x hx).trans (le_max_left C 1)⟩

/-- For a continuous Riemannian metric on `TM` and a compact set `K`, there is `C > 0` with
`‖J x v‖ ≤ C * ‖v‖` for every point `x` of `K` and every tangent vector `v` at `x`. -/
theorem exists_pos_norm_apply_le_of_isCompact {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ x ∈ K, ∀ v : TangentSpace I x, ‖J x v‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hJC⟩ := J.exists_pos_norm_toEndomorphism_le_of_isCompact hK
  exact ⟨C, hC, fun x hx v ↦ (J.toEndomorphism x).le_of_opNorm_le (hJC x hx) v⟩

/-- For a complex-valued `C¹` function `f` with compact support, and a continuous Riemannian
metric on `TM`, there is `C ≥ 0` with `‖df(v) + i df(J v)‖ ^ 2 ≤ C * ‖v‖ ^ 2` for every point
`x` and every tangent vector `v` at `x`, where `df` is `mvfderiv I f x`. -/
theorem exists_norm_mvfderiv_add_I_smul_mvfderiv_apply_sq_le {f : M → ℂ}
    (hf : HasCompactSupport f) (hf₁ : ContMDiff I 𝓘(ℝ, ℂ) 1 f) :
    ∃ C ≥ 0, ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I f x v + Complex.I • mvfderiv I f x (J x v)‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨D, hD, hfD⟩ := hf.exists_pos_bound_norm_mvfderiv hf₁
  obtain ⟨A, hA, hJA⟩ := J.exists_pos_norm_apply_le_of_isCompact hf.isCompact
  refine ⟨(D * (1 + A)) ^ 2, by positivity, fun x v ↦ ?_⟩
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  by_cases hx : x ∈ tsupport f
  · -- On the support, `‖df(v)‖ ≤ D ‖v‖` and `‖df(J v)‖ ≤ D A ‖v‖`.
    have h1 : ‖mvfderiv I f x v‖ ≤ D * ‖v‖ :=
      (mvfderiv I f x).le_of_opNorm_le (hfD x) v
    have h2 : ‖mvfderiv I f x (J x v)‖ ≤ D * (A * ‖v‖) :=
      ((mvfderiv I f x).le_of_opNorm_le (hfD x) _).trans
        (mul_le_mul_of_nonneg_left (hJA x hx v) hD.le)
    calc ‖mvfderiv I f x v + Complex.I • mvfderiv I f x (J x v)‖
        ≤ ‖mvfderiv I f x v‖ + ‖mvfderiv I f x (J x v)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ D * (1 + A) * ‖v‖ := by linarith
  · -- Off the support, `df` vanishes.
    rw [mvfderiv_of_notMem_tsupport hx]
    simp only [zero_apply, smul_zero, add_zero, norm_zero]
    positivity

end TauCeti.SmoothAlmostComplexStructure

end
