/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Quasiholomorphic
public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
public import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic
import SymplecticGeometry.Topology.VectorBundle.ZeroSet
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Constancy
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroSet
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The Weinstein domain of the complement of a zero set

Let `(M, σ, J)` be a closed manifold with a symplectic form and a compatible almost complex
structure, with the metric `g = σ(·, J ·)` (`TauCeti.SmoothTwoForm.Compatible.riemannianBundle`),
and `s` a smooth section of `PowerBundle P k`, `k > 0`, whose derivative at each zero has a
complex-linear part larger than its complex-antilinear part, as in Giroux's Proposition 5
(`SymplecticGeometry.PowerBundle.exists_isStrongFilling_compl_zeroSet`). This file is about the
Liouville structure that Proposition 5 puts on the complement of the zero set of `s`, whose
primitive is `λ_s - dh` for a correction `h` supported near the zero set, and about the function
`φ = -log ‖s‖` on that complement.

## Main results

* `SymplecticGeometry.exists_mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub`:
  for a `κ`-quasiholomorphic section, `κ < 1`, there are a neighbourhood `U` of the zero set and
  constants `ε > 0`, `c > 0` such that, for every function `h` supported in `U` with
  `‖s‖ ‖dh‖ ≤ ε` off the zero set, and every vector `X` at a point `x` of the complement with
  `σ_x(X, ·) = λ_s - dh_x`, `c (‖X‖² + ‖dφ_x‖²) ≤ dφ_x X`, all norms for `g`. The constant `c`
  does not depend on `h`, `x` or `X`.

  Near the zero set, `‖∂ s‖` is bounded below by some `m > 0`
  (`SymplecticGeometry.exists_mem_nhdsSet_forall_le_norm_oneZeroPart_powerConnection`, with
  `SymplecticGeometry.oneZeroPart_ne_zero_of_norm_dbar_lt` for its hypothesis at the zeros: at a
  zero, every covariant derivative of `s` is the intrinsic linearization of `s`), so, for
  `ε = ε' m / (2πk)`, the hypothesis `2πk ‖s x‖ ‖dh_x‖ ≤ ε' ‖∂ s(x)‖` of the estimate
  `mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub_of_compatible`
  (in the namespace `SymplecticGeometry`) holds on `U`; off `U`, `x` is not in the support of
  `h`, so `dh_x = 0`. That estimate then gives the inequality with the constant of
  `κ' = (κ₀ + ε') / (1 - ε')`, which is less than `1` for `κ₀ = max κ 0` and
  `ε' = (1 - κ₀) / 4`.
* `exists_forall_isGradientLike_neg_log_norm_comp_of_eval₂_eq_zeroSetPrimitive_sub`:
  (in the namespace `SymplecticGeometry`): with `U` and `ε` as above, for every such `h` and
  every smooth local diffeomorphism `Ψ` from a manifold modelled on a normed space into the
  complement, a field `Y` that `dΨ` carries to the field of `λ_s - dh` is gradient-like for
  `φ ∘ Ψ`. The metric is `hc.metric` pulled back along `Ψ`, for which `Ψ` is a local
  isometry, and the constant is `c` (`SymplecticGeometry.isGradientLike_comp_of_mul_le`).
* `SymplecticGeometry.isMorse_neg_log_norm` and
  `SymplecticGeometry.isGeneralizedMorse_neg_log_norm_comp`: if the critical points of `φ` on
  the complement are nondegenerate, `φ` is a Morse function there, and `φ ∘ Ψ` is a
  generalized Morse function for every such `Ψ`, by Tau Ceti's
  `TauCeti.IsMorse.comp_isLocalDiffeomorph`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B, the proof
  of Proposition 13
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k : ℤ}
  {s : Π y, PowerBundle P k y}

variable [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}

/-- **A uniform pseudogradient estimate on the complement of the zero set.** Let `M` be compact,
`σ` a two-form compatible with `J`, with metric `g = σ(·, J ·)`, `k > 0`, and `s` a smooth
section of `PowerBundle P k` whose derivative `D s x`, for a covariant derivative `D`, has at
each zero a complex-antilinear part smaller than its complex-linear part, for `g`. Let `s` be
`κ`-quasiholomorphic for `g` with `κ < 1`. Then there are a neighbourhood `U` of the zero set of
`s` and constants `ε > 0` and `c > 0` with the following property. For every function `h` with
`tsupport h ⊆ U` and `‖s x‖ ‖dh_x‖ ≤ ε` wherever `s x ≠ 0`, every point `x` where `s` does not
vanish and `h` is differentiable, and every tangent vector `X` at `x` with
`σ_x(X, ·) = λ_s - dh_x`, for the primitive `λ_s = zeroSetPrimitive α k hα hs`,
`c (‖X‖² + ‖dφ_x‖²) ≤ dφ_x X` for `φ = -log ‖s‖`, all norms for `g`. -/
theorem exists_mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub
    [CompactSpace M] (hk : 0 < k) (hα : IsCircleConnectionForm α) (hc : σ.Compatible J)
    (D : CovariantDerivative I (PowerModel k) (PowerBundle P k))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖)
    {κ : ℝ} (hκ₁ : κ < 1) (hq : letI := hc.riemannianBundle; IsQuasiholomorphic J α k κ s) :
    ∃ U ∈ 𝓝ˢ {x | s x = 0}, ∃ ε > 0, ∃ c > 0, ∀ h : M → ℝ, tsupport h ⊆ U →
      (letI := hc.riemannianBundle; ∀ x, s x ≠ 0 → ‖s x‖ * ‖mvfderiv I h x‖ ≤ ε) →
      ∀ x : nonzeroOpens hs, MDifferentiableAt I 𝓘(ℝ) h x →
      ∀ X : TangentSpace I (x : M),
        (∀ v, σ.eval₂ x X v = (zeroSetPrimitive α k hα hs).val x ![v] - mvfderiv I h x v) →
        letI := hc.riemannianBundle
        c * (‖X‖ ^ 2 + ‖mvfderiv I (fun y ↦ -Real.log ‖s y‖) x‖ ^ 2) ≤
          mvfderiv I (fun y ↦ -Real.log ‖s y‖) x X := by
  let := hc.riemannianBundle
  have : IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- Step 1: `‖∂ s‖ ≥ m > 0` on a neighbourhood `U` of the zero set.
  obtain ⟨U, hU, m, hm, hmU⟩ := exists_mem_nhdsSet_forall_le_norm_oneZeroPart_powerConnection
    (J := J) hα hs (VectorBundle.isClosed_setOfPred_eq_zero ℝ (b := _root_.id)
      hs.continuous).isCompact
    fun x hx ↦ oneZeroPart_ne_zero_of_norm_dbar_lt D (powerConnection α k)
      ((hs x).mdifferentiableAt (by simp)) hx (hdom x hx)
  -- The constants: `κ₀ = max κ 0`, `ε' = (1 - κ₀) / 4` and `κ' = (κ₀ + ε') / (1 - ε') < 1`.
  set κ₀ := max κ 0
  have hκ₀ : 0 ≤ κ₀ := le_max_right _ _
  have hκ₀₁ : κ₀ < 1 := max_lt hκ₁ zero_lt_one
  set ε' := (1 - κ₀) / 4
  have hε' : 0 < ε' := by simp only [ε']; linarith
  have hε'₁ : ε' < 1 := by simp only [ε']; linarith
  set κ' := (κ₀ + ε') / (1 - ε')
  have hκ'₀ : 0 ≤ κ' := div_nonneg (by linarith) (by linarith)
  have hκ'₁ : κ' < 1 := (div_lt_one (by linarith)).2 (by simp only [ε']; linarith)
  set C := (1 - κ' ^ 2) / (2 * (1 + κ' ^ 2))
  have hC : 0 < C := div_pos (by nlinarith) (by positivity)
  have hk' : (0 : ℝ) < 2 * Real.pi * k := by
    have : (0 : ℝ) < k := Int.cast_pos.2 hk
    positivity
  refine ⟨U, hU, ε' * m / (2 * Real.pi * k), by positivity,
    min (2 * Real.pi * k * C) ((2 * Real.pi * k)⁻¹ * C),
    lt_min (by positivity) (by positivity), fun h hhU hhs x hh X hX ↦ ?_⟩
  refine mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub_of_compatible hα hc
    hk hs hh (isQuasiholomorphic_def.1 (hq.mono (le_max_left κ 0)) x) ?_ hε'₁ hX
  -- Step 3: the hypothesis on `dh_x`, on `U` from the lower bound and off `U` since `dh_x = 0`.
  by_cases hxU : (x : M) ∈ U
  · calc 2 * Real.pi * k * (‖s x‖ * ‖mvfderiv I h x‖)
        ≤ 2 * Real.pi * k * (ε' * m / (2 * Real.pi * k)) :=
          mul_le_mul_of_nonneg_left (hhs x (mem_nonzeroOpens.1 x.property)) hk'.le
      _ = ε' * m := by field_simp
      _ ≤ ε' * ‖J.oneZeroPart (powerConnection α k s x)‖ :=
          mul_le_mul_of_nonneg_left (hmU x hxU) hε'.le
  · rw [mvfderiv_of_notMem_tsupport (hxU <| hhU ·), ContinuousLinearMap.opNorm_zero, mul_zero,
      mul_zero]
    positivity

omit [IsManifold I ∞ M] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [FiniteDimensional ℝ E] in
/-- On a boundaryless `M`, if every critical point of `φ = -log ‖s‖` on the open set
`nonzeroOpens hs` where the smooth section `s` does not vanish is nondegenerate, then `φ` is a
Morse function there: it is smooth since `s` does not vanish. -/
theorem isMorse_neg_log_norm [I.Boundaryless]
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hmorse : ∀ x ∈ criticalPoints I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖),
      IsManifoldNondegenerateCriticalPoint I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖) x) :
    IsMorse I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖) := by
  refine isMorseOn_univ.1 <| isMorseOn_iff_criticalPoints.2
    ⟨ContMDiff.contMDiffOn fun y ↦ ?_, fun x _ hx ↦ hmorse x hx⟩
  have hy : s y ≠ 0 := mem_nonzeroOpens.1 y.property
  exact ((((hs y).norm_bundle hy).log (norm_ne_zero_iff.2 hy)).neg).comp y
    contMDiff_subtypeVal.contMDiffAt

omit [IsManifold I ∞ M] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [FiniteDimensional ℝ E] in
/-- On a boundaryless `M`, if every critical point of `φ = -log ‖s‖` on `nonzeroOpens hs` is
nondegenerate, then for every smooth local diffeomorphism `Ψ` onto open sets of
`nonzeroOpens hs` from a manifold modelled on a normed space `E'`, such as the diffeomorphism of
the interior of a filling onto `nonzeroOpens hs`, `φ ∘ Ψ` is a generalized Morse function, all
of whose critical points are nondegenerate. -/
theorem isGeneralizedMorse_neg_log_norm_comp [I.Boundaryless] {E' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
    [IsManifold 𝓘(ℝ, E') ∞ M']
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hmorse : ∀ x ∈ criticalPoints I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖),
      IsManifoldNondegenerateCriticalPoint I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖) x)
    {Ψ : M' → nonzeroOpens hs} (hΨ : IsLocalDiffeomorph 𝓘(ℝ, E') I ∞ Ψ) :
    IsGeneralizedMorse E' fun x ↦ -Real.log ‖s (Ψ x)‖ :=
  ((isMorse_neg_log_norm hs hmorse).comp_isLocalDiffeomorph hΨ).isGeneralizedMorse

/-- **The field of the corrected primitive is gradient-like for `-log ‖s‖`.** In the setting of
`exists_mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub`, there are a
neighbourhood `U` of the zero set of `s` and a constant `ε > 0` with the following property. Let
`h` be a function with `tsupport h ⊆ U` and `‖s x‖ ‖dh_x‖ ≤ ε` wherever `s x ≠ 0`, let
`Ψ : M' → nonzeroOpens hs` be a smooth local diffeomorphism from a manifold modelled on a
finite-dimensional normed space `E'`, at each point of whose image `h` is differentiable, and let
`Y` be a field on `M'` whose image `X = dΨ_x (Y x)` satisfies `σ(X, ·) = λ_s - dh` at `Ψ x` for
every `x`, `λ_s` being `zeroSetPrimitive α k hα hs`. Then `Y` is gradient-like for
`φ ∘ Ψ`, `φ = -log ‖s‖`. The metric is that of `hc.metric` pulled back along `Ψ`, and the
constant that of the pointwise estimate. -/
theorem exists_forall_isGradientLike_neg_log_norm_comp_of_eval₂_eq_zeroSetPrimitive_sub
    [CompactSpace M] (hk : 0 < k) (hα : IsCircleConnectionForm α) (hc : σ.Compatible J)
    (D : CovariantDerivative I (PowerModel k) (PowerBundle P k))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖)
    {κ : ℝ} (hκ₁ : κ < 1) (hq : letI := hc.riemannianBundle; IsQuasiholomorphic J α k κ s) :
    ∃ U ∈ 𝓝ˢ {x | s x = 0}, ∃ ε > 0, ∀ h : M → ℝ, tsupport h ⊆ U →
      (letI := hc.riemannianBundle; ∀ x, s x ≠ 0 → ‖s x‖ * ‖mvfderiv I h x‖ ≤ ε) →
      ∀ {E' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
        [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
        {Ψ : M' → nonzeroOpens hs}, IsLocalDiffeomorph 𝓘(ℝ, E') I ∞ Ψ →
        (∀ x, MDifferentiableAt I 𝓘(ℝ) h (Ψ x)) →
        ∀ Y : Π x : M', TangentSpace 𝓘(ℝ, E') x,
          (∀ x v, σ.eval₂ (Ψ x) (mfderiv 𝓘(ℝ, E') I (fun x ↦ (Ψ x : M)) x (Y x)) v =
            (zeroSetPrimitive α k hα hs).val (Ψ x) ![v] - mvfderiv I h (Ψ x) v) →
          IsGradientLike (fun x ↦ -Real.log ‖s (Ψ x)‖) Y := by
  obtain ⟨U, hU, ε, hε, c, hc₀, hest⟩ :=
    exists_mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub hk hα hc D hs
      hdom hκ₁ hq
  refine ⟨U, hU, ε, hε, fun h hhU hhs E' M' _ _ _ _ _ _ Ψ hΨ hh Y hY ↦ ?_⟩
  -- The map to `M`, a local diffeomorphism as the composition with the inclusion.
  have hΦ : IsLocalDiffeomorph 𝓘(ℝ, E') I ∞ fun x ↦ (Ψ x : M) :=
    fun x ↦ IsLocalDiffeomorphAt.comp (hf := hΨ x) (hg := isLocalDiffeomorph_subtype_val (Ψ x))
  refine isGradientLike_comp_of_mul_le (φ := fun y ↦ -Real.log ‖s y‖) hc.metric hΦ.contMDiff
    (fun x ↦ (hΦ x).isInvertible_mfderiv (by simp)) (fun x ↦ ?_) hc₀
    fun x ↦ hest h hhU hhs (Ψ x) (hh x) _ (hY x)
  have hx : s (Ψ x) ≠ 0 := mem_nonzeroOpens.1 (Ψ x).property
  exact ((((hs _).norm_bundle hx).log (norm_ne_zero_iff.2 hx)).neg).mdifferentiableAt (by simp)

end SymplecticGeometry

end
