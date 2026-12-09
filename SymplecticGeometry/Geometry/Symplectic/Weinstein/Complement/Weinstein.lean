/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Quasiholomorphic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.DiscBundle.Basic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.ZeroSet
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Constancy
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Gluing
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Basic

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
* `SymplecticGeometry.isMorse_neg_log_norm`: if the critical points of `φ` on the complement
  are nondegenerate, `φ` is a Morse function there. Then so is `φ ∘ Ψ` for every such `Ψ`, by
  Tau Ceti's `TauCeti.IsMorse.comp_isLocalDiffeomorph`.
* `SymplecticGeometry.IsWeinsteinCompactification`: a Weinstein domain `W` with a symplectic
  diffeomorphism `Ψ` of its interior onto an open set `O` of `M` and a continuous map `q : W → M`
  that is `Ψ` on the interior and a given map on the boundary. The data stay parameters, so that
  the theorems below and those of `Complement/Basic.lean` and `Complement/Skeleton.lean` can
  quantify over them and add conditions on them.
* `SymplecticGeometry.exists_isWeinsteinDomain_and_hasDiscBundleEmbedding_compl_zeroSet`: if
  moreover `s` is `κ`-quasiholomorphic with `κ < 1` and the critical points of `φ` are
  nondegenerate, Giroux's Corollary 8
  (`SymplecticGeometry.PowerBundle.exists_discBundleOpens_diffeomorph_compl_zeroSet`), applied
  with the `U` and `ε` above, gives one correction `h` for which both the disc bundle embedding
  holds and the filling of Proposition 5 is a Weinstein domain. Its field is that of the filling,
  and its function glues `φ` on the interior to the height of the filling near the boundary
  (`SymplecticGeometry.IsStrongFilling.exists_isWeinsteinDomain_of_height`). The pointwise
  relation `σ(dΨ Y, ·) = λ_s - dh` that the gradient-like estimate needs comes from the facts that
  `Ψ` is symplectic and pulls `λ_s - dh` back to `ι_Y σ_W`; with the nondegeneracy of `σ`, it
  says that `dΨ` carries `Y` to the Liouville field
  `SymplecticGeometry.PowerBundle.correctedLiouvilleField` of `λ_s - dh`
  (`SymplecticGeometry.PowerBundle.correctedLiouvilleField_apply_eq_iff`). The critical points
  of the Weinstein function on the interior lie where it is `φ`, so it is Morse on the interior
  since `φ ∘ Ψ` is (`TauCeti.IsMorse.of_forall_eventuallyEq`).
* `SymplecticGeometry.exists_isWeinsteinDomain_compl_zeroSet`: the Weinstein domain alone, from
  the previous theorem.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A,
  Corollary 8, and Section B, the proof of Proposition 13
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
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace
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

/-- **The field of the corrected primitive is gradient-like for `-log ‖s‖`.** In the setting of
`exists_mul_le_mvfderiv_neg_log_norm_apply_of_eval₂_eq_zeroSetPrimitive_sub`, there are a
neighbourhood `U` of the zero set of `s` and a constant `ε > 0` with the following property. Let
`h` be a function with `tsupport h ⊆ U` and `‖s x‖ ‖dh_x‖ ≤ ε` wherever `s x ≠ 0`, let
`Ψ : M' → nonzeroOpens hs` be a smooth local diffeomorphism from a manifold modelled on a
finite-dimensional normed space `E'`, at each point of whose image `h` is differentiable, and let
`Y` be a field on `M'` whose image `X = dΨ_x (Y x)` satisfies `σ(X, ·) = λ_s - dh` at `Ψ x` for
every `x`, `λ_s` being `zeroSetPrimitive α k hα hs`. Then `Y` is gradient-like for
`φ ∘ Ψ`, `φ = -log ‖s‖`. -/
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

namespace SymplecticGeometry

section WeinsteinCompactification

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]

/-- **A Weinstein compactification of an open set.** For a two-form `σ` on `M` and an open set
`O` of `M`: `(W, σ_W, Y, f, c)` is a Weinstein domain, `Ψ` is a diffeomorphism of the charted
interior of `W` onto `O` that pulls the restriction of `σ` to `O` back to the restriction of
`σ_W` to the interior, and the continuous map `q : W → M` is `Ψ` on the interior and the map
`g` on the boundary.

The data are parameters, so that statements can add conditions on them. For the complement
`O` of the zero set `Z` of a section, Giroux's Proposition 5 and Lemma 12 give such a `W`
(`exists_isWeinsteinDomain_compl_zeroSet`), with `g` the projection of a circle bundle over `Z`
followed by the inclusion of `Z`, so that `q` collapses `∂W` onto `Z`. -/
structure IsWeinsteinCompactification (σ : SmoothTwoForm I M) {O : TopologicalSpace.Opens M}
    (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x : W, TangentSpace (𝓡∂ (n + 1)) x) (f : W → ℝ)
    (c : ℝ) (q : C(W, M)) (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ O)
    (g : (𝓡∂ (n + 1)).boundary W → M) : Prop where
  /-- `(W, σ_W, Y, f, c)` is a Weinstein domain. -/
  isWeinsteinDomain : IsWeinsteinDomain σW Y f c
  /-- `q` is `Ψ` on the interior. -/
  apply_interior : ∀ x : (𝓡∂ (n + 1)).interior W, q x = Ψ x
  /-- `Ψ` pulls the restriction of `σ` to `O` back to the restriction of `σ_W`. -/
  isSymplecticMap : SmoothTwoForm.IsSymplecticMap
    (SmoothForm.mpullback Subtype.val
      ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
    (SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtypeVal σ) Ψ
  /-- `q` is `g` on the boundary. -/
  apply_boundary : ∀ x : (𝓡∂ (n + 1)).boundary W, q x = g x

variable {σ : SmoothTwoForm I M} {O : TopologicalSpace.Opens M}
  {σW : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : Π x : W, TangentSpace (𝓡∂ (n + 1)) x} {f : W → ℝ}
  {c : ℝ} {q : C(W, M)}
  {Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ O} {g : (𝓡∂ (n + 1)).boundary W → M}

/-- The conditions of `SymplecticGeometry.IsWeinsteinCompactification`, as a conjunction. -/
theorem isWeinsteinCompactification_iff :
    IsWeinsteinCompactification σ σW Y f c q Ψ g ↔
      IsWeinsteinDomain σW Y f c ∧
      (∀ x : (𝓡∂ (n + 1)).interior W, q x = Ψ x) ∧
      SmoothTwoForm.IsSymplecticMap
        (SmoothForm.mpullback Subtype.val
          ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
        (SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtypeVal σ) Ψ ∧
      ∀ x : (𝓡∂ (n + 1)).boundary W, q x = g x :=
  ⟨fun h ↦ ⟨h.isWeinsteinDomain, h.apply_interior, h.isSymplecticMap, h.apply_boundary⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

end WeinsteinCompactification

end SymplecticGeometry

namespace SymplecticGeometry

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

open Module TauCeti TauCeti.OrthonormalFrameBundle

universe u

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] {k : ℤ}
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {s : Π x, PowerBundle P k x}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **The Weinstein domain and the disc bundle of the complement of a zero set.** In the setting
of `exists_isWeinsteinDomain_compl_zeroSet`, with `Z`, `ι` and `S` as there, there is a function
`h : M → ℝ`, smooth on the complement `nonzeroOpens hs` of `Z`, with the following properties,
for the corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh` and its Liouville field
`X' = correctedLiouvilleField k α hα hs hσ' hh` on `nonzeroOpens hs`:
* the disc bundle conclusion `PowerBundle.HasDiscBundleEmbedding` of Giroux's Corollary 8
  (`PowerBundle.exists_discBundleOpens_diffeomorph_compl_zeroSet`) holds for `λ'`, `X'` and `ι`;
* there are `W`, `σ_W`, `Y`, `f`, `c`, `q`, `e` and `Ψ` with the conclusion
  `IsWeinsteinCompactification` of `exists_isWeinsteinDomain_compl_zeroSet`, and moreover
  * `dΨ` carries the field `Y` of the Weinstein domain to `X'` at every interior point of `W`;
  * every critical point of `f` on the interior of `W` is nondegenerate.

So the Weinstein domain and the disc bundle come from one correction `h`. -/
theorem exists_isWeinsteinDomain_and_hasDiscBundleEmbedding_compl_zeroSet {n : ℕ}
    (hn : finrank ℝ E = n + 1) (hk : 0 < k)
    (hα : IsCircleConnectionForm α) (hσ : σ.IsSymplectic) (hc : σ.Compatible J)
    (hασ : hα.curvature = -(2 * Real.pi) • σ)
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
    (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E)
    {κ : ℝ} (hκ₁ : κ < 1) (hq : letI := hc.riemannianBundle; IsQuasiholomorphic J α k κ s)
    (hmorse : ∀ x ∈ criticalPoints I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖),
      IsManifoldNondegenerateCriticalPoint I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖) x) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    let ι := SmoothEmbedding.ofNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    ∃ (h : M → ℝ) (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)),
      PowerBundle.HasDiscBundleEmbedding ι.toContMDiffMap k σ hα
        (SmoothForm.mpullback ι ι.contMDiff σ) (nonzeroOpens hs)
        (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
          ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩))
        (PowerBundle.correctedLiouvilleField (σ := σ) k α hα hs
          (hσ.isNondegenerate.mpullback_subtype_val _) hh)
        (fun z ↦ ι z) ∧
      ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
        (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : T2Space W) (_ : CompactSpace W)
        (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x)
        (f : W → ℝ) (c : ℝ) (q : C(W, M))
        (e : (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, (𝓘(ℝ, E').prod (𝓡 1))⟯
          ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((ι : _ → M) *ᵖ P) k) ℂ))
        (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ nonzeroOpens hs),
        IsWeinsteinCompactification σ σW Y f c q Ψ
          (fun x ↦ ι (ManifoldTotalSpace.proj _ _ (e x))) ∧
        (∀ x : (𝓡∂ (n + 1)).interior W,
          mfderiv (𝓡 (n + 1)) I Ψ x (Y x) =
            PowerBundle.correctedLiouvilleField (σ := σ) k α hα hs
              (hσ.isNondegenerate.mpullback_subtype_val _) hh (Ψ x)) ∧
        ∀ x ∈ criticalPoints (𝓡 (n + 1)) (fun x : (𝓡∂ (n + 1)).interior W ↦ f x),
          IsManifoldNondegenerateCriticalPoint (𝓡 (n + 1))
            (fun x : (𝓡∂ (n + 1)).interior W ↦ f x) x := by
  intro ι
  let := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  have := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  have hσ' := hσ.isNondegenerate.mpullback_subtype_val (nonzeroOpens hs)
  rcases isEmpty_or_nonempty M with hM | hM
  · -- For an empty `M`, the complement, the zero set and its disc bundle are empty: take `h = 0`,
    -- the empty open set and an empty `W`.
    let := ChartedSpace.empty (EuclideanHalfSpace (n + 1)) PEmpty.{u + 1}
    have : IsEmpty (nonzeroOpens hs) := ⟨fun x ↦ isEmptyElim (x : M)⟩
    have : IsEmpty (ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle ((ι : _ → M) *ᵖ P) k) ℂ)) :=
      ⟨fun p ↦ isEmptyElim (p.proj : M)⟩
    -- Bundled form `⇑ι.toContMDiffMap *ᵖ P` on purpose: `HasDiscBundleEmbedding` above takes
    -- a bundled `C^∞` map, and its disc bundle is the pull-back in this form.
    have : IsEmpty (PowerBundle.discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) :=
      ⟨fun p ↦ isEmptyElim (p.val.proj : M)⟩
    have : IsEmpty (⊥ : TopologicalSpace.Opens M) := ⟨fun x ↦ isEmptyElim (x : M)⟩
    refine ⟨0, contMDiffOn_const, PowerBundle.hasDiscBundleEmbedding_def.2 ⟨⊥, .ofIsEmpty,
      fun b ↦ isEmptyElim (b : M),
      SmoothTwoForm.isSymplecticMap_iff.2 fun x ↦ isEmptyElim x,
      fun φ ↦ isEmptyElim (φ.proj : M), fun x ↦ isEmptyElim x⟩, PEmpty, inferInstance,
      inferInstance, IsManifold.empty _, inferInstance, inferInstance, 0, isEmptyElim,
      isEmptyElim, 0, ⟨isEmptyElim, continuous_of_discreteTopology⟩, .ofIsEmpty, .ofIsEmpty,
      ⟨.of_isEmpty, fun x ↦ isEmptyElim (x : PEmpty),
        SmoothTwoForm.isSymplecticMap_iff.2 fun x ↦ isEmptyElim (x : PEmpty),
        fun x ↦ isEmptyElim (x : PEmpty)⟩, fun x ↦ isEmptyElim (x : PEmpty),
      fun x ↦ isEmptyElim (x : PEmpty)⟩
  obtain ⟨U, hU, ε, hε, hgrad⟩ :=
    exists_forall_isGradientLike_neg_log_norm_comp_of_eval₂_eq_zeroSetPrimitive_sub hk hα hc D
      hs hdom hκ₁ hq
  obtain ⟨h, hh, hhU, hsmall, hfill, hΘ⟩ :=
    PowerBundle.exists_discBundleOpens_diffeomorph_compl_zeroSet hn hk hα hσ hc hασ D hs hdom hE
      hU hε
  refine ⟨h, hh, hΘ, ?_⟩
  obtain ⟨W, tW, cW, mW, t2W, kW, σW, Y, q, e, Ψ, T, H, hfill, hqΨ, hΨσ, hprim, hqe, hT, hH, hHb,
    hHi, hHY⟩ := hasCollapsingFilling_def.1 hfill
  -- `φ = -log ‖s ∘ q‖`, which is `-log ‖s ∘ Ψ‖` on the interior.
  set φ : W → ℝ := fun x ↦ -Real.log ‖s (q x)‖
  have hφΨ : (fun x : (𝓡∂ (n + 1)).interior W ↦ φ x) = fun x ↦ -Real.log ‖s (Ψ x)‖ := by
    funext x
    exact congrArg (fun y ↦ -Real.log ‖s y‖) (hqΨ x)
  have : T2Space ((𝓡∂ (n + 1)).interior W) := Ψ.toHomeomorph.isEmbedding.t2Space
  have hΨd := Ψ.isLocalDiffeomorph
  have hφMorse : IsMorse (𝓡 (n + 1)) fun x : (𝓡∂ (n + 1)).interior W ↦ φ x := by
    rw [hφΨ]
    exact (isMorse_neg_log_norm hs hmorse).comp_isLocalDiffeomorph hΨd
  -- `dΨ (Y x)` is `σ`-dual to the primitive `λ' = λ_s - dh` at `Ψ x`, for the restriction of `σ`
  -- to `nonzeroOpens hs`.
  have hYη (x : (𝓡∂ (n + 1)).interior W) (v : TangentSpace I (Ψ x)) :
      SmoothBundleForm.eval₂
          (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) (Ψ x)
          (mfderiv (𝓡 (n + 1)) I Ψ x (Y x)) v =
        (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
          ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
          (Ψ x) ![v] := by
    -- `Ψ^* λ'` is `ι_Y` of the restriction of `σ_W` to the interior, for the restriction of `Y`.
    have hη := hprim.trans (mpullback_interior Subtype.val
      (fun x : (𝓡∂ (n + 1)).interior W ↦ (Y x : TangentSpace (𝓡 (n + 1)) x)) Y σW.val
      fun x ↦ by
        -- The tangent spaces of the interior at `x` and of `W` at `↑x` are both the model
        -- space, which `rw` does not see through.
        rw [ModelWithCorners.mfderiv_subtypeVal_interior]
        exact ContinuousLinearMap.id_apply (Y x))
    rw [← SmoothForm.coe_mpullback _
      ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff] at hη
    exact (SmoothTwoForm.isSymplecticMapOn_univ.2 hΨσ).eval₂_mfderiv_eq_of_mpullback_eq
      (Set.mem_univ x) (congrFun hη x) ((hΨd x).isInvertible_mfderiv (by simp)).surjective v
  have hφY : IsGradientLike (fun x : (𝓡∂ (n + 1)).interior W ↦ φ x)
      fun x ↦ (Y x : EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [hφΨ]
    refine hgrad h hhU hsmall hΨd (fun x ↦ ?_) _ fun x v ↦ ?_
    · exact (hh.contMDiffAt ((nonzeroOpens hs).isOpen.mem_nhds (Ψ x).property)).mdifferentiableAt
        (by simp)
    · -- `Manifold.mfderiv_subtype_val_comp_apply` is stated for `Subtype.val ∘ Ψ` and a tangent
      -- vector of the interior, while the goal has `fun x ↦ (Ψ x : M)` and `Y x`, a tangent
      -- vector of `W`: `rw` does not find its pattern, so the equation is stated here first.
      have hd : mfderiv (𝓡 (n + 1)) I (fun x ↦ (Ψ x : M)) x (Y x) =
          mfderiv (𝓡 (n + 1)) I Ψ x (Y x) :=
        Manifold.mfderiv_subtype_val_comp_apply (f := Ψ) (Y x)
      rw [hd, ← SmoothForm.eval₂_mpullback_subtypeVal σ (Ψ x) _ v]
      refine (hYη x v).trans ?_
      rw [AddSubgroupClass.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
      congr 1
      refine (SmoothForm.mextDerivₗ_ofFunction_apply _ _ _).trans ?_
      rw [ContMDiffMap.coeFn_mk, mvfderiv_apply_eq_mfderiv_apply]
      exact Manifold.mfderiv_comp_subtype_val_apply _
  obtain ⟨f, c, hW, a, -, hfφ, hcrit⟩ := hfill.exists_isWeinsteinDomain_of_height hT hH
    (fun x hx ↦ hHb ⟨x, hx⟩) (fun x hx ↦ hHi ⟨x, hx⟩) hHY hφMorse.isGeneralizedMorse hφY
  -- The critical points of `f` on the interior lie in `{H < a}`, where `f = φ`.
  have hfMorse : IsMorse (𝓡 (n + 1)) fun x : (𝓡∂ (n + 1)).interior W ↦ f x :=
    hφMorse.of_forall_eventuallyEq (hW.contMDiff.comp (𝓡∂ (n + 1)).contMDiff_subtypeVal_interior)
      fun x hx ↦ Filter.eventually_of_mem ((isOpen_lt (hH.continuous.comp continuous_subtypeVal)
        continuous_const).mem_nhds (hcrit x hx)) fun y hy ↦ hfφ y hy
  refine ⟨W, tW, cW, mW, t2W, kW, σW, Y, f, c, q, e, Ψ, ⟨hW, hqΨ, hΨσ, hqe⟩, fun x ↦ ?_,
    fun x hx ↦ hfMorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx⟩
  -- `X' (Ψ x)` is the vector `σ`-dual to `λ'` at `Ψ x`, which `dΨ (Y x)` is by `hYη`.
  exact ((PowerBundle.correctedLiouvilleField_apply_eq_iff hα hs hσ' hh).2 (hYη x)).symm

/-- **The Weinstein domain of the complement of a zero set.** Let `M` be a closed
manifold of dimension `n + 1`, with `σ`, `J`, `α`, `k > 0` and `s` as in Giroux's Proposition 5
(`PowerBundle.exists_isStrongFilling_compl_zeroSet`), `Z` the zero set of `s` with inclusion
`ι = SmoothEmbedding.ofNormDbarLt …`, and `S` the bundle of unitary frames of
`PowerBundle (ι *ᵖ P) k` over `Z`. Assume moreover that `s` is
`κ`-quasiholomorphic for the metric of `(σ, J)` with `κ < 1`, and that every critical point of
`φ = -log ‖s‖` on the complement `nonzeroOpens hs` of `Z` is nondegenerate. Then there are a
compact Hausdorff manifold `W` with boundary, modelled on the half-space of dimension `n + 1`,
a two-form `σ_W`, a vector field `Y`, a function `f` and a real `c` with
`IsWeinsteinDomain σW Y f c`, a continuous map `q : W → M`, a diffeomorphism `e` of `∂W` onto
`S` and a diffeomorphism `Ψ` of the charted interior of `W` onto `nonzeroOpens hs` such that
* `q` is `Ψ` on the interior;
* `Ψ` pulls the restriction of `σ` back to that of `σ_W`;
* on the boundary, `q x` is the base point `ι (π (e x))` in `Z` of the frame `e x`.

That is, `IsWeinsteinCompactification σ σW Y f c q Ψ g` for `g x = ι (π (e x))`.

`W`, `σ_W`, `Y`, `q`, `e` and `Ψ` are those of Proposition 5 for a correction `h` small enough
that `Y` is gradient-like for `φ ∘ Ψ` on the interior, and `f` glues `φ ∘ q` there to the height
of the filling near `∂W`. -/
theorem exists_isWeinsteinDomain_compl_zeroSet {n : ℕ} (hn : finrank ℝ E = n + 1) (hk : 0 < k)
    (hα : IsCircleConnectionForm α) (hσ : σ.IsSymplectic) (hc : σ.Compatible J)
    (hασ : hα.curvature = -(2 * Real.pi) • σ)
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
    (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E)
    {κ : ℝ} (hκ₁ : κ < 1) (hq : letI := hc.riemannianBundle; IsQuasiholomorphic J α k κ s)
    (hmorse : ∀ x ∈ criticalPoints I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖),
      IsManifoldNondegenerateCriticalPoint I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖) x) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    let ι := SmoothEmbedding.ofNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
      (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : T2Space W) (_ : CompactSpace W)
      (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x)
      (f : W → ℝ) (c : ℝ) (q : C(W, M))
      (e : (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, (𝓘(ℝ, E').prod (𝓡 1))⟯
        ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((ι : _ → M) *ᵖ P) k) ℂ))
      (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ nonzeroOpens hs),
      IsWeinsteinCompactification σ σW Y f c q Ψ
        fun x ↦ ι (ManifoldTotalSpace.proj _ _ (e x)) := by
  obtain ⟨-, -, -, W, tW, cW, mW, t2W, kW, σW, Y, f, c, q, e, Ψ, hW, -, -⟩ :=
    exists_isWeinsteinDomain_and_hasDiscBundleEmbedding_compl_zeroSet hn hk hα hσ hc hασ D hs
      hdom hE hκ₁ hq hmorse
  exact ⟨W, tW, cW, mW, t2W, kW, σW, Y, f, c, q, e, Ψ, hW⟩

end SymplecticGeometry

end
