/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Chart
public import TauCeti.Geometry.Manifold.Morse.Hessian

import Mathlib.Analysis.InnerProductSpace.Calculus
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Opposite.Core
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Radial
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# A Stein germ read through the chart along the disc

Let `Φ : ℂᵏ × ℂᵐ → M` be a chart along a disc `ι : F → M`, holomorphic to order `N ≥ 1` along the
core, with `Φ ∘ ι₀ = ι ∘ L ∘ σ` for the model disc `ι₀ = modelDisc k m`, a linear isometry
`L : ℝᵏ ≃ F` and a diffeomorphism `σ x = τ x • x` of `ℝᵏ` with `τ = 1` near `0`, as
`SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` gives them. Let
`φ : M → ℝ` be `C²` on an open `D ⊇ ι '' ball 0 r`, `1 < r`, equal to `φ (ι 0) (1 - ‖x‖²)` at
`ι x`, with `0 < φ (ι 0)` and a critical point at `ι 0` whose critical Hessian is negative
definite on the tangent image `T` of `ι` at `0`, positive definite on the real span `N` of
`i • T` and a complex subspace `C` that contains the image of `0 × ℂᵐ` under `dΦ 0`, and zero on
`T × N`. This file shows that `g = φ ∘ Φ` then has, on `Φ.source ∩ Φ ⁻¹' D`, the properties that
`SymplecticGeometry.exists_isOpen_fderiv_ne_neg_smul` asks of it, and applies that theorem to it.

## Main results

* `SymplecticGeometry.mfderiv_apply_modelDisc_eq_mfderiv_apply`: `dΦ 0 (ι₀ x) = dι 0 (L x)`,
  since `Φ ∘ ι₀ = ι ∘ L` near `0`.
* `SymplecticGeometry.IsHolomorphicToOrderAlongCore.fderiv_fderiv_comp_signs`: the three sign
  conditions on the second derivative of `g` at `0`, from Tau Ceti's
  `TauCeti.criticalHessian_comp_apply`, because `dΦ 0` maps `ℝᵏ × 0` into `T`, commutes with `i`
  there, and maps `0 × ℂᵐ` into `C`.
* `SymplecticGeometry.fderiv_comp_modelDisc_apply_self_neg`: along the core,
  `dg (ι₀ x) (ι₀ x) = -2 φ (ι 0) τ x (τ x + dτ_x x) ‖x‖² < 0` for `x ≠ 0` with `‖σ x‖ < r`, using
  `SymplecticGeometry.add_fderiv_apply_self_pos_of_injective`.
* `SymplecticGeometry.IsHolomorphicToOrderAlongCore.exists_isOpen_fderiv_ne_neg_smul_comp`:
  with these, and with `g` of class `C²` on the open set `Φ.source ∩ Φ ⁻¹' D` around the core and
  `dg 0 = 0` (Tau Ceti's `IsLocalDiffeomorphAt.mem_criticalPoints_comp_iff`),
  `exists_isOpen_fderiv_ne_neg_smul` gives an open `G` around the core, inside
  `Φ.source ∩ Φ ⁻¹' D`, on which `dΨ p` is never a negative multiple of `dg p` away from `0`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Theorem 8.5 and Proposition 3.26
-/

public section

open Manifold Set Filter Metric TauCeti
open scoped ContDiff Topology Pointwise

namespace SymplecticGeometry

variable {k m : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The differential of the chart along the disc at the centre.** Let `Φ` be a partial
diffeomorphism defined at `0` with `Φ ∘ ι₀ = ι ∘ L ∘ σ`, where `σ x = τ x • x` and `τ = 1` near
`0`. Then `dΦ 0 (ι₀ x) = dι 0 (L x)` for every `x`. -/
theorem mfderiv_apply_modelDisc_eq_mfderiv_apply
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (h0 : 0 ∈ Φ.source) {ι : F → M} {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F}
    {τ : EuclideanSpace ℝ (Fin k) → ℝ} {σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hτ0 : τ =ᶠ[𝓝 0] 1) (hστ : ∀ x, σ x = τ x • x)
    (hval : ∀ x, Φ (modelDisc k m x) = ι (L (σ x))) (x : EuclideanSpace ℝ (Fin k)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ 0
        (modelDisc k m x) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0 (L x) := by
  set G : F →L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) :=
    (modelDisc k m).comp (L.symm.toContinuousLinearEquiv : F →L[ℝ] EuclideanSpace ℝ (Fin k))
  -- Near `0`, `σ` is the identity, so `ι = Φ ∘ ι₀ ∘ L⁻¹` there.
  have hιG : ι =ᶠ[𝓝 0] Φ ∘ G := by
    have : ∀ᶠ y in 𝓝 (0 : F), τ (L.symm y) = 1 :=
      (L.symm.continuous.tendsto' 0 0 (map_zero _)).eventually hτ0
    filter_upwards [this] with y hy
    simp [G, hval, hστ, hy]
  have hΦd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) Φ (G 0) := by
    rw [map_zero]
    exact Φ.mdifferentiableAt (by simp) h0
  have hd := (hΦd.hasMFDerivAt.comp 0 G.hasMFDerivAt).congr_of_eventuallyEq hιG
  rw [hd.mfderiv, map_zero]
  -- `tangentSpaceCast` is the identity, by definition, so the right side is `dΦ 0 (G (L x))`.
  exact (congrArg _ (by simp [G] : modelDisc k m x = G (L x))).trans rfl

/-- **The second derivative at the centre of a germ read through the chart.** Let `Φ` be
holomorphic to order `N ≥ 1` along the core, with `Φ ∘ ι₀ = ι ∘ L ∘ σ`, `σ x = τ x • x`, `τ = 1`
near `0`, and `dΦ 0` mapping `0 × ℂᵐ` into a complex subspace `C`. Let `φ` be `C²` at `ι 0`,
with a critical point there whose critical Hessian `H` is negative definite on the tangent image
`T` of `ι` at `0`, positive definite on the real span `N` of `i • T` and `C`, and zero on
`T × N`. Then the second derivative `Q` of `φ ∘ Φ` at `0` is negative definite on the image of
`ι₀`, positive definite on the kernel of `π₀`, and `Q (ι₀ x) y = 0` for `y` in that kernel. -/
theorem IsHolomorphicToOrderAlongCore.fderiv_fderiv_comp_signs {N : ℕ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 1 ≤ N) {ι : F → M}
    {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F} {τ : EuclideanSpace ℝ (Fin k) → ℝ}
    {σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hτ0 : τ =ᶠ[𝓝 0] 1) (hστ : ∀ x, σ x = τ x • x)
    (hval : ∀ x, Φ (modelDisc k m x) = ι (L (σ x))) {C : Submodule ℂ E}
    (hC : ∀ w, mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ 0
      (0, w) ∈ C)
    {φ : M → ℝ} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ (ι 0))
    (hcrit : ι 0 ∈ criticalPoints 𝓘(ℝ, E) φ)
    (hT : ((-(criticalHessian 𝓘(ℝ, E) φ (ι 0)).toBilinForm.toQuadraticMap).restrict
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap)).PosDef)
    (hNpos : ((criticalHessian 𝓘(ℝ, E) φ (ι 0)).toBilinForm.toQuadraticMap.restrict
      (Submodule.span ℝ
        (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E) ∪ (C : Set E)))).PosDef)
    (hTN : ∀ v ∈ range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0),
      ∀ w ∈ Submodule.span ℝ
        (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E) ∪ (C : Set E)),
        criticalHessian 𝓘(ℝ, E) φ (ι 0) v w = 0) :
    (∀ x, x ≠ 0 → fderiv ℝ (fderiv ℝ (φ ∘ Φ)) 0 (modelDisc k m x) (modelDisc k m x) < 0) ∧
    (∀ y, modelDiscProj k m y = 0 → y ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (φ ∘ Φ)) 0 y y) ∧
    (∀ x y, modelDiscProj k m y = 0 →
      fderiv ℝ (fderiv ℝ (φ ∘ Φ)) 0 (modelDisc k m x) y = 0) := by
  set A : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ 0
  have h0core : (0 : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ∈
      range (modelDisc k m) := ⟨0, map_zero _⟩
  have h0 := hΦ.range_modelDisc_subset_source h0core
  have hι0 : Φ 0 = ι 0 := by simpa [hστ] using hval 0
  -- The second derivative of `φ ∘ Φ` at `0` is `H` on the images under `A = dΦ 0`.
  have hQ (u w) : fderiv ℝ (fderiv ℝ (φ ∘ Φ)) 0 u w =
      criticalHessian 𝓘(ℝ, E) φ (ι 0) (A u) (A w) := by
    have := criticalHessian_comp_apply hι0 hφ
      ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds h0)).of_le (by simp)) hcrit u w
    rwa [criticalHessian_modelSpace] at this
  have hAinj : Function.Injective A := fun u v huv ↦ by
    rw [← Φ.mfderiv_symm_apply_mfderiv_apply (by simp) h0 u,
      ← Φ.mfderiv_symm_apply_mfderiv_apply (by simp) h0 v]
    exact congrArg _ huv
  have hAT (x) : A (modelDisc k m x) ∈ range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) :=
    ⟨L x, (mfderiv_apply_modelDisc_eq_mfderiv_apply h0 hτ0 hστ hval x).symm⟩
  -- `A` maps the kernel of `π₀` into `N`: a point of it is `i • ι₀ b + (0, w)`.
  have hAN (y) (hy : modelDiscProj k m y = 0) : A y ∈ Submodule.span ℝ
      (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E) ∪ (C : Set E)) := by
    set b := modelDiscProj k m (-(Complex.I • y))
    have hre (j) : (y.1 j).re = 0 := by simpa using congrArg (· j) hy
    have hyb : y = Complex.I • modelDisc k m b + (0, y.2) := by
      ext j
      · apply Complex.ext <;> simp [b, modelDisc_apply, hre]
      · simp
    have hA : A y = A (Complex.I • modelDisc k m b) + A (0, y.2) := by
      rw [congrArg A hyb]
      exact A.map_add (Complex.I • modelDisc k m b) ((0, y.2) : EuclideanSpace ℂ (Fin k) × _)
    have hAI : A (Complex.I • modelDisc k m b) = Complex.I • A (modelDisc k m b) :=
      hΦ.mfderiv_apply_I_smul hN h0core _
    rw [hA, hAI]
    exact add_mem (Submodule.subset_span (Or.inl (smul_mem_smul_set (hAT b))))
      (Submodule.subset_span (Or.inr (hC _)))
  refine ⟨fun x hx ↦ ?_, fun y hy hy0 ↦ ?_, fun x y hy ↦ ?_⟩
  · have hx' : A (modelDisc k m x) ≠ 0 := fun h ↦ hx <| by
      rw [← norm_eq_zero, ← norm_modelDisc (m := m), norm_eq_zero]
      exact hAinj (h.trans (map_zero A).symm)
    have := hT ⟨A (modelDisc k m x), hAT x⟩ (fun h ↦ hx' (congrArg Subtype.val h))
    rw [hQ]
    simp only [QuadraticMap.restrict_apply] at this
    exact neg_pos.1 this
  · have hy' : A y ≠ 0 := fun h ↦ hy0 (hAinj (h.trans (map_zero A).symm))
    have := hNpos ⟨A y, hAN y hy⟩ (fun h ↦ hy' (congrArg Subtype.val h))
    rw [hQ]
    simp only [QuadraticMap.restrict_apply] at this
    exact this
  · rw [hQ]
    exact hTN _ (hAT x) _ (hAN y hy)

/-- **The radial derivative of a germ along the core.** Let `Φ ∘ ι₀ = ι ∘ L ∘ σ` for a linear
isometry `L` and a diffeomorphism `σ x = τ x • x` of `ℝᵏ` with `τ` of class `C¹` and positive,
and let `φ (ι x) = φ (ι 0) (1 - ‖x‖²)` on `ball 0 r` with `0 < φ (ι 0)`. If `φ ∘ Φ` is
differentiable at `ι₀ x` for some `x ≠ 0` with `‖σ x‖ < r`, then its radial derivative
`d(φ ∘ Φ) (ι₀ x) (ι₀ x)` is negative. -/
theorem fderiv_comp_modelDisc_apply_self_neg
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    {ι : F → M} {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F} {τ : EuclideanSpace ℝ (Fin k) → ℝ}
    {σ : EuclideanSpace ℝ (Fin k) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k)}
    (hτ : ContDiff ℝ 1 τ) (hτpos : ∀ x, 0 < τ x) (hστ : ∀ x, σ x = τ x • x)
    (hval : ∀ x, Φ (modelDisc k m x) = ι (L (σ x))) {φ : M → ℝ} {r : ℝ}
    (hφι : ∀ x ∈ ball (0 : F) r, φ (ι x) = φ (ι 0) * (1 - ‖x‖ ^ 2)) (hφ0 : 0 < φ (ι 0))
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ≠ 0) (hσx : ‖σ x‖ < r)
    (hg : DifferentiableAt ℝ (φ ∘ Φ) (modelDisc k m x)) :
    fderiv ℝ (φ ∘ Φ) (modelDisc k m x) (modelDisc k m x) < 0 := by
  set c := φ (ι 0)
  have hτx : DifferentiableAt ℝ τ x := hτ.differentiable one_ne_zero x
  -- Near `x`, `φ ∘ Φ ∘ ι₀ = c (1 - ‖τ y • y‖²)`.
  have heq : (φ ∘ Φ) ∘ modelDisc k m =ᶠ[𝓝 x] fun y ↦ c * (1 - ‖τ y • y‖ ^ 2) := by
    have : ∀ᶠ y in 𝓝 x, ‖σ y‖ < r :=
      (continuous_norm.comp σ.continuous).continuousAt.eventually_lt continuousAt_const hσx
    filter_upwards [this] with y hy
    have hy' : L (σ y) ∈ ball (0 : F) r := by simpa using hy
    rw [Function.comp_apply, Function.comp_apply, hval, hφι _ hy', LinearIsometryEquiv.norm_map,
      hστ]
  have h₁ := (((hasFDerivAt_smul_self hτx).norm_sq).const_sub 1).const_mul c
  have h₂ := hg.hasFDerivAt.comp x (modelDisc k m).hasFDerivAt
  have h₃ := congrArg (· x) (h₂.unique (h₁.congr_of_eventuallyEq heq))
  simp only [ContinuousLinearMap.comp_apply] at h₃
  rw [h₃]
  -- The differential of `σ` at `x` is injective, so `0 < τ x + dτ_x x`.
  have hσf : (fun y ↦ τ y • y) = σ := funext fun y ↦ (hστ y).symm
  have hpos := add_fderiv_apply_self_pos_of_injective hτ.continuous hτx (hσf ▸ σ.injective)
    (by
      have h : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
          𝓘(ℝ, EuclideanSpace ℝ (Fin k)) σ x) := by
        rw [← σ.mfderivToContinuousLinearEquiv_coe (by simp)]
        exact (σ.mfderivToContinuousLinearEquiv (by simp) x).injective
      rw [mfderiv_eq_fderiv] at h
      rw [hσf]
      -- `NormedSpace.fromTangentSpace` is the identity of the model space, by definition.
      exact h) (hτpos x)
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  simp only [smul_apply, neg_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, norm_smul, Real.norm_of_nonneg (hτpos x).le, mul_pow,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have := mul_pos (mul_pos hφ0 (hτpos x)) (mul_pos hpos hx2)
  nlinarith

/-- **Opposite differentials near the core, for a germ read through the chart.** Let `Φ` be
holomorphic to order `N ≥ 1` along the core, with `Φ ∘ ι₀ = ι ∘ L ∘ σ` for a linear isometry
`L` and a diffeomorphism `σ x = τ x • x` of `ℝᵏ` that maps the closed unit ball into itself,
with `τ` of class `C¹`, positive and equal to `1` near `0`, and with `dΦ 0` mapping `0 × ℂᵐ`
into a complex subspace `C`. Let `φ` be `C²` on an open `D ⊇ ι '' ball 0 r`, `1 < r`, with
`φ (ι x) = φ (ι 0) (1 - ‖x‖²)` on `ball 0 r`, `0 < φ (ι 0)`, and a critical point at `ι 0` whose
critical Hessian `H` is negative definite on the tangent image `T` of `ι` at `0`, positive
definite on the real span `N` of `i • T` and `C`, and zero on `T × N`. Then there is an open `G`
with `ι₀ '' closedBall 0 1 ⊆ G ⊆ Φ.source ∩ Φ ⁻¹' D` such that, for every `Ψ : ℂᵏ × ℂᵐ → ℝ`
with `dΨ p (ι₀ (π₀ p)) ≤ 0` for all `p` and `dΨ p (p - ι₀ (π₀ p)) > 0` at the `p` whose shape
coordinates `(s, t)` have `s ≤ 1` and `0 < t`, the differential `dΨ p` is not
`-μ • d(φ ∘ Φ) p` for any `p ∈ G \ {0}` and `μ > 0`. -/
theorem IsHolomorphicToOrderAlongCore.exists_isOpen_fderiv_ne_neg_smul_comp {N : ℕ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 1 ≤ N) {ι : F → M}
    {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F} {τ : EuclideanSpace ℝ (Fin k) → ℝ}
    {σ : EuclideanSpace ℝ (Fin k) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k)}
    (hτ : ContDiff ℝ 1 τ) (hτpos : ∀ x, 0 < τ x) (hτ0 : τ =ᶠ[𝓝 0] 1)
    (hστ : ∀ x, σ x = τ x • x) (hσ : MapsTo σ (closedBall 0 1) (closedBall 0 1))
    (hval : ∀ x, Φ (modelDisc k m x) = ι (L (σ x))) {C : Submodule ℂ E}
    (hC : ∀ w, mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ 0
      (0, w) ∈ C)
    {φ : M → ℝ} {D : Set M} (hD : IsOpen D) (hφD : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 2 φ D) {r : ℝ}
    (hr : 1 < r) (hιD : ι '' ball 0 r ⊆ D)
    (hφι : ∀ x ∈ ball (0 : F) r, φ (ι x) = φ (ι 0) * (1 - ‖x‖ ^ 2)) (hφ0 : 0 < φ (ι 0))
    (hcrit : ι 0 ∈ criticalPoints 𝓘(ℝ, E) φ)
    (hT : ((-(criticalHessian 𝓘(ℝ, E) φ (ι 0)).toBilinForm.toQuadraticMap).restrict
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap)).PosDef)
    (hNpos : ((criticalHessian 𝓘(ℝ, E) φ (ι 0)).toBilinForm.toQuadraticMap.restrict
      (Submodule.span ℝ
        (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E) ∪ (C : Set E)))).PosDef)
    (hTN : ∀ v ∈ range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0),
      ∀ w ∈ Submodule.span ℝ
        (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E) ∪ (C : Set E)),
        criticalHessian 𝓘(ℝ, E) φ (ι 0) v w = 0) :
    ∃ G, IsOpen G ∧ modelDisc k m '' closedBall 0 1 ⊆ G ∧ G ⊆ Φ.source ∩ Φ ⁻¹' D ∧
      ∀ Ψ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ,
        (∀ p, fderiv ℝ Ψ p (modelDisc k m (modelDiscProj k m p)) ≤ 0) →
        (∀ p, (shape p).1 ≤ 1 → 0 < (shape p).2 →
          0 < fderiv ℝ Ψ p (p - modelDisc k m (modelDiscProj k m p))) →
        ∀ p ∈ G, p ≠ 0 → ∀ μ : ℝ, 0 < μ → fderiv ℝ Ψ p ≠ -μ • fderiv ℝ (φ ∘ Φ) p := by
  set O := Φ.source ∩ Φ ⁻¹' D
  have hO : IsOpen O := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hD
  -- The core of the closed disc lies in `O`, as `Φ (ι₀ x) = ι (L (σ x))` with `‖σ x‖ ≤ 1`.
  have hσr {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ closedBall 0 1) : ‖σ x‖ < r :=
    (mem_closedBall_zero_iff.1 (hσ hx)).trans_lt hr
  have hDO : modelDisc k m '' closedBall 0 1 ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hΦ.range_modelDisc_subset_source ⟨x, rfl⟩, ?_⟩
    rw [mem_preimage, hval]
    exact hιD ⟨L (σ x), by simpa using hσr hx, rfl⟩
  have hgO : ContDiffOn ℝ 2 (φ ∘ Φ) O := contMDiffOn_iff_contDiffOn.1
    (hφD.comp ((Φ.contMDiffOn.of_le (by simp)).mono inter_subset_left) fun _ hp ↦ hp.2)
  have h0 := hΦ.range_modelDisc_subset_source ⟨0, map_zero _⟩
  have hι0 : Φ 0 = ι 0 := by simpa [hστ] using hval 0
  have hg0 : fderiv ℝ (φ ∘ Φ) 0 = 0 := mem_criticalPoints_iff_fderiv_eq_zero.1
    (((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ h0).mem_criticalPoints_comp_iff
      (by simp)).2 (hι0 ▸ hcrit))
  have hφι0 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ (ι 0) :=
    hφD.contMDiffAt (hD.mem_nhds (hιD ⟨0, mem_ball_self (by linarith), rfl⟩))
  obtain ⟨hneg, hpos, hzero⟩ :=
    hΦ.fderiv_fderiv_comp_signs hN hτ0 hστ hval hC hφι0 hcrit hT hNpos hTN
  obtain ⟨G, hG, hDG, hGΨ⟩ := exists_isOpen_fderiv_ne_neg_smul hO hDO hgO hg0 hneg hpos hzero
    fun x hx hx0 ↦ fderiv_comp_modelDisc_apply_self_neg hτ hτpos hστ hval hφι hφ0 hx0 (hσr hx)
      ((hgO.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hDO ⟨x, hx, rfl⟩)))
  exact ⟨G ∩ O, hG.inter hO, subset_inter hDG hDO, inter_subset_right,
    fun Ψ hΨX hΨY p hp ↦ hGΨ Ψ hΨX hΨY p hp.1⟩

end SymplecticGeometry

end
