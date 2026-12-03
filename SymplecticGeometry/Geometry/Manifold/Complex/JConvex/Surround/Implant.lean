/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.NormalForm

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Interpolation

/-!
# The model handle function joined to the normal form near the attaching sphere

Let `M` be a Hausdorff complex manifold, `ι : ℝᵏ → M` a smooth embedding with totally real
tangent images and `Φ` a chart along it from `ℂᵏ × ℂᵐ`, holomorphic to order `N ≥ 2` along the
core, with `Φ ∘ modelDisc k m = ι`. Let `θ : M → ℝ` be smooth and equal to the model level
`modelLevel k m ∘ Φ.symm` on an open set `V₀` containing `ι '' sphere 0 1`, as
`SymplecticGeometry.IsJOrthogonallyAttached.exists_normalForm` gives it. This file changes `θ`
once more near the sphere, into a function `θ'` equal to `(1 + Ψst) ∘ Φ.symm` there, where
`Ψst = modelHandle k m 1 64` is the model handle function of the standard handle. This is the
second interpolation of Step 5 of the proof of Theorem 8.5 of Cieliebak–Eliashberg.

The model level is `1 + modelHandle k m 1 2` (`SymplecticGeometry.modelLevel_eq`), so it
differs from `1 + Ψst` by `-62 t`, with `(s, t) = shape p`; `t` vanishes with its differential
on the core `range (modelDisc k m)`. So `θ` and `(1 + Ψst) ∘ Φ.symm` have the same 1-jet at the
points `ι y` with `ι y ∈ V₀`, a neighbourhood of the sphere. Both are strictly plurisubharmonic
at the points of `ι '' sphere 0 1`: near them `θ` is the model level read through `Φ`, which
`exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_modelLevel_comp_modelChart_symm` covers, and
`exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm`
covers `(1 + Ψst) ∘ Φ.symm`.
The interpolation along a totally real submanifold,
`Manifold.IsSmoothEmbedding.exists_isManifoldStrictlyPlurisubharmonicAt_interpolate` (the route
of Proposition 3.26 of Cieliebak–Eliashberg), is applied to the disc `ι` itself with the compact
set `K = sphere 0 1`, with `O = Φ.target` and with `V₀` as the open set that contains the
change. It gives `θ'`, smooth on `Φ.target` and equal to `θ` near every point off a set inside
`Φ.target`, hence smooth on `M`.

## Main results

* `SymplecticGeometry.exists_interpolate_const_add_modelHandle_comp_symm`: open sets
  `V ⊆ W ⊆ V₀ ∩ Φ.target` about `ι '' sphere 0 1` and a smooth `θ'` equal to
  `(1 + Ψst) ∘ Φ.symm` on `V`, to `θ` near every point off `W`, between the two everywhere,
  and strictly plurisubharmonic and without critical points on `W`, if `θ` has no critical
  point on `ι '' sphere 0 1`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.26 and Step 5 of the proof of Theorem 8.5.
-/

public section

open Manifold Set Filter Metric TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {k m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {N : ℕ}

/-- **The model handle function joined to the normal form near the attaching sphere.** Let
`ι : ℝᵏ → M` be a smooth embedding with totally real tangent images into a Hausdorff complex
manifold, and `Φ` a smooth partial diffeomorphism from `ℂᵏ × ℂᵐ` to `M`, holomorphic to order
`N ≥ 2` along the core, with `range (modelDisc k m) ⊆ Φ.source` and `Φ ∘ modelDisc k m = ι`. Let
`θ : M → ℝ` be smooth, equal to `modelLevel k m ∘ Φ.symm` on an open set `V₀ ⊇ ι '' sphere 0 1`,
and without critical points on `ι '' sphere 0 1`. With `Ψst = modelHandle k m 1 64`, there are
open sets `V ⊆ W` with `ι '' sphere 0 1 ⊆ V` and `W ⊆ V₀ ∩ Φ.target`, and a smooth
`θ' : M → ℝ` equal to `(1 + Ψst) ∘ Φ.symm` on `V`, to `θ` near every point outside `W`, lying
between `θ` and `(1 + Ψst) ∘ Φ.symm` everywhere, and strictly plurisubharmonic and without
critical points at every point of `W`.

The interpolation along a totally real submanifold is applied to the disc `ι` with the compact
set `K = sphere 0 1`. -/
theorem exists_interpolate_const_add_modelHandle_comp_symm
    {ι : EuclideanSpace ℝ (Fin k) → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x).toLinearMap))
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hsrc : range (modelDisc k m) ⊆ Φ.source) (hval : ∀ x, Φ (modelDisc k m x) = ι x)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N)
    {V₀ : Set M} (hV₀ : IsOpen V₀) (hιV₀ : ι '' sphere 0 1 ⊆ V₀)
    {θ : M → ℝ} (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) (hθV₀ : EqOn θ (modelLevel k m ∘ Φ.symm) V₀)
    (hθc : ∀ x ∈ ι '' sphere 0 1, mvfderiv 𝓘(ℝ, E) θ x ≠ 0) :
    ∃ V W : Set M, IsOpen V ∧ IsOpen W ∧ ι '' sphere 0 1 ⊆ V ∧ V ⊆ W ∧ W ⊆ V₀ ∩ Φ.target ∧
      ∃ θ' : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ' ∧
        EqOn θ' ((fun p ↦ 1 + modelHandle k m 1 64 p) ∘ Φ.symm) V ∧
        (∀ x ∉ W, θ' =ᶠ[𝓝 x] θ) ∧
        (∀ x, min (θ x) (1 + modelHandle k m 1 64 (Φ.symm x)) ≤ θ' x ∧
          θ' x ≤ max (θ x) (1 + modelHandle k m 1 64 (Φ.symm x))) ∧
        (∀ x ∈ W, IsManifoldStrictlyPlurisubharmonicAt E θ' x) ∧
        (∀ x ∈ W, mvfderiv 𝓘(ℝ, E) θ' x ≠ 0) := by
  set ψ : M → ℝ := (fun p ↦ 1 + modelHandle k m 1 64 p) ∘ Φ.symm
  have hsph : Φ '' (modelDisc k m '' sphere 0 1) = ι '' sphere 0 1 := by
    rw [image_image]
    exact image_congr fun x _ ↦ hval x
  -- Both the model level and `1 + Ψst` are strictly plurisubharmonic through `Φ` near the sphere.
  obtain ⟨V₁, -, hV₁t, hsV₁, hψs⟩ :=
    exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm
      Φ hΦ hN (a := 1) (b := 64) (by norm_num) (by norm_num)
  obtain ⟨V₂, -, -, hsV₂, hlev⟩ :=
    exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_modelLevel_comp_modelChart_symm Φ hΦ hN
  rw [hsph] at hsV₁ hsV₂
  have hψsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Φ.target :=
    (contDiff_const.add (contDiff_modelHandle 1 64)).contMDiff.comp_contMDiffOn
      Φ.symm.contMDiffOn
  -- Near the points of `V₀`, `θ` is the model level read through `Φ`.
  have hθloc {x : M} (hx : x ∈ V₀) : θ =ᶠ[𝓝 x] modelLevel k m ∘ Φ.symm :=
    eventuallyEq_of_mem (hV₀.mem_nhds hx) hθV₀
  -- The 1-jets of `θ` and `ψ` agree at the points `ι y` of `V₀`.
  have hjet (y : EuclideanSpace ℝ (Fin k)) (hy : ι y ∈ V₀) :
      θ (ι y) = ψ (ι y) ∧ mvfderiv 𝓘(ℝ, E) θ (ι y) = mvfderiv 𝓘(ℝ, E) ψ (ι y) := by
    have hp : Φ.symm (ι y) = modelDisc k m y := hval y ▸ Φ.left_inv (hsrc (mem_range_self y))
    have hιt : ι y ∈ Φ.target := hval y ▸ Φ.map_source (hsrc (mem_range_self y))
    refine ⟨?_, ?_⟩
    · rw [hθV₀ hy, Function.comp_apply, hp]
      simp only [ψ, Function.comp_apply, hp, modelLevel_modelDisc, modelHandle_modelDisc]
      ring
    -- On the core, `t` and its differential vanish, so the two differentials agree.
    have hfd : fderiv ℝ (modelLevel k m) (modelDisc k m y) =
        fderiv ℝ (fun p ↦ 1 + modelHandle k m 1 64 p) (modelDisc k m y) := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [fderiv_modelLevel_apply, fderiv_const_add, fderiv_modelHandle_apply]
      simp
    rw [(hθloc hy).mvfderiv_eq]
    ext v
    rw [mvfderiv_comp_apply_of_eq (ι y)
        (((contDiff_modelLevel (n := 1)).differentiable one_ne_zero _).mdifferentiableAt)
        (Φ.symm.mdifferentiableAt (by simp) hιt) hp,
      mvfderiv_comp_apply_of_eq (ι y)
        (((contDiff_const.add (contDiff_modelHandle (n := 1) 1 64)).differentiable
          one_ne_zero _).mdifferentiableAt)
        (Φ.symm.mdifferentiableAt (by simp) hιt) hp]
    refine (mvfderiv_eq_fderiv_apply _ _ _).trans
      (Eq.trans ?_ (mvfderiv_eq_fderiv_apply _ _ _).symm)
    rw [hfd]
  have hιt : ι '' sphere 0 1 ⊆ Φ.target := hsV₁.trans hV₁t
  obtain ⟨V, W, hV, hW, hKV, hVW, hWV₀, θ', hθ'O, hθ'ψ, hθ'θ, hθ's, hθ'b, hθ'c⟩ :=
    hι.exists_isManifoldStrictlyPlurisubharmonicAt_interpolate (isCompact_sphere 0 1)
      (fun y _ ↦ hιR y) Φ.open_target hιt hθ.contMDiffOn hψsm
      (fun x hx ↦ (hlev x (hsV₂ hx)).congr_of_eventuallyEq (hθloc (hιV₀ hx)))
      (fun x hx ↦ hψs 1 x (hsV₁ hx))
      (eventually_of_mem ((hV₀.preimage hι.contMDiff.continuous).mem_nhdsSet.2
        fun y hy ↦ hιV₀ ⟨y, hy, rfl⟩) hjet) hV₀ hιV₀
  refine ⟨V, W, hV, hW, hKV, hVW, hWV₀, θ', fun x ↦ ?_, hθ'ψ, hθ'θ, hθ'b, hθ's, hθ'c hθc⟩
  by_cases hx : x ∈ Φ.target
  · exact hθ'O.contMDiffAt (Φ.open_target.mem_nhds hx)
  · exact (hθ x).congr_of_eventuallyEq (hθ'θ x fun hxW ↦ hx (hWV₀ hxW).2)

end SymplecticGeometry

end
