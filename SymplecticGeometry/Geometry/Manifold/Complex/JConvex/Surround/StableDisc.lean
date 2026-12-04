/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Chart
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ChartLeviForm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# The Stein gradient of the surrounding is tangent to the disc

Let `ψ` be a smooth real function on a complex manifold `M` that, near an attached disc
`ι '' closedBall 0 1`, is a reparametrization `g ∘ Ψ ∘ Φ.symm` of the model handle function
`Ψ = modelHandle k m a b` read through a chart `Φ : ℂᵏ × ℂᵐ → M` holomorphic to order `N ≥ 2`
along the core, with `Φ ∘ ι₀ = ι ∘ L ∘ σ` for the model disc `ι₀ = modelDisc k m`, a linear
isometry `L` and a diffeomorphism `σ`. This is what
`SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` gives for the
J-convex surrounding. This file shows that at every point of the disc where `ψ` is strictly
plurisubharmonic, the Liouville field `dCLiouvilleField ψ`, the gradient of `ψ` for the metric
`ω_ψ(·, J ·)`, is tangent to the disc.

At a core point `p₀ = ι₀ z`, put `T = DΦ(ℝᵏ × 0)` and `N = DΦ(iℝᵏ × ℂᵐ)`, the images of the two
complementary subspaces of `SymplecticGeometry.isCompl_range_modelDisc_ker_modelDiscProj`. Then
`T + N` is the whole tangent space, since `DΦ` is invertible. The differential of `ψ` vanishes
on `N`, since that of `Ψ` vanishes on `iℝᵏ × ℂᵐ` along the core
(`SymplecticGeometry.fderiv_modelHandle_modelDisc_apply_eq_zero`). By
`SymplecticGeometry.mextDerivₗ_covectorComplexStructure_apply_toEndomorphism`,
`ω_ψ(u, J n) = 4 Re L_ψ(u, n)`, and at a core point the chart carries the Levi form exactly
(`SymplecticGeometry.manifoldLeviForm_comp_symm_mfderiv_apply_of_mem_range`), so that
`Re L_ψ(DΦ v, DΦ w) = Re L_{g ∘ Ψ}(v, w)`, which vanishes for `v ∈ ℝᵏ × 0` and `w ∈ iℝᵏ × ℂᵐ`
(`SymplecticGeometry.re_leviForm_comp_modelHandle_modelDisc_apply_eq_zero`). The criterion
`SymplecticGeometry.dCLiouvilleField_mem_of_codisjoint` then puts the Liouville field in `T`.
Finally `T` lies in the tangent space of the disc at `Φ p₀`, by the chain rule applied to
`Φ ∘ ι₀ = ι ∘ L ∘ σ`.

## Main results

* `SymplecticGeometry.mvfderiv_map_mfderiv_ker_modelDiscProj_eq_zero`: at a core point
  `Φ (ι₀ z)`, the differential of `ψ` vanishes on `DΦ(iℝᵏ × ℂᵐ)`.
* `SymplecticGeometry.dCLiouvilleField_mem_map_mfderiv_range_modelDisc`: at a core point
  `Φ (ι₀ z)`, the Liouville field lies in `DΦ(ℝᵏ × 0)`.
* `SymplecticGeometry.dCLiouvilleField_mem_range_mfderiv_of_eventuallyEq_comp_symm`: the
  tangency at a single point `ι x`, under hypotheses at that point only, which the data of
  `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` meet on a
  neighbourhood of the closed disc.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Step 5 of the proof of Theorem 8.5.
-/

public section

open Manifold Set Filter Metric TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k m : ℕ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- **The differential of a function read through the chart along a disc kills the complementary
directions at the core.** Let `Φ : ℂᵏ × ℂᵐ → M` be a smooth partial diffeomorphism holomorphic to
some order along the core `ι₀ (ℝᵏ)`, for the model disc `ι₀ = modelDisc k m`. Let `ψ : M → ℝ` be
equal near `Φ (ι₀ z)` to `g ∘ modelHandle k m a b ∘ Φ.symm`, for `g : ℝ → ℝ` differentiable at
the value of the model handle function at `ι₀ z`. Then the differential of `ψ` at `Φ (ι₀ z)`
vanishes on the image of `iℝᵏ × ℂᵐ`, the kernel of `modelDiscProj k m`, under the differential
of `Φ` at `ι₀ z`. -/
theorem mvfderiv_map_mfderiv_ker_modelDiscProj_eq_zero {N : ℕ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) {z : EuclideanSpace ℝ (Fin k)} {ψ : M → ℝ}
    {g : ℝ → ℝ} {a b : ℝ} (hg : DifferentiableAt ℝ g (modelHandle k m a b (modelDisc k m z)))
    (hψg : ψ =ᶠ[𝓝 (Φ (modelDisc k m z))] g ∘ modelHandle k m a b ∘ Φ.symm) :
    ∀ n ∈ (LinearMap.ker (modelDiscProj k m).toLinearMap).map
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ
          (modelDisc k m z)).toLinearMap,
      mvfderiv 𝓘(ℝ, E) ψ (Φ (modelDisc k m z)) n = 0 := by
  set p₀ := modelDisc k m z
  have hsrc : p₀ ∈ Φ.source := hΦ.range_modelDisc_subset_source ⟨z, rfl⟩
  have hΨd : DifferentiableAt ℝ (modelHandle k m a b) p₀ :=
    (contDiff_modelHandle (n := 1) a b).differentiable one_ne_zero p₀
  rintro _ ⟨n, hn, rfl⟩
  rw [hψg.mvfderiv_eq, ← Function.comp_assoc, mvfderiv_comp_apply_of_eq (Φ p₀)
    (hg.comp p₀ hΨd).mdifferentiableAt (Φ.symm.mdifferentiableAt (by simp)
      (Φ.map_source hsrc)) (Φ.left_inv hsrc), ContinuousLinearMap.coe_coe,
    Φ.mfderiv_symm_apply_mfderiv_apply (by simp) hsrc, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_eq_fderiv]
  -- `n` is a tangent vector at `p₀`; restate the claim for vectors of the model space.
  have h₀ (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      (hv : v ∈ LinearMap.ker (modelDiscProj k m).toLinearMap) :
      fderiv ℝ (g ∘ modelHandle k m a b) p₀ v = 0 := by
    rw [fderiv_comp p₀ hg hΨd, ContinuousLinearMap.comp_apply,
      fderiv_modelHandle_modelDisc_apply_eq_zero a b z hv, map_zero]
  exact h₀ n hn

/-- **The Liouville field of a function read through the chart along a disc, at a point of the
core.** Let `Φ : ℂᵏ × ℂᵐ → M` be a smooth partial diffeomorphism holomorphic to order `N ≥ 2` along
the core `ι₀ (ℝᵏ)`, for the model disc `ι₀ = modelDisc k m`. Let `ψ` be a smooth real function on
`M`, strictly plurisubharmonic at `Φ (ι₀ z)` and equal near that point to
`g ∘ modelHandle k m a b ∘ Φ.symm`, for `g : ℝ → ℝ` that is `C²` at the value of the model handle
function at `ι₀ z`. Then the Liouville field of `ψ` at `Φ (ι₀ z)` lies in the image of `ℝᵏ × 0`
under the differential of `Φ` at `ι₀ z`. -/
theorem dCLiouvilleField_mem_map_mfderiv_range_modelDisc {N : ℕ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N) {z : EuclideanSpace ℝ (Fin k)}
    {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hψ : IsManifoldStrictlyPlurisubharmonicAt E ψ (Φ (modelDisc k m z)))
    {g : ℝ → ℝ} {a b : ℝ} (hg : ContDiffAt ℝ 2 g (modelHandle k m a b (modelDisc k m z)))
    (hψg : ψ =ᶠ[𝓝 (Φ (modelDisc k m z))] g ∘ modelHandle k m a b ∘ Φ.symm) :
    dCLiouvilleField ψ (Φ (modelDisc k m z)) ∈
      (LinearMap.range (modelDisc k m).toLinearMap).map
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) Φ
          (modelDisc k m z)).toLinearMap := by
  set p₀ := modelDisc k m z
  have hp₀ : p₀ ∈ range (modelDisc k m) := ⟨z, rfl⟩
  have hgΨ : ContDiffAt ℝ 2 (g ∘ modelHandle k m a b) p₀ :=
    hg.comp p₀ (contDiff_modelHandle a b).contDiffAt
  -- `T + N` is the whole tangent space, for `T` and `N` the images under `DΦ` of `ℝᵏ × 0` and of
  -- `iℝᵏ × ℂᵐ`, as `DΦ` is invertible.
  have hTN := Submodule.codisjoint_map
    (Φ.isInvertible_mfderiv (by simp) (hΦ.range_modelDisc_subset_source hp₀)).surjective
    isCompl_range_modelDisc_ker_modelDiscProj.codisjoint
  refine dCLiouvilleField_mem_of_codisjoint hψ hTN
    (mvfderiv_map_mfderiv_ker_modelDiscProj_eq_zero hΦ (hg.differentiableAt two_ne_zero) hψg) ?_
  -- `ω_ψ(u, J n) = 4 Re L_ψ(u, n)`, and at a core point the chart carries the Levi form.
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩ _ ⟨n, hn, rfl⟩
  rw [mextDerivₗ_covectorComplexStructure_apply_toEndomorphism,
    manifoldLeviForm_congr_of_eventuallyEq hψg, ← Function.comp_assoc,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  refine (congrArg (fun c : ℂ ↦ 4 * c.re)
    (manifoldLeviForm_comp_symm_mfderiv_apply_of_mem_range Φ hΦ hN hp₀ hgΨ
      (modelDisc k m w) n)).trans ?_
  rw [re_leviForm_comp_modelHandle_modelDisc_apply_eq_zero a b w z hg hn, mul_zero]

/-- **The Stein gradient of the surrounding is tangent to the disc.** Let `Φ : ℂᵏ × ℂᵐ → M` be a
smooth partial diffeomorphism holomorphic to order `N ≥ 2` along the core, and `ι : F → M` a map
with `Φ (ι₀ y) = ι (L (σ y))` for all `y`, for the model disc `ι₀ = modelDisc k m`, a linear
isometry equivalence `L : ℝᵏ ≃ F` and a diffeomorphism `σ` of `ℝᵏ`. Let `x : F` be a point at
which `ι` is differentiable, and `ψ` a smooth real function on `M`, strictly plurisubharmonic at
`ι x` and equal near `ι x` to `g ∘ modelHandle k m a b ∘ Φ.symm`, for a `C²` function
`g : ℝ → ℝ`. Then the Liouville field of `ψ` at `ι x` lies in the range of the differential of `ι`
at `x`.

The data of `IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm`, with `N = 8`, `a = 1`,
`b = 64` and `g = k₁`, meet these hypotheses at every `x` with `ι x ∈ O` and `ψ (ι x) ≤ 0`, so on
an open set of points `x` that contains `closedBall 0 1`. -/
theorem dCLiouvilleField_mem_range_mfderiv_of_eventuallyEq_comp_symm {N : ℕ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N) {ι : F → M}
    {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F}
    {σ : EuclideanSpace ℝ (Fin k) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k)}
    (hval : ∀ y, Φ (modelDisc k m y) = ι (L (σ y))) {x : F}
    (hι : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι x) {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hψ : IsManifoldStrictlyPlurisubharmonicAt E ψ (ι x)) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {a b : ℝ} (hψg : ψ =ᶠ[𝓝 (ι x)] g ∘ modelHandle k m a b ∘ Φ.symm) :
    dCLiouvilleField ψ (ι x) ∈ LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap := by
  obtain ⟨z, rfl⟩ : ∃ z, L (σ z) = x := ⟨σ.symm (L.symm x), by simp⟩
  have hq := hval z
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := dCLiouvilleField_mem_map_mfderiv_range_modelDisc hΦ hN
    (hq ▸ hψ) hg.contDiffAt (hq ▸ hψg)
  -- The chain rule for `Φ ∘ ι₀ = ι ∘ (L ∘ σ)`.
  have h₁ := mfderiv_comp_apply (f := ⇑(modelDisc k m)) (x := z)
    (Φ.mdifferentiableAt (by simp) (hΦ.range_modelDisc_subset_source ⟨z, rfl⟩))
    (modelDisc k m).differentiableAt.mdifferentiableAt w
  have h₂ := mfderiv_comp_apply (f := ⇑L ∘ ⇑σ) (x := z) hι
    (L.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt.comp z
      (σ.mdifferentiable (by simp) z)) w
  rw [show Φ ∘ modelDisc k m = ι ∘ (L ∘ σ) from funext hval, h₂,
    ContinuousLinearMap.mfderiv_eq] at h₁
  rw [← hq]
  exact ⟨_, h₁.trans hw⟩

end SymplecticGeometry

end
