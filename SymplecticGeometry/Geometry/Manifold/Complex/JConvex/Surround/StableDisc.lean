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

* `SymplecticGeometry.dCLiouvilleField_mem_map_mfderiv_range_modelDisc`: at a core point
  `Φ (ι₀ z)`, the Liouville field lies in `DΦ(ℝᵏ × 0)`.
* `SymplecticGeometry.dCLiouvilleField_mem_range_mfderiv_of_eqOn_comp_modelChart_symm`: the
  tangency at every point of the closed disc, with the data of
  `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm`.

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
  have hsrc : p₀ ∈ Φ.source := hΦ.range_modelDisc_subset_source hp₀
  have hgΨ : ContDiffAt ℝ 2 (g ∘ modelHandle k m a b) p₀ :=
    hg.comp p₀ (contDiff_modelHandle a b).contDiffAt
  have hgd : DifferentiableAt ℝ g (modelHandle k m a b p₀) := hg.differentiableAt two_ne_zero
  have hΨd : DifferentiableAt ℝ (modelHandle k m a b) p₀ :=
    (contDiff_modelHandle (n := 1) a b).differentiable one_ne_zero p₀
  -- `T + N` is the whole tangent space, for `T` and `N` the images under `DΦ` of `ℝᵏ × 0` and of
  -- `iℝᵏ × ℂᵐ`, as `DΦ` is invertible.
  have hTN : Codisjoint ((LinearMap.range (modelDisc k m).toLinearMap).map
      (mfderiv 𝓘(ℝ, _) 𝓘(ℝ, E) Φ p₀).toLinearMap)
      ((LinearMap.ker (modelDiscProj k m).toLinearMap).map
        (mfderiv 𝓘(ℝ, _) 𝓘(ℝ, E) Φ p₀).toLinearMap) := by
    obtain ⟨e, he⟩ := Φ.isInvertible_mfderiv (by simp) hsrc
    refine Submodule.codisjoint_iff_exists_add_eq.2 fun v ↦ ?_
    obtain ⟨u, rfl⟩ := e.surjective v
    obtain ⟨a, b, ha, hb, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1
      isCompl_range_modelDisc_ker_modelDiscProj.codisjoint u
    exact ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, by rw [← he]; exact (map_add e a b).symm⟩
  refine dCLiouvilleField_mem_of_codisjoint hψ hTN ?_ ?_
  · -- `dψ` vanishes on `N`, as `dΨ` vanishes on `iℝᵏ × ℂᵐ` along the core.
    rintro _ ⟨n, hn, rfl⟩
    rw [hψg.mvfderiv_eq, ← Function.comp_assoc, mvfderiv_comp_apply_of_eq (Φ p₀)
      (hgd.comp p₀ hΨd).mdifferentiableAt (Φ.symm.mdifferentiableAt (by simp)
        (Φ.map_source hsrc)) (Φ.left_inv hsrc), ContinuousLinearMap.coe_coe,
      Φ.mfderiv_symm_apply_mfderiv_apply (by simp) hsrc, mvfderiv_apply_eq_mfderiv_apply,
      mfderiv_eq_fderiv]
    -- `n` is a tangent vector at `p₀`; restate the claim for vectors of the model space.
    have h₀ (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
        (hv : v ∈ LinearMap.ker (modelDiscProj k m).toLinearMap) :
        fderiv ℝ (g ∘ modelHandle k m a b) p₀ v = 0 := by
      rw [fderiv_comp p₀ hgd hΨd, ContinuousLinearMap.comp_apply,
        fderiv_modelHandle_modelDisc_apply_eq_zero a b z hv, map_zero]
    exact h₀ n hn
  · -- `ω_ψ(u, J n) = 4 Re L_ψ(u, n)`, and at a core point the chart carries the Levi form.
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩ _ ⟨n, hn, rfl⟩
    rw [mextDerivₗ_covectorComplexStructure_apply_toEndomorphism,
      manifoldLeviForm_congr_of_eventuallyEq hψg, ← Function.comp_assoc,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
    refine (congrArg (fun c : ℂ ↦ 4 * c.re)
      (manifoldLeviForm_comp_symm_mfderiv_apply_of_mem_range Φ hΦ hN hp₀ hgΨ
        (modelDisc k m w) n)).trans ?_
    rw [re_leviForm_comp_modelHandle_modelDisc_apply_eq_zero a b w z hg hn, mul_zero]

/-- **The Stein gradient of the surrounding is tangent to the disc.** Let `Φ : ℂᵏ × ℂᵐ → M` be a
smooth partial diffeomorphism holomorphic to order `N ≥ 2` along the core, and `ι : F → M` a
differentiable map with `Φ (ι₀ x) = ι (L (σ x))` for the model disc `ι₀ = modelDisc k m`, a
linear isometry equivalence `L : ℝᵏ ≃ F` and a diffeomorphism `σ` of `ℝᵏ`. Let `ψ` be a smooth
real function on `M`, strictly plurisubharmonic on the disc `ι '' closedBall 0 1` and equal to
`g ∘ modelHandle k m a b ∘ Φ.symm` on an open set `O` containing the disc, for a `C²` function
`g : ℝ → ℝ`. Then at every point `ι x` of the disc the Liouville field of `ψ` lies in the range
of the differential of `ι` at `x`.

This applies to the data of `IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm`, with
`N = 8`, `a = 1`, `b = 64` and `g = k₁`. -/
theorem dCLiouvilleField_mem_range_mfderiv_of_eqOn_comp_modelChart_symm {N : ℕ}
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N) {ι : F → M}
    (hι : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) ι) {L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F}
    {σ : EuclideanSpace ℝ (Fin k) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k)}
    (hval : ∀ x, Φ (modelDisc k m x) = ι (L (σ x))) {ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hψ : ∀ x ∈ closedBall (0 : F) 1, IsManifoldStrictlyPlurisubharmonicAt E ψ (ι x))
    {O : Set M} (hO : IsOpen O) (hιO : ι '' closedBall 0 1 ⊆ O) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) {a b : ℝ} (hψO : EqOn ψ (g ∘ modelHandle k m a b ∘ Φ.symm) O)
    {x : F} (hx : x ∈ closedBall 0 1) :
    dCLiouvilleField ψ (ι x) ∈ LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap := by
  obtain ⟨z, rfl⟩ : ∃ z, L (σ z) = x := ⟨σ.symm (L.symm x), by simp⟩
  have hq := hval z
  have hψg : ψ =ᶠ[𝓝 (Φ (modelDisc k m z))] g ∘ modelHandle k m a b ∘ Φ.symm :=
    hψO.eventuallyEq_of_mem (hO.mem_nhds (hq ▸ hιO ⟨_, hx, rfl⟩))
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := dCLiouvilleField_mem_map_mfderiv_range_modelDisc hΦ hN
    (hq ▸ hψ _ hx) hg.contDiffAt hψg
  -- The chain rule for `Φ ∘ ι₀ = ι ∘ (L ∘ σ)`.
  have h₁ := mfderiv_comp_apply (f := ⇑(modelDisc k m)) (x := z)
    (Φ.mdifferentiableAt (by simp) (hΦ.range_modelDisc_subset_source ⟨z, rfl⟩))
    (modelDisc k m).differentiableAt.mdifferentiableAt w
  have h₂ := mfderiv_comp_apply (f := ⇑L ∘ ⇑σ) (x := z) (hι _)
    (L.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt.comp z
      (σ.mdifferentiable (by simp) z)) w
  rw [show Φ ∘ modelDisc k m = ι ∘ (L ∘ σ) from funext hval, h₂,
    ContinuousLinearMap.mfderiv_eq] at h₁
  rw [← hq]
  exact ⟨_, h₁.trans hw⟩

end SymplecticGeometry

end
