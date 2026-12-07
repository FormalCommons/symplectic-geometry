/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.LevelDisc
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.Morse.Hessian

/-!
# The critical Hessian of the point model along its stable disc

Let `(ω, X, f)` be a Weinstein structure on `M` that a chart `e` at a critical point `p` and a
real linear isomorphism `L' : E ≃L[ℝ] ℂᵏ × ℂᵐ` read near `p` as the point model: the coordinate
field of `X` is the handle field `modelHandleField k m`, and
`f x = f p + modelHandle k m 1 2 (L' (e x - e p))`. Write `D = L' ∘ de_p`, and let
`j : E →ₗ[ℝ] E` be a real linear map that `D` carries to multiplication by `i`.

`SymplecticGeometry.IsWeinsteinStructure.exists_isCompl_criticalHessian_of_mpullback_eventuallyEq`
splits the critical Hessian `H` of `f` at `p` along the stable set of `p`: for a map `γ : F → M`
from a space of dimension `k`, differentiable at `0` with injective differential, with `γ 0 = p`
and `γ x` in the stable set of `p` for `x` near `0`, and `T` the range of `dγ_0`, there is a
`j`-invariant complement `C₁` of `T ⊔ j T` on which, with `j T`, the Hessian is positive
definite, while it is negative definite on `T` and pairs `T` with `j T ⊔ C₁` to zero.

The proof reads everything through `D`. In the chart the Hessian is the bilinear form
`SymplecticGeometry.modelHandleBilin k m 1 2` of the model, by Tau Ceti's second-order chain rule
`TauCeti.criticalHessian_comp_apply` and `SymplecticGeometry.fderiv_fderiv_modelHandle`; with the
normalization of `TauCeti.criticalHessian`, the second derivative, this is the polarization of
`z ↦ 2 (2 t - s)` for the shape coordinates `(s, t)` of `z`. Near `p` the stable set lies in the
image of the core (`IsWeinsteinStructure.eventually_mem_image_modelDisc_of_mpullback_eventuallyEq`),
so `D` maps `T` into the core `ℝᵏ × 0`, and onto it since both have dimension `k`. Then `D (j T)`
is `iℝᵏ × 0`, and `C₁` is the preimage of `0 × ℂᵐ`; the signs come from
`SymplecticGeometry.modelHandleBilin_apply_self_neg`,
`SymplecticGeometry.modelHandleBilin_apply_self_pos` and
`SymplecticGeometry.modelHandleBilin_apply_eq_zero`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §12.5 (the Weinstein structure made Stein near a critical point).
-/

public section

noncomputable section

open Manifold Topology Metric Module

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

variable (hW : IsWeinsteinStructure ω X f) {k m : ℕ} {p : M}

/-- **The critical Hessian of the point model along its stable disc.** Let a chart `e` at `p`
and `L' : E ≃L[ℝ] ℂᵏ × ℂᵐ` read the Weinstein structure `(ω, X, f)` near `p` as the point model,
with the handle field `modelHandleField k m` and `f x = f p + modelHandle k m 1 2 (L' (e x - e p))`,
and let `j : E →ₗ[ℝ] E` satisfy `L' (de_p (j v)) = i • L' (de_p v)`. Let `γ : F → M` with
`finrank ℝ F = k` be differentiable at `0` with injective differential there, `γ 0 = p`, and
`γ x` in the stable set of `p` for `x` near `0`. Then, for `T` the range of `dγ_0` and `H` the
critical Hessian of `f` at `p`, there is a `j`-invariant real subspace `C₁` complementary to
`T ⊔ j T`, such that `H` is negative definite on `T`, positive definite on the span of
`j T ∪ C₁`, and `H v w = 0` for `v ∈ T` and `w` in that span. -/
theorem exists_isCompl_criticalHessian_of_mpullback_eventuallyEq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M)
    (hpe : p ∈ e.source) (L' : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X =ᶠ[𝓝 (e p)]
      fun z ↦ L'.symm (modelHandleField k m (L' (z - e p))))
    (hf : ∀ᶠ x in 𝓝 p, f x = f p + modelHandle k m 1 2 (L' (e x - e p)))
    {j : E →ₗ[ℝ] E}
    (hj : ∀ v, L' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p (j v)) =
      Complex.I • L' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p v))
    {γ : F → M} {dγ : F →L[ℝ] E} (hF : finrank ℝ F = k)
    (hγ : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) γ 0 dγ) (hγi : Function.Injective dγ) (hγ0 : γ 0 = p)
    (hγs : ∀ᶠ x in 𝓝 0, γ x ∈ hW.flow.stableSet p) :
    ∃ C₁ : Submodule ℝ E, (∀ v ∈ C₁, j v ∈ C₁) ∧
      IsCompl (dγ.range ⊔ (dγ.range).map j) C₁ ∧
      (∀ v ∈ Set.range dγ, v ≠ 0 → criticalHessian 𝓘(ℝ, E) f p v v < 0) ∧
      (∀ v ∈ Submodule.span ℝ (j '' Set.range dγ ∪ C₁), v ≠ 0 →
        0 < criticalHessian 𝓘(ℝ, E) f p v v) ∧
      (∀ v ∈ Set.range dγ, ∀ w ∈ Submodule.span ℝ (j '' Set.range dγ ∪ C₁),
        criticalHessian 𝓘(ℝ, E) f p v w = 0) := by
  set Z := EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)
  set T : Submodule ℝ E := dγ.range with hT
  set S : Submodule ℝ Z := LinearMap.range (modelDisc k m).toLinearMap
  set K : Submodule ℝ Z := LinearMap.ker (modelDiscProj k m).toLinearMap
  have he1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_cast) he
  -- The differential `D = L' ∘ de_p` of the chart, read in `ℂᵏ × ℂᵐ`.
  obtain ⟨eD, heD⟩ := isInvertible_mfderiv_chart he1 hpe
  obtain ⟨D, hD⟩ : ∃ D : E ≃L[ℝ] Z, ∀ v : E, D v = L' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p v) :=
    ⟨(eD : E ≃L[ℝ] E).trans L', fun v ↦ by rw [← heD]; rfl⟩
  have hDj (v : E) : D (j v) = Complex.I • D v := by rw [hD, hD, hj]
  -- The map `ψ x = L' (e x - e p)` and its differential `D` at `p`.
  set ψ : M → Z := fun x ↦ L' (e x - e p)
  have hψd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Z) ψ p (D : E →L[ℝ] Z) := by
    have h₁ : HasFDerivAt (fun z : E ↦ L' (z - e p)) (L' : E →L[ℝ] Z) (e p) :=
      (L' : E →L[ℝ] Z).hasFDerivAt.comp (e p) ((hasFDerivAt_id _).sub_const _)
    have h₂ := h₁.hasMFDerivAt.comp p (mdifferentiableAt_of_mem_maximalAtlas he1 hpe).hasMFDerivAt
    have hDc : (D : E →L[ℝ] Z) = (L' : E →L[ℝ] Z).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p) :=
      ContinuousLinearMap.ext fun v ↦ hD v
    rw [hDc]
    exact h₂
  -- The critical Hessian is the model's bilinear form, read through `D`.
  have hH (u w : TangentSpace 𝓘(ℝ, E) p) :
      criticalHessian 𝓘(ℝ, E) f p u w = modelHandleBilin k m 1 2 (D u) (D w) := by
    have hfψ : f =ᶠ[𝓝 p] fun x ↦ (modelHandle k m 1 2 ∘ ψ) x + f p := by
      filter_upwards [hf] with x hx
      rw [hx, add_comm]
      rfl
    have hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Z) 2 ψ p :=
      ((L' : E →L[ℝ] Z).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.contMDiffAt.comp
        p ((contMDiffAt_of_mem_maximalAtlas he hpe).of_le (by norm_cast))
    have hψp : ψ p = 0 := by simp [ψ]
    have hcrit : (0 : Z) ∈ criticalPoints 𝓘(ℝ, Z) (modelHandle k m 1 2) := by
      rw [criticalPoints_modelHandle one_pos two_pos]
      rfl
    rw [criticalHessian_congr_of_eventuallyEq hfψ, criticalHessian_add_const,
      criticalHessian_comp_apply hψp (contDiff_modelHandle 1 2).contMDiff.contMDiffAt hψ hcrit,
      criticalHessian_modelSpace, fderiv_fderiv_modelHandle, hψd.mfderiv]
    rfl
  -- `D` maps `T` into the core.
  have hTS (u : F) : D (dγ u) ∈ S := by
    sorry
  -- And onto it, as both have dimension `k`.
  have hTS' : T.map (D : E →ₗ[ℝ] Z) = S := by
    have : FiniteDimensional ℝ F :=
      FiniteDimensional.of_injective (dγ : F →ₗ[ℝ] E) hγi
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact hTS u
    · rw [LinearEquiv.finrank_map_eq D.toLinearEquiv, LinearMap.finrank_range_of_inj hγi,
        LinearMap.finrank_range_of_inj modelDisc_injective, finrank_euclideanSpace_fin, hF]
  have hTD {v : E} (hv : v ∈ T) : D v ∈ S := hTS'.le ⟨v, hv, rfl⟩
  have hST {z : Z} (hz : z ∈ S) : ∃ t ∈ T, D t = z := by
    rw [← hTS'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨t, ht, rfl⟩
  -- The complement `C₁ = D⁻¹ (0 × ℂᵐ)`.
  refine ⟨(LinearMap.ker (LinearMap.fst ℝ (EuclideanSpace ℂ (Fin k))
    (EuclideanSpace ℂ (Fin m)))).comap (D : E →ₗ[ℝ] Z), ?_, ?_, ?_, ?_, ?_⟩
  all_goals sorry

end IsWeinsteinStructure

end SymplecticGeometry

end
