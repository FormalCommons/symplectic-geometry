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
  set T : Submodule ℝ E := dγ.range
  set S : Submodule ℝ Z := LinearMap.range (modelDisc k m).toLinearMap
  set K : Submodule ℝ Z := LinearMap.ker (modelDiscProj k m).toLinearMap
  have he1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_cast) he
  -- The differential `D = L' ∘ de_p` of the chart, read in `ℂᵏ × ℂᵐ`.
  obtain ⟨eD, heD⟩ := isInvertible_mfderiv_chart he1 hpe
  obtain ⟨D, hD⟩ : ∃ D : E ≃L[ℝ] Z, ∀ v : E, D v = L' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p v) :=
    ⟨(eD : E ≃L[ℝ] E).trans L', fun v ↦ by
      -- `eD.trans L'` applies `eD`, then `L'`; the rewrite cannot see through the tangent space.
      rw [← heD]; rfl⟩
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
      rw [hx, add_comm, Function.comp_apply]
    have hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Z) 2 ψ p :=
      ((L' : E →L[ℝ] Z).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.contMDiffAt.comp
        p ((contMDiffAt_of_mem_maximalAtlas he hpe).of_le (by norm_cast))
    have hψp : ψ p = 0 := by simp [ψ]
    have hcrit : (0 : Z) ∈ criticalPoints 𝓘(ℝ, Z) (modelHandle k m 1 2) := by
      rw [criticalPoints_modelHandle one_pos two_pos]; exact Set.mem_singleton 0
    rw [criticalHessian_congr_of_eventuallyEq hfψ, criticalHessian_add_const,
      criticalHessian_comp_apply hψp (contDiff_modelHandle 1 2).contMDiff.contMDiffAt hψ hcrit,
      criticalHessian_modelSpace, fderiv_fderiv_modelHandle, hψd.mfderiv]
    -- The two sides differ only in reading `ℂᵏ × ℂᵐ` as its tangent space at `0`.
    rfl
  -- `D` maps `T` into the core.
  have hTS (u : F) : D (dγ u) ∈ S := by
    -- A ball around `0` of the core whose image under `x ↦ e p + L'⁻¹ (ι₀ x)` lies in `e.target`.
    have hc : Continuous fun x ↦ e p + L'.symm (modelDisc k m x) :=
      continuous_const.add (L'.symm.continuous.comp (modelDisc k m).continuous)
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt (x := 0).preimage_mem_nhds
      (e.open_target.mem_nhds (by simpa using e.map_source hpe)))
    have hst := hW.eventually_mem_image_modelDisc_of_mpullback_eventuallyEq he1 hpe L' hX hf
      one_pos two_pos hr₀
    have hγc : Filter.Tendsto γ (𝓝 0) (𝓝 p) := hγ0 ▸ hγ.continuousAt
    -- `P` is the projection along the core, so `P ∘ ψ ∘ γ` vanishes near `0`.
    set P : Z →L[ℝ] Z := ContinuousLinearMap.id ℝ Z - (modelDisc k m).comp (modelDiscProj k m)
    have hev : (fun x ↦ P (ψ (γ x))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hγc.eventually hst, hγs] with x h₁ h₂
      obtain ⟨y, hy, hyx⟩ := h₁ h₂
      rw [← hyx]
      simp only [ψ, P, e.right_inv (hball hy), add_sub_cancel_left, L'.apply_symm_apply,
        sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, leftInverse_modelDiscProj y, sub_self]
    have hψd' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Z) ψ (γ 0) (D : E →L[ℝ] Z) := hγ0 ▸ hψd
    have h₁ : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, Z) (fun x ↦ P (ψ (γ x))) 0
        (P.comp ((D : E →L[ℝ] Z).comp dγ)) :=
      P.hasFDerivAt.hasMFDerivAt.comp 0 (hψd'.comp 0 hγ)
    have h₁' : HasFDerivAt (fun x : F ↦ P (ψ (γ x))) (P.comp ((D : E →L[ℝ] Z).comp dγ)) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 h₁
    have h₀ : HasFDerivAt (fun x : F ↦ P (ψ (γ x))) (0 : F →L[ℝ] Z) 0 :=
      (hasFDerivAt_const (0 : Z) (0 : F)).congr_of_eventuallyEq hev
    have h := DFunLike.congr_fun (h₁'.unique h₀) u
    simp only [ContinuousLinearMap.comp_apply, zero_apply, P,
      sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, ContinuousLinearEquiv.coe_coe] at h
    rw [h]
    exact LinearMap.mem_range_self _ _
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
  have hC₁ {v : E} : v ∈ (LinearMap.ker (LinearMap.fst ℝ (EuclideanSpace ℂ (Fin k))
      (EuclideanSpace ℂ (Fin m)))).comap (D : E →ₗ[ℝ] Z) ↔ (D v).1 = 0 := Iff.rfl
  have hspan : Submodule.span ℝ (j '' Set.range dγ ∪
      (LinearMap.ker (LinearMap.fst ℝ (EuclideanSpace ℂ (Fin k))
        (EuclideanSpace ℂ (Fin m)))).comap (D : E →ₗ[ℝ] Z)) ≤ K.comap (D : E →ₗ[ℝ] Z) := by
    refine Submodule.span_le.2 ?_
    rintro v (⟨_, ⟨u, rfl⟩, rfl⟩ | hv)
    · obtain ⟨x, hx⟩ := hTS u
      change D (j (dγ u)) ∈ K
      rw [hDj, ← hx, mem_ker_modelDiscProj]
      intro i
      rw [Prod.smul_fst, PiLp.smul_apply, ContinuousLinearMap.coe_coe, modelDisc_apply_fst_apply]
      simp
    · change D v ∈ K
      rw [mem_ker_modelDiscProj, hC₁.1 hv]
      intro _
      simp
  refine ⟨(LinearMap.ker (LinearMap.fst ℝ (EuclideanSpace ℂ (Fin k))
    (EuclideanSpace ℂ (Fin m)))).comap (D : E →ₗ[ℝ] Z), fun v hv ↦ ?_, ?_,
    fun _ ⟨u, hu⟩ hv ↦ ?_, fun v hv hv0 ↦ ?_, fun _ ⟨u, hu⟩ w hw ↦ ?_⟩
  · rw [hC₁, hDj, Prod.smul_fst, hC₁.1 hv, smul_zero]
  · constructor
    · rw [Submodule.disjoint_def]
      intro v hv hvC
      obtain ⟨a, ha, b, ⟨t, ht, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨x, hx⟩ := hTD ha
      obtain ⟨x', hx'⟩ := hTD ht
      have hz : D (a + j t) = modelDisc k m x + Complex.I • modelDisc k m x' := by
        rw [map_add, hDj, ← hx, ← hx', ContinuousLinearMap.coe_coe]
      have h₁ : modelDiscProj k m (D (a + j t)) = x := by
        rw [hz]
        ext i
        simp [modelDisc_apply]
      have h₂ : modelImProj k m (D (a + j t)) = x' := by
        rw [hz]
        ext i
        simp [modelDisc_apply]
      have h₀ := hC₁.1 hvC
      have hx0 : x = 0 := by
        rw [← h₁, modelDiscProj_apply, h₀]
        ext
        simp
      have hx'0 : x' = 0 := by
        rw [← h₂, modelImProj_apply, h₀]
        ext
        simp
      refine D.map_eq_zero_iff.1 ?_
      rw [hz, hx0, hx'0]
      simp
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      obtain ⟨t, ht, htx⟩ := hST (LinearMap.mem_range_self _ (modelDiscProj k m (D v)))
      obtain ⟨t', ht', ht'x⟩ := hST (LinearMap.mem_range_self _ (modelImProj k m (D v)))
      have hc : D.symm (0, (D v).2) ∈ (LinearMap.ker (LinearMap.fst ℝ (EuclideanSpace ℂ (Fin k))
          (EuclideanSpace ℂ (Fin m)))).comap (D : E →ₗ[ℝ] Z) := by
        rw [hC₁, D.apply_symm_apply]
      have hv : v = t + j t' + D.symm (0, (D v).2) := by
        refine D.injective ?_
        rw [map_add, map_add, hDj, htx, ht'x, D.apply_symm_apply]
        exact (modelDisc_modelDiscProj_add_I_smul_modelDisc_modelImProj_add (D v)).symm
      rw [hv]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup ht (Submodule.mem_map_of_mem ht')) hc
  · subst hu
    exact (hH _ _).trans_lt
      (modelHandleBilin_apply_self_neg 2 one_pos (hTS u) (D.map_ne_zero_iff.2 hv))
  · exact (modelHandleBilin_apply_self_pos 1 two_pos (hspan hv)
      (D.map_ne_zero_iff.2 hv0)).trans_eq (hH _ _).symm
  · subst hu
    exact (hH _ _).trans (modelHandleBilin_apply_eq_zero 1 2 (hTS u) (hspan hw))

end IsWeinsteinStructure

end SymplecticGeometry

end
