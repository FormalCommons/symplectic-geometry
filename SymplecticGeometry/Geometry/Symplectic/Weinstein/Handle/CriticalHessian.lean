/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.LevelDisc
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.Morse.Hessian

/-!
# The critical Hessian of the point model along its stable disc

Let `(ω, X, f)` be a Weinstein structure on `M` that a chart `e` at a critical point `p` and a
real linear isomorphism `L' : E ≃L[ℝ] ℂᵏ × ℂᵐ` read near `p` as the point model: the coordinate
field of `X` is the handle field `modelHandleField k m`, and
`f x = f p + modelHandle k m 1 2 (L' (e x - e p))`. Write `D = L' ∘ de_p`, and let
`j : E →ₗ[ℝ] E` be a real linear map that `D` carries to multiplication by `i`.

`SymplecticGeometry.HasDefiniteSplit T j H` says that a real bilinear form `H` splits along a
subspace `T` and a linear map `j`: some `j`-invariant complement `C₁` of `T ⊔ j T` carries, with
`j T`, a positive definite restriction of `H`, while `H` is negative definite on `T` and pairs
`T` with `j T ⊔ C₁` to zero.

`SymplecticGeometry.IsWeinsteinStructure.hasDefiniteSplit_criticalHessian_of_mpullback_eventuallyEq`
splits the critical Hessian `H` of `f` at `p` in this way along the stable set of `p`: for a map
`γ : F → M` from a space of dimension `k`, with an injective derivative `dγ` at `0`, with
`γ 0 = p` and `γ x` in the stable set of `p` for `x` near `0`, `H` splits along `j` and the
range `T` of `dγ`.

The proof reads everything through `D`. In the chart the Hessian is the bilinear form
`SymplecticGeometry.modelHandleBilin k m 1 2` of the model, by Tau Ceti's second-order chain rule
`TauCeti.criticalHessian_comp_apply` and `SymplecticGeometry.fderiv_fderiv_modelHandle`; with the
normalization of `TauCeti.criticalHessian`, the second derivative, this is the polarization of
`z ↦ 2 (2 t - s)` for the shape coordinates `(s, t)` of `z`. Near `p` the stable set lies in the
image of the core (`IsWeinsteinStructure.eventually_mem_image_modelDisc_of_mpullback_eventuallyEq`),
so `D` maps `T` into the core `ℝᵏ × 0` (Tau Ceti's `HasFDerivAt.apply_mem_of_eventually_sub_mem`),
and onto it since both have dimension `k`. Then `D (j T)`
is `iℝᵏ × 0`, and `C₁` is the preimage of `0 × ℂᵐ`. The splitting of the model,
`SymplecticGeometry.isCompl_range_modelDisc_sup_map_range_modelDisc_ker_fst` and
`SymplecticGeometry.ker_modelDiscProj_eq_map_range_modelDisc_sup_ker_fst`, carried back through
`D` by `Submodule.orderIsoMapComap`, makes `C₁` a complement and puts `j T ⊔ C₁`
in `D⁻¹ (ker π₀)`; the signs come from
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

section HasDefiniteSplit

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- A real bilinear form `H` on `V` *splits definitely* along a subspace `T` and a linear map
`j : V → V` if some `j`-invariant subspace `C₁` is a complement of `T ⊔ j T` such that `H` is
negative definite on `T`, positive definite on `j T ⊔ C₁`, and `H v w = 0` for `v ∈ T` and
`w ∈ j T ⊔ C₁`.

This is the shape of the critical Hessian at the centre of a handle of index `dim T` whose core
has tangent space `T`, for `j` the almost complex structure at that point. -/
def HasDefiniteSplit (T : Submodule ℝ V) (j : V →ₗ[ℝ] V) (H : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∃ C₁ : Submodule ℝ V, (∀ v ∈ C₁, j v ∈ C₁) ∧ IsCompl (T ⊔ T.map j) C₁ ∧
    (∀ v ∈ T, v ≠ 0 → H v v < 0) ∧ (∀ v ∈ T.map j ⊔ C₁, v ≠ 0 → 0 < H v v) ∧
    ∀ v ∈ T, ∀ w ∈ T.map j ⊔ C₁, H v w = 0

theorem hasDefiniteSplit_def {T : Submodule ℝ V} {j : V →ₗ[ℝ] V} {H : V →L[ℝ] V →L[ℝ] ℝ} :
    HasDefiniteSplit T j H ↔
      ∃ C₁ : Submodule ℝ V, (∀ v ∈ C₁, j v ∈ C₁) ∧ IsCompl (T ⊔ T.map j) C₁ ∧
        (∀ v ∈ T, v ≠ 0 → H v v < 0) ∧ (∀ v ∈ T.map j ⊔ C₁, v ≠ 0 → 0 < H v v) ∧
        ∀ v ∈ T, ∀ w ∈ T.map j ⊔ C₁, H v w = 0 :=
  Iff.rfl

end HasDefiniteSplit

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
`finrank ℝ F = k` have an injective derivative `dγ` at `0`, `γ 0 = p`, and
`γ x` in the stable set of `p` for `x` near `0`. Then, for `T` the range of `dγ` and `H` the
critical Hessian of `f` at `p`, `H` splits definitely along `T` and `j` (`HasDefiniteSplit`):
some `j`-invariant real subspace `C₁` is a complement of `T ⊔ j T`, `H` is negative definite on
`T` and positive definite on `j T ⊔ C₁`, and `H v w = 0` for `v ∈ T` and `w ∈ j T ⊔ C₁`. -/
theorem hasDefiniteSplit_criticalHessian_of_mpullback_eventuallyEq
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
    HasDefiniteSplit dγ.range j (criticalHessian 𝓘(ℝ, E) f p) := by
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
    -- Near `0`, `ψ ∘ γ` takes its values in the core, and `ψ (γ 0) = 0`.
    have hev : ∀ᶠ x in 𝓝 0, ψ (γ x) - ψ (γ 0) ∈ S := by
      filter_upwards [hγc.eventually hst, hγs] with x h₁ h₂
      obtain ⟨y, hy, hyx⟩ := h₁ h₂
      have hψ0 : ψ (γ 0) = 0 := by simp [ψ, hγ0]
      rw [hψ0, sub_zero, ← hyx]
      simp only [ψ, e.right_inv (hball hy), add_sub_cancel_left, L'.apply_symm_apply]
      exact LinearMap.mem_range_self _ y
    have hψd' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Z) ψ (γ 0) (D : E →L[ℝ] Z) := hγ0 ▸ hψd
    have h₁ : HasFDerivAt (fun x : F ↦ ψ (γ x)) ((D : E →L[ℝ] Z).comp dγ) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hψd'.comp 0 hγ)
    have h := h₁.apply_mem_of_eventually_sub_mem S.isClosed_of_finiteDimensional hev u
    rwa [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
  -- And onto it, as both have dimension `k`.
  have hTS' : T.map (D : E →ₗ[ℝ] Z) = S := by
    have : FiniteDimensional ℝ F :=
      FiniteDimensional.of_injective (dγ : F →ₗ[ℝ] E) hγi
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact hTS u
    · rw [LinearEquiv.finrank_map_eq D.toLinearEquiv, LinearMap.finrank_range_of_inj hγi,
        LinearMap.finrank_range_of_inj modelDisc_injective, finrank_euclideanSpace_fin, hF]
  -- Multiplication by `i` on `ℂᵏ × ℂᵐ`, which `D` intertwines with `j`.
  set J : Z →ₗ[ℝ] Z := (LinearMap.lsmul ℂ Z Complex.I).restrictScalars ℝ
  have hjmap (P : Submodule ℝ E) :
      (P.map j).map (D : E →ₗ[ℝ] Z) = (P.map (D : E →ₗ[ℝ] Z)).map J := by
    have hDJ : (D : E →ₗ[ℝ] Z) ∘ₗ j = J ∘ₗ (D : E →ₗ[ℝ] Z) :=
      LinearMap.ext fun v ↦ by simp [J, hDj]
    rw [← Submodule.map_comp, hDJ, Submodule.map_comp]
  -- The complement `C₁ = D⁻¹ (0 × ℂᵐ)`.
  set K₁ : Submodule ℝ Z :=
    LinearMap.ker (LinearMap.fst ℝ (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin m)))
  set C₁ : Submodule ℝ E := K₁.comap (D : E →ₗ[ℝ] Z) with hC₁
  have hC₁D : C₁.map (D : E →ₗ[ℝ] Z) = K₁ := Submodule.map_comap_eq_of_surjective D.surjective K₁
  -- `D` carries `j T ⊔ C₁` into `ker π₀`, by the splitting of the model.
  have hspan : T.map j ⊔ C₁ ≤ K.comap (D : E →ₗ[ℝ] Z) := by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_sup, hjmap, hTS', hC₁D]
    exact ker_modelDiscProj_eq_map_range_modelDisc_sup_ker_fst.ge
  refine ⟨C₁, fun v hv ↦ ?_, ?_, fun _ ⟨u, hu⟩ hv ↦ ?_, fun v hv hv0 ↦ ?_,
    fun _ ⟨u, hu⟩ w hw ↦ ?_⟩
  · have hmem {v : E} : v ∈ C₁ ↔ (D v).1 = 0 := by
      simp only [C₁, K₁, Submodule.mem_comap, LinearMap.mem_ker]
      rw [LinearMap.fst_apply, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [hmem, hDj, Prod.smul_fst, hmem.1 hv, smul_zero]
  · -- The splitting of the model, carried back through `D`.
    refine (Submodule.orderIsoMapComap D.toLinearEquiv).isCompl_iff.2 ?_
    rw [hC₁, ← Submodule.orderIsoMapComap_symm_apply, OrderIso.apply_symm_apply,
      Submodule.orderIsoMapComap_apply, Submodule.map_sup, hjmap, hTS']
    exact isCompl_range_modelDisc_sup_map_range_modelDisc_ker_fst
  · subst hu
    exact (hH _ _).trans_lt
      (modelHandleBilin_apply_self_neg 2 one_pos (hTS u) (D.map_ne_zero_iff.2 hv))
  · exact (modelHandleBilin_apply_self_pos 1 two_pos (Submodule.mem_comap.1 (hspan hv))
      (D.map_ne_zero_iff.2 hv0)).trans_eq (hH _ _).symm
  · subst hu
    exact (hH _ _).trans (modelHandleBilin_apply_eq_zero 1 2 (hTS u)
      (Submodule.mem_comap.1 (hspan hw)))

end IsWeinsteinStructure

end SymplecticGeometry

end
