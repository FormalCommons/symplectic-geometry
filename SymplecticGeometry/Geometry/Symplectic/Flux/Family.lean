/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian
import SymplecticGeometry.Geometry.Symplectic.Flux.Truncate
import SymplecticGeometry.Geometry.Symplectic.Flux.Hamiltonian
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Real
import SymplecticGeometry.Geometry.Manifold.Flow.Eulerian
import Mathlib.Topology.Separation.CompletelyRegular
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Period
import SymplecticGeometry.Geometry.Symplectic.Flux.Countable

/-!
# Smooth paths of Hamiltonian diffeomorphisms

Let `σ` be a closed two-form on a closed manifold `M`. This file shows that a
diffeotopy `φ_t` all of whose maps are Hamiltonian diffeomorphisms of `σ` is a Hamiltonian
diffeotopy (McDuff–Salamon, Proposition 10.2.12).

The argument goes through the countability of the flux group `Γ_σ = TauCeti.fluxGroup σ`. For
`T ∈ [0, 1]`, the truncation `t ↦ φ_{T t}` ends at the Hamiltonian diffeomorphism `φ_T`, which
is also the end of a Hamiltonian diffeotopy, of zero flux. So the flux of the truncation lies in
`Γ_σ` (`TauCeti.flux_sub_flux_mem_fluxGroup`), and its period on each class of `H₁(M; ℤ)` is a
period of `σ` on `H₂(M; ℤ)`
(`TauCeti.homologyPeriod_mem_range_closedFormHomologyPeriod_of_mem_fluxGroup`). These form a
countable set (`TauCeti.countable_range_closedFormHomologyPeriod`). On the other hand, this
period is the integral over `[0, T]` of a continuous function of time
(`TauCeti.Diffeotopy.homologyPeriod_flux_initialPart`), so it is continuous in `T`, and it vanishes
at `T = 0`. A continuous function on `[0, 1]` with countably many values is constant, so every
truncation has zero flux, and `φ_t` is Hamiltonian by
`TauCeti.Diffeotopy.isHamiltonian_of_forall_flux_initialPart_eq_zero`.

Nondegeneracy of `σ` is not used, and neither is connectedness of `M`.

A form of the proposition that is local in time is stated with Tau Ceti's Eulerian field
`TauCeti.eulerianField` of a family `ψ_s` over `ℝ` that is smooth, and lies in the Hamiltonian
group, only for `s` in an open set `U`. Near a time `t ∈ U`, the family
`u ↦ ψ_{t + ε sin u} ∘ ψ_t⁻¹` takes its times in `U` and starts at the identity, so its
restriction to `[0, 1]` (`TauCeti.Diffeotopy.ofReal`) is a diffeotopy in the Hamiltonian group,
hence Hamiltonian. Its velocity at time `0` (`TauCeti.Diffeotopy.velocity_ofReal`) is `ε` times
the Eulerian field of `ψ` at time `t`
(`TauCeti.eulerianField_const_trans`, `TauCeti.eulerianField_comp_apply`).

## Main results

* `TauCeti.Diffeotopy.isHamiltonian_of_forall_timeSlice_mem_hamiltonianGroup`: a diffeotopy all
  of whose maps lie in the Hamiltonian group is Hamiltonian.
* `TauCeti.Diffeotopy.isHamiltonian_iff_forall_timeSlice_mem_hamiltonianGroup`: with
  `TauCeti.Diffeotopy.IsHamiltonian.timeSlice_mem_hamiltonianGroup` for the converse, a diffeotopy
  is Hamiltonian exactly when all its maps lie in the Hamiltonian group.
* `TauCeti.SmoothTwoForm.exists_interiorₗ_eulerianField_mem_exactForms`: for a family that is
  smooth and lies in the Hamiltonian group on an open set of times, the Eulerian field at each of
  these times is a smooth vector field, and the contraction of `σ` with it is exact.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §10.2,
  Proposition 10.2.12.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti.Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]

/-- **Smooth paths of Hamiltonian diffeomorphisms are Hamiltonian.** Let `σ` be a closed two-form
on a closed manifold. A diffeotopy `φ_t` such that every `φ_t` is a Hamiltonian
diffeomorphism of `σ` is a Hamiltonian diffeotopy of `σ`. -/
theorem isHamiltonian_of_forall_timeSlice_mem_hamiltonianGroup [CompactSpace M]
    {σ : closedForms J M 2} {Φ : Diffeotopy J ∞ M}
    (h : ∀ t, Φ.timeSlice t ∈ SmoothForm.hamiltonianGroup σ.val) :
    Φ.IsHamiltonian σ.val := by
  have hΦ (t : unitInterval) : Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ.val :=
    SmoothForm.hamiltonianGroup_le_diffeomorphStabilizer (h t)
  -- The flux of every truncation lies in the flux group.
  have hmem (T : unitInterval) :
      (Φ.initialPart T).flux σ (SmoothForm.final_mem_diffeomorphStabilizer
        (SmoothForm.timeSlice_initialPart_mem_diffeomorphStabilizer hΦ T)) ∈ fluxGroup σ := by
    obtain ⟨Ψ, hΨ, hΨT⟩ := SmoothForm.mem_hamiltonianGroup.mp (h T)
    have := flux_sub_flux_mem_fluxGroup (SmoothForm.timeSlice_initialPart_mem_diffeomorphStabilizer
      hΦ T) hΨ.timeSlice_mem_diffeomorphStabilizer ((Φ.final_initialPart T).trans hΨT.symm)
    rwa [hΨ.flux_eq_zero, sub_zero] at this
  refine isHamiltonian_of_forall_flux_initialPart_eq_zero hΦ fun T ↦
    deRhamCohomology.homologyPeriod_injective ?_
  rw [map_zero]
  ext c
  -- The period on `c` of the flux of the truncation at time `S`, as an integral over `[0, S]`.
  set F : unitInterval → ℝ := fun S ↦ ∫ t in (0 : ℝ)..S, homologyPeriodHom
    (SmoothTwoForm.interiorₗ σ.val (Φ.smoothVelocity (projIcc 0 1 zero_le_one t)) :
      RoughForm J M ℝ 1) c
  have hFc : Continuous F :=
    (intervalIntegral.continuous_primitive (fun _ _ ↦
      (continuous_homologyPeriodHom_interiorₗ_smoothVelocity hΦ c).intervalIntegrable _ _) 0).comp
      continuous_subtypeVal
  have hrange : range F ⊆ range (closedFormHomologyPeriod σ) := by
    rintro _ ⟨S, rfl⟩
    have := homologyPeriod_mem_range_closedFormHomologyPeriod_of_mem_fluxGroup (hmem S) c
    rwa [homologyPeriod_flux_initialPart hΦ S c] at this
  have hsub := Set.Countable.isTotallyDisconnected
    (countable_range_closedFormHomologyPeriod σ) _ hrange
    (isPreconnected_range hFc)
  rw [homologyPeriod_flux_initialPart hΦ T c, _root_.zero_apply]
  have h0 : F 0 = 0 := intervalIntegral.integral_same
  exact (hsub (mem_range_self T) (mem_range_self 0)).trans h0

/-- Let `σ` be a closed two-form on a closed manifold. A diffeotopy `φ_t` is a Hamiltonian
diffeotopy of `σ` exactly when every `φ_t` is a Hamiltonian diffeomorphism of `σ`. -/
theorem isHamiltonian_iff_forall_timeSlice_mem_hamiltonianGroup [CompactSpace M]
    {σ : closedForms J M 2} {Φ : Diffeotopy J ∞ M} :
    Φ.IsHamiltonian σ.val ↔ ∀ t, Φ.timeSlice t ∈ SmoothForm.hamiltonianGroup σ.val :=
  ⟨IsHamiltonian.timeSlice_mem_hamiltonianGroup,
    isHamiltonian_of_forall_timeSlice_mem_hamiltonianGroup⟩

/-- **Smooth families in the Hamiltonian group, locally in time.** Let `σ` be a closed two-form on
a closed manifold and `ψ_s` a family of diffeomorphisms that is jointly smooth in `(s, x)` for `s`
in an open set `U ⊆ ℝ`, with `ψ_s` a Hamiltonian diffeomorphism of `σ` for every `s ∈ U`. Then for
every `t ∈ U`, the Eulerian field `X = (∂_s ψ_s) ∘ ψ_t⁻¹` of `ψ` at time `t` is a smooth vector
field, and the contraction `ι_X σ` of `σ` with it is exact. Nothing is assumed of `ψ_s` for
`s ∉ U`. -/
theorem _root_.TauCeti.SmoothTwoForm.exists_interiorₗ_eulerianField_mem_exactForms
    [CompactSpace M] {σ : closedForms J M 2} {ψ : ℝ → M ≃ₘ⟮J, J⟯ M} {U : Set ℝ} (hU : IsOpen U)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) (U ×ˢ univ))
    (hHam : ∀ s ∈ U, ψ s ∈ SmoothForm.hamiltonianGroup σ.val) {t : ℝ} (ht : t ∈ U) :
    ∃ X : Cₛ^∞⟮J; E, TangentSpace J (M := M)⟯,
      ⇑X = eulerianField J (fun s ↦ (ψ s).toEquiv) t ∧
        SmoothTwoForm.interiorₗ σ.val X ∈ exactForms J M 1 := by
  -- A smooth reparametrization `r u = t + ε sin u` of time, with values in `U` and `r 0 = t`.
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU t ht
  set ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  set r : ℝ → ℝ := fun u ↦ t + ε * Real.sin u with hr_def
  have hrU (u : ℝ) : r u ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, hr_def, add_sub_cancel_left, abs_mul, abs_of_pos hε]
    calc ε * |Real.sin u| ≤ ε * 1 := by gcongr; exact Real.abs_sin_le_one u
      _ < δ := by rw [mul_one]; exact half_lt_self hδ
  have hr0 : r 0 = t := by simp [hr_def]
  have hr' : HasDerivAt r ε 0 := by
    have h := ((Real.hasDerivAt_sin 0).const_mul ε).const_add t
    rwa [Real.cos_zero, mul_one] at h
  -- The family `φ_u = ψ_{r u} ∘ ψ_t⁻¹`, which starts at the identity, as a diffeotopy.
  set φ : ℝ → M ≃ₘ⟮J, J⟯ M := fun u ↦ (ψ t).symm.trans (ψ (r u)) with hφ_def
  have hψU {p : ℝ × M} (hp : p.1 ∈ U) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) p :=
    hψ.contMDiffAt (prod_mem_nhds (hU.mem_nhds hp) Filter.univ_mem)
  have hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ r :=
    (contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).contMDiff
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × M ↦ φ p.1 p.2) := fun p ↦
    (hψU (p := (r p.1, (ψ t).symm p.2)) (hrU p.1)).comp p
      ((hr.comp contMDiff_fst).prodMk ((ψ t).symm.contMDiff.comp contMDiff_snd) p)
  have hφ0 (x : M) : φ 0 x = x := by simp [hφ_def, hr0]
  set Φ := Diffeotopy.ofReal φ hφ hφ0
  have hΦ : Φ.IsHamiltonian σ.val := isHamiltonian_of_forall_timeSlice_mem_hamiltonianGroup
    fun s ↦ by
      have h : φ s = ψ (r s) * (ψ t)⁻¹ := by rw [Diffeomorph.mul_def, Diffeomorph.inv_def]
      rw [timeSlice_ofReal, h]
      exact mul_mem (hHam _ (hrU s)) (inv_mem (hHam t ht))
  -- The velocity of `Φ` at time `0` is `ε` times the Eulerian field of `ψ` at time `t`.
  have hfam : (fun u ↦ (φ u).toEquiv) =
      fun u ↦ (ψ t).toEquiv.symm.trans ((fun s ↦ (ψ s).toEquiv) (r u)) :=
    funext fun u ↦ Equiv.ext fun x ↦ by simp [hφ_def]
  have hvel : ⇑(Φ.smoothVelocity 0) = ε • eulerianField J (fun s ↦ (ψ s).toEquiv) t := by
    funext y
    have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) J (fun p : ℝ × M ↦ (ψ p.1).toEquiv p.2)
        (r 0, (ψ (r 0)).toEquiv.symm y) :=
      (hψU (p := (r 0, (ψ (r 0)).toEquiv.symm y)) (hrU 0)).mdifferentiableAt (by simp)
    rw [coe_smoothVelocity, velocity_ofReal, Set.Icc.coe_zero, hfam, eulerianField_const_trans,
      eulerianField_comp_apply (φ := fun s ↦ (ψ s).toEquiv) hd hr', hr0, Pi.smul_apply]
  refine ⟨ε⁻¹ • Φ.smoothVelocity 0, ?_, ?_⟩
  · rw [ContMDiffSection.coe_smul, hvel, inv_smul_smul₀ hε.ne']
  · rw [map_smul]
    exact Submodule.smul_mem _ _ (hΦ.interiorₗ_velocity_mem_exactForms 0)

end TauCeti.Diffeotopy

end
