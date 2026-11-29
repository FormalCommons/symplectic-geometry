/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PathIntegral
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Periodize
import SymplecticGeometry.Algebra.Order.Floor.Ring
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LoopClass
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve

/-!
# Exactness of closed `1`-forms from their periods on periodic loops

Tau Ceti's `TauCeti.mem_exactForms_one_iff_forall_pathIntegral_eq_zero` detects exactness of a
closed smooth real `1`-form by its integrals along smooth curves `γ : ℝ → M` with
`γ 0 = γ 1 = x₀`. Such a curve need not be periodic. This file shows that the integrals along
smooth `1`-periodic curves `c : ℝ → M` over `[0, 1]` detect exactness as well.

There are two versions, neither of which implies the other. The first needs a preconnected
manifold, which may have a boundary. A curve `γ` with `γ 0 = γ 1` is first flattened near both
ends by the collared smooth transition `ρ = TauCeti.collaredSmoothTransition` and then
periodized: `c t = γ (ρ (fract t))`, which is smooth by
`TauCeti.contMDiff_comp_collaredSmoothTransition_fract`. On `(0, 1)` the curve `c` is `γ ∘ ρ`,
whose integral is that of `γ` by reparametrization invariance (`TauCeti.pathIntegral_comp`).

The second needs a manifold without boundary, connected or not, and goes through the periods on
`H₁(M; ℤ)` (`TauCeti.deRhamCohomology.homologyPeriod`), which determine a class of degree one.
The classes of loops generate `H₁(M; ℤ)`
(`TauCeti.HurewiczOne.mem_of_forall_H₁AddEquivHomology_loopClass_mem`), and each loop is
homotopic to one given by a smooth `1`-periodic curve (`Path.exists_homotopic_contMDiff_periodic`).

## Main results

* `TauCeti.pathIntegral_comp_collaredSmoothTransition_fract`: the integral over `[0, 1]` along
  the periodization `t ↦ γ (ρ (fract t))` of a curve `γ` is that along `γ`.
* `TauCeti.mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero`: a closed smooth real
  `1`-form on a preconnected manifold is exact exactly when its integrals over `[0, 1]` along all
  smooth `1`-periodic curves vanish.
* `TauCeti.deRhamCohomology.eq_zero_of_forall_homologyPeriod_loopClass_eq_zero`: on a Hausdorff
  manifold without boundary, a class of degree one whose periods vanish on the classes of loops
  given by smooth `1`-periodic curves is zero.
* `TauCeti.mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero_of_boundaryless`: the
  previous result read through line integrals. On a Hausdorff manifold without boundary,
  connected or not, a closed smooth real `1`-form is exact exactly when its integrals over
  `[0, 1]` along all smooth `1`-periodic curves vanish.

## References

* [R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982]
* M. Farber, *Topology of Closed One-Forms*, Section 1.1 (the homomorphism of periods
  `H₁(M; ℤ) → ℝ`).
-/

public section

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The integral over `[0, 1]` of a continuous `1`-form along the periodization
`t ↦ γ (ρ (fract t))` of a `C¹` curve `γ`, flattened near the ends by the collared smooth
transition `ρ`, is its integral along `γ` over `[0, 1]`. -/
theorem pathIntegral_comp_collaredSmoothTransition_fract [IsManifold I 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : RoughForm I M F 1} (hφ : IsSmoothForm I 0 φ) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    pathIntegral φ (fun t ↦ γ (collaredSmoothTransition (Int.fract t))) 0 1 =
      pathIntegral φ γ 0 1 := by
  have hρ : ContDiff ℝ 1 collaredSmoothTransition := contDiff_collaredSmoothTransition (by simp)
  have hfr : EqOn (fun t ↦ γ (collaredSmoothTransition (Int.fract t)))
      (γ ∘ collaredSmoothTransition) (uIoo 0 1) :=
    (Int.eqOn_comp_fract_Ico (γ ∘ collaredSmoothTransition)).mono
      ((uIoo_of_le zero_le_one).trans_subset Ioo_subset_Ico_self)
  rw [pathIntegral_congr_of_eqOn_uIoo hfr,
    pathIntegral_comp hφ hγ (σ' := deriv collaredSmoothTransition)
      (fun t _ ↦ (hρ.differentiable one_ne_zero t).hasDerivAt)
      (hρ.continuous_deriv le_rfl).continuousOn,
    collaredSmoothTransition_zero, collaredSmoothTransition_one]

/-- **Periodic loops detect exactness.** A closed smooth real `1`-form on a preconnected manifold
is exact exactly when its integral over `[0, 1]` along every smooth `1`-periodic curve vanishes.

On a manifold without boundary, connected or not, see
`TauCeti.mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero_of_boundaryless`. -/
theorem mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I ∞ M] [PreconnectedSpace M] {φ : SmoothForm I M ℝ 1}
    (hφ : φ ∈ closedForms I M 1) :
    φ ∈ exactForms I M 1 ↔ ∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → Function.Periodic c 1 →
      pathIntegral (φ : RoughForm I M ℝ 1) c 0 1 = 0 := by
  refine ⟨fun he c hc hcp ↦ pathIntegral_eq_zero_of_mem_exactForms he (hc.of_le (by simp))
    (by simpa using (hcp 0).symm), fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · convert (exactForms I M 1).zero_mem
    exact SmoothBundleForm.ext fun x ↦ isEmptyElim x
  rw [mem_exactForms_one_iff_forall_pathIntegral_eq_zero hφ x₀]
  intro γ hγ hγ₀ hγ₁
  rw [← pathIntegral_comp_collaredSmoothTransition_fract (φ.isSmoothForm.of_le (by simp))
    (hγ.of_le (by simp))]
  exact h _ (contMDiff_comp_collaredSmoothTransition_fract le_rfl hγ (hγ₀.trans hγ₁.symm))
    ((Int.fract_periodic ℝ).comp (γ ∘ collaredSmoothTransition))

section Boundaryless

open HurewiczOne

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **Smooth periodic loops detect classes of degree one.** On a Hausdorff manifold without
boundary, a de Rham class `c` of degree one whose period vanishes on the class in `H₁(M; ℤ)` of
every loop that agrees on `[0, 1]` with a smooth `1`-periodic curve is zero. The manifold need
not be connected.

For the same criterion stated with line integrals see
`TauCeti.mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero_of_boundaryless`. -/
theorem deRhamCohomology.eq_zero_of_forall_homologyPeriod_loopClass_eq_zero
    {c : deRhamCohomology I M 1}
    (h : ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → Function.Periodic γ 1 →
      ∀ {x : M} (q : Path x x), (∀ t : unitInterval, q t = γ t) →
        homologyPeriod c (H₁AddEquivHomology ℤ (.of M) (loopClass ℤ (X := .of M) q)) = 0) :
    c = 0 := by
  refine homologyPeriod_injective (AddMonoidHom.ext fun z ↦ ?_)
  rw [map_zero, AddMonoidHom.zero_apply, ← AddMonoidHom.mem_ker]
  -- The classes on which the period of `c` vanishes form a subgroup containing those of loops.
  refine mem_of_forall_H₁AddEquivHomology_loopClass_mem (RingEquiv.refl ℤ) (fun x p ↦ ?_) z
  obtain ⟨γ, hγ, hγp, q, hq, hpq⟩ := Path.exists_homotopic_contMDiff_periodic (J := I) ⊤ p
  rw [AddMonoidHom.mem_ker, loopClass_eq_of_homotopic hpq]
  exact h γ hγ hγp q hq

/-- **Periodic loops detect exactness on a manifold without boundary.** On a Hausdorff manifold
without boundary, connected or not, a closed smooth real `1`-form is exact exactly when its
integral over `[0, 1]` along every smooth `1`-periodic curve vanishes.

This is `TauCeti.deRhamCohomology.eq_zero_of_forall_homologyPeriod_loopClass_eq_zero` read
through line integrals. On a preconnected manifold, which may have a boundary, see
`TauCeti.mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero`. -/
theorem mem_exactForms_one_iff_forall_periodic_pathIntegral_eq_zero_of_boundaryless
    {φ : SmoothForm I M ℝ 1} (hφ : φ ∈ closedForms I M 1) :
    φ ∈ exactForms I M 1 ↔ ∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → Function.Periodic c 1 →
      pathIntegral (φ : RoughForm I M ℝ 1) c 0 1 = 0 := by
  refine ⟨fun he c hc hcp ↦ pathIntegral_eq_zero_of_mem_exactForms he (hc.of_le (by simp))
    (by simpa using (hcp 0).symm), fun h ↦ ?_⟩
  rw [← deRhamCohomology.mk_eq_zero_iff I 1 ⟨φ, hφ⟩]
  refine deRhamCohomology.eq_zero_of_forall_homologyPeriod_loopClass_eq_zero
    fun γ hγ hγp x q hq ↦ ?_
  rw [deRhamCohomology.homologyPeriod_mk, homologyPeriodHom_loopClass,
    pathClassIntegral_mk_eq_pathIntegral (φ.isSmoothForm.of_le (by simp))
      ((mem_closedForms I _).mp hφ) (hγ.of_le (by simp)) hq]
  exact h γ hγ hγp

end Boundaryless

end TauCeti

end
