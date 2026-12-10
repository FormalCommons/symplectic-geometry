/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.CompactSupport
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality

/-!
# Nondegeneracy of the Poincaré pairing in degrees `1` and `m - 1`

On a compact boundaryless oriented manifold `M` of dimension `m = 1 + l`, a closed `l`-form `β`
with `∫_M γ ∧ β = 0` for every closed one-form `γ` is exact. In other words, the Poincaré pairing
`H^1_dR(M) × H^l_c(M) → ℝ` (Tau Ceti's `TauCeti.poincarePairing`, where `H^l_c(M) = H^l_dR(M)` as
`M` is compact) is nondegenerate in its second argument.

This follows from Tau Ceti's Poincaré duality `TauCeti.bijective_poincarePairing`: every linear
form on `H^l_c(M)` is the pairing with a class of degree one, so a class that pairs to zero with
all of `H^1_dR(M)` is killed by every linear form, hence is zero. The invariance of the integral
under a change of the first form by an exact one is Tau Ceti's
`TauCeti.integralTopForm_wedge_eq_of_sub_mem_exactForms`.

## Main results

* `TauCeti.integralTopForm_wedge_eq_of_sub_mem_exactForms_right`: on a closed oriented manifold,
  `∫_M γ ∧ β` for closed `γ` and `β` depends only on the de Rham class of `β`.
* `TauCeti.mem_exactForms_of_forall_integralTopForm_wedge_eq_zero`: a closed `l`-form on a closed
  oriented `(1 + l)`-manifold that integrates to zero against every closed one-form is exact.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 0, §6.
* [R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §5.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- On a compact boundaryless Hausdorff manifold with an orientation `o` of dimension `k + l`,
the integral `∫_M γ ∧ β` of a closed `k`-form `γ` against a closed `l`-form `β` depends only on
the de Rham class of `β`: it is unchanged when `β` is replaced by any `η` with `β - η` exact,
such an `η` being closed as well. -/
theorem integralTopForm_wedge_eq_of_sub_mem_exactForms_right
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) {γ : SmoothForm I M ℝ k}
    (hγ : γ ∈ closedForms I M k) {β η : SmoothForm I M ℝ l} (hβ : β ∈ closedForms I M l)
    (hβη : β - η ∈ exactForms I M l) :
    integralTopForm o (RoughForm.wedge (γ : RoughForm I M ℝ k) (β : RoughForm I M ℝ l)) =
      integralTopForm o (RoughForm.wedge (γ : RoughForm I M ℝ k) (η : RoughForm I M ℝ l)) := by
  have hη : η ∈ closedForms I M l := by
    simpa using sub_mem hβ (exactForms_le_closedForms I l hβη)
  have hc := (compactlySupportedClosedForms_eq_closedForms I (M := M) l).ge
  have hcls : compactlySupportedDeRhamCohomology.mk I l ⟨β, hc hβ⟩ =
      compactlySupportedDeRhamCohomology.mk I l ⟨η, hc hη⟩ := by
    rwa [compactlySupportedDeRhamCohomology.mk_eq_mk_iff,
      exactCompactlySupportedForms_eq_exactForms]
  rw [← poincarePairing_mk o ⟨γ, hγ⟩ ⟨β, hc hβ⟩, hcls, poincarePairing_mk]

/-- **Nondegeneracy of the Poincaré pairing in degrees `(1, l)`**: on a compact boundaryless
Hausdorff manifold with an orientation `o` of dimension `1 + l`, a closed `l`-form `β` such that
`∫_M γ ∧ β = 0` for every closed one-form `γ` is exact. -/
theorem mem_exactForms_of_forall_integralTopForm_wedge_eq_zero
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {l : ℕ}
    (o : Manifold.Orientation I M (Fin (1 + l))) {β : SmoothForm I M ℝ l}
    (hβ : β ∈ closedForms I M l)
    (h : ∀ γ ∈ closedForms I M 1,
      integralTopForm o (RoughForm.wedge (γ : RoughForm I M ℝ 1) (β : RoughForm I M ℝ l)) = 0) :
    β ∈ exactForms I M l := by
  have hc := (compactlySupportedClosedForms_eq_closedForms I (M := M) l).ge hβ
  refine (exactCompactlySupportedForms_eq_exactForms (I := I) (M := M) l).le
    ((compactlySupportedDeRhamCohomology.mk_eq_zero_iff I l ⟨β, hc⟩).1 ?_)
  -- Every linear form on `H^l_c(M)` is the pairing with a class of degree one.
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f ↦ ?_
  obtain ⟨c, rfl⟩ := (bijective_poincarePairing o).2 f
  obtain ⟨γ, rfl⟩ := deRhamCohomology.mk_surjective I 1 c
  rw [poincarePairing_mk]
  exact h γ γ.property

end TauCeti

end
