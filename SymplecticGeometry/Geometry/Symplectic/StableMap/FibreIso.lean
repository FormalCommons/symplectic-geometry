/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

/-!
# Arrows between the curves of a chart

This file is about the arrows between the curves of a chart `c : SymplecticGeometry.CurveChart
g n r` of stable curves, and the arrows `c.fibreIso γ b` that its group gives.

Every arrow from the curve over `b` to the curve over `b'` is the arrow `c.fibreIso δ b` of an
element `δ` of the group with `δ • b = b'`, followed by the transport along this equality
(`CurveChart.exists_fibreIso_comp_eqToHom_eq`). This follows from
`CurveChart.exists_smul_fibreHomeomorph_eq`, since an isomorphism of the curve over `b` with the
curve over `b'` is determined by where it sends the points of the total space
(`CurveChart.iso_ext`). For the unit of the group, `CurveChart.fibreIso_one_comp_eqToHom` says
that the arrow is the identity, and `CurveChart.perm_stabilizerToAut` says that
`stabilizerToAut b γ` permutes the auxiliary marks as `fibreIso γ b` does.

The identification of a marked curve with a curve of the chart is unique once it keeps the label
of each auxiliary mark, when the chart has an injective homomorphism `p` from its group to the
permutations of the auxiliary marks such that each `c.fibreIso γ b` permutes them by `p γ`, as the
chart of a thickening datum of Floer trajectories has (`SymplecticGeometry.Floer.ThickeningDatum`,
with `p := α.permEquiv.toMonoidHom`):

* `CurveChart.eq_one_of_perm_eq_refl`: an automorphism of a curve of the chart that fixes each
  auxiliary mark is the identity;
* `CurveChart.eq_of_perm_eq_refl`: an arrow from the curve over `b` to the curve over `b'` that
  fixes each auxiliary mark forces `b = b'`;
* `CurveChart.auxiliaryIso_eq_of_perm_eq` and `CurveChart.sigma_mk_eq_of_perm_eq`: two
  isomorphisms from a marked curve onto curves of the chart that permute the auxiliary marks alike
  lie over the same point and are equal.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1 and Definition 10.3.1.
-/

public noncomputable section

open scoped Manifold

namespace SymplecticGeometry.CurveChart

open CategoryTheory TauCeti.NodalGluing
open scoped ContDiff

variable {g n r : ℕ} (c : CurveChart g n r)


/-- **The arrow of the unit of the group is the identity**: `fibreIso 1 b`, followed by the
transport along `1 • b = b`, is the identity arrow of the curve over `b`. -/
@[simp]
theorem fibreIso_one_comp_eqToHom (b : c.B) :
    c.fibreIso 1 b ≫ eqToHom (congrArg c.fibre (one_smul c.Γ b)) = 𝟙 (c.fibre b) := by
  simpa [stabilizerToAut_def, AuxiliaryAut.one_def, ← AuxiliaryMarkedCurve.id_def] using
    map_one (c.stabilizerToAut b)

/-- The automorphism `stabilizerToAut b γ` permutes the auxiliary marks as `fibreIso γ b`
does. -/
@[simp]
theorem perm_stabilizerToAut (b : c.B) (γ : MulAction.stabilizer c.Γ b) :
    (c.stabilizerToAut b γ).perm = (c.fibreIso γ b).perm := by
  simp [stabilizerToAut_def, AuxiliaryMarkedCurve.comp_def]

/-- **Every arrow between two curves of a chart is the arrow of an element of its group**: an
arrow `f` from the curve over `b` to the curve over `b'` is `fibreIso δ b`, followed by the
transport along `δ • b = b'`, for some `δ` in the group of the chart. -/
theorem exists_fibreIso_comp_eqToHom_eq {b b' : c.B} (f : c.fibre b ⟶ c.fibre b') :
    ∃ δ : c.Γ, ∃ h : δ • b = b', c.fibreIso δ b ≫ eqToHom (congrArg c.fibre h) = f := by
  obtain ⟨δ, rfl, hδ⟩ := c.exists_smul_fibreHomeomorph_eq f
  refine ⟨δ, rfl, AuxiliaryIso.toIso_injective (c.iso_ext fun z ↦ ?_)⟩
  rw [eqToHom_refl, Category.comp_id, ← c.smul_fibreHomeomorph, hδ]

variable {c} (p : c.Γ →* Equiv.Perm (Fin r)) (hp : Function.Injective p)
  (hperm : ∀ γ b, (c.fibreIso γ b).perm = p γ)
include hp hperm

/-- **An automorphism of a curve of the chart that fixes each auxiliary mark is the identity**,
when each arrow `fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective
homomorphism `p` from the group of the chart to the permutations of the auxiliary marks. -/
theorem eq_one_of_perm_eq_refl {b : c.B} {e : AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking}
    (he : e.perm = Equiv.refl _) : e = 1 := by
  obtain ⟨σ, rfl⟩ := (c.bijective_stabilizerToAut b).2 e
  rw [perm_stabilizerToAut, hperm, ← Equiv.Perm.one_def, ← map_one p] at he
  rw [show σ = 1 from Subtype.ext (hp he), map_one]

/-- **An arrow between curves of the chart that fixes each auxiliary mark lies over one point**,
when each arrow `fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective
homomorphism `p` from the group of the chart to the permutations of the auxiliary marks. -/
theorem eq_of_perm_eq_refl {b b' : c.B} (f : c.fibre b ⟶ c.fibre b')
    (hf : f.perm = Equiv.refl _) : b = b' := by
  obtain ⟨δ, rfl, rfl⟩ := c.exists_fibreIso_comp_eqToHom_eq f
  have hδ : p δ = p 1 := by
    rw [map_one, Equiv.Perm.one_def]
    simpa [AuxiliaryMarkedCurve.comp_def, hperm] using hf
  rw [hp hδ, one_smul]

/-- **Two isomorphisms onto a curve of the chart that permute the auxiliary marks alike are
equal**, when each arrow `fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective
homomorphism `p` from the group of the chart to the permutations of the auxiliary marks. -/
theorem auxiliaryIso_eq_of_perm_eq {ι Flag : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B} {φ φ' : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking}
    (h : φ.perm = φ'.perm) : φ = φ' := by
  have h₁ : (φ.symm.trans φ' : AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking) = 1 :=
    eq_one_of_perm_eq_refl p hp hperm (by
      rw [AuxiliaryIso.perm_trans, AuxiliaryIso.perm_symm, h, Equiv.symm_trans_self])
  rw [AuxiliaryAut.one_def] at h₁
  rw [← AuxiliaryIso.trans_refl φ, ← h₁, ← AuxiliaryIso.trans_assoc, AuxiliaryIso.self_trans_symm,
    AuxiliaryIso.refl_trans]

/-- **A marked curve determines the point of the chart and the isomorphism onto its curve**: two
pairs of a point `b` of the base and an isomorphism from a marked curve onto the curve over `b`
are equal if the two isomorphisms permute the auxiliary marks alike, when each arrow
`fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective homomorphism `p` from the
group of the chart to the permutations of the auxiliary marks. -/
theorem sigma_mk_eq_of_perm_eq {ι Flag : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
    {m : Marking d (Fin n ⊕ Fin r)} {b b' : c.B} {φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking}
    {φ' : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b').marking} (h : φ.perm = φ'.perm) :
    (⟨b, φ⟩ : Σ b, AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) = ⟨b', φ'⟩ := by
  obtain rfl : b = b' := eq_of_perm_eq_refl p hp hperm (φ.symm.trans φ' : c.fibre b ⟶ c.fibre b')
    (by rw [AuxiliaryIso.perm_trans, AuxiliaryIso.perm_symm, h, Equiv.symm_trans_self])
  rw [auxiliaryIso_eq_of_perm_eq p hp hperm h]

end SymplecticGeometry.CurveChart

end
