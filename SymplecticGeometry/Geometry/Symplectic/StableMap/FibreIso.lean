/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
import SymplecticGeometry.Algebra.Group.End
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

/-!
# Arrows between the curves of a chart

This file is about the arrows between the curves of a chart `c : SymplecticGeometry.CurveChart
g n r` of stable curves, and the arrows `c.fibreIso γ b` that its group gives.

Every arrow from the curve over `b` to the curve over `b'` is the arrow `c.fibreIso δ b` of an
element `δ` of the group with `δ • b = b'`, followed by the transport along this equality
(`CurveChart.exists_fibreIso_comp_eqToHom_eq`). This follows from
`CurveChart.exists_smul_fibreHomeomorph_eq`, since an arrow from the curve over `b` to the curve
over `b'` is determined by where it sends the points of the total space (`CurveChart.hom_ext`).
For the unit of the group, `CurveChart.fibreIso_one_comp_eqToHom` says that the arrow is the
identity, `CurveChart.fibreIso_mul_comp_eqToHom` says that these arrows are multiplicative, and
`CurveChart.perm_stabilizerToAut` says that `stabilizerToAut b γ` permutes the
auxiliary marks as `fibreIso γ b` does. An arrow that sends each point of the fibre over `b` to
itself in the total space is an identity, read through `eqToHom`
(`CurveChart.exists_eq_eqToHom_of_fibreHomeomorph`). Likewise an element of the group that fixes
each point of the fibre over `b` is the unit (`CurveChart.eq_one_of_forall_smul_fibreHomeomorph_eq`,
and `CurveChart.eq_one_of_forall_smul_pointOf_eq` for the points given by an arrow to that curve).

The identification of a marked curve with a curve of the chart is unique once it keeps the label
of each auxiliary mark, when the chart has an injective homomorphism `p` from its group to the
permutations of the auxiliary marks such that each `c.fibreIso γ b` permutes them by `p γ`, as the
chart of a thickening datum of Floer trajectories has (`SymplecticGeometry.Floer.ThickeningDatum`,
with `p := α.permEquiv.toMonoidHom`):

* `CurveChart.exists_eq_eqToHom_of_perm_eq_refl`: an arrow from the curve over `b` to the curve
  over `b'` that fixes each auxiliary mark forces `b = b'` and is the identity, read through
  `eqToHom`; the next three statements follow from it;
* `CurveChart.eq_of_perm_eq_refl`: such an arrow forces `b = b'`;
* `CurveChart.eq_one_of_perm_eq_refl`: an automorphism of a curve of the chart that fixes each
  auxiliary mark is the identity;
* `CurveChart.sigma_mk_eq_of_perm_eq` and `CurveChart.auxiliaryIso_eq_of_perm_eq`: two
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

/-- **The arrows of the group are multiplicative**: `fibreIso (γ * δ) b`, followed by the
transport along `(γ * δ) • b = γ • δ • b`, is `fibreIso δ b` followed by `fibreIso γ (δ • b)`. -/
theorem fibreIso_mul_comp_eqToHom (γ δ : c.Γ) (b : c.B) :
    c.fibreIso (γ * δ) b ≫ eqToHom (congrArg c.fibre (mul_smul γ δ b)) =
      c.fibreIso δ b ≫ c.fibreIso γ (δ • b) :=
  c.hom_ext fun z ↦ by
    simp only [AuxiliaryMarkedCurve.comp_def, AuxiliaryIso.toIso_trans,
      Iso.gluedCurveHomeomorph_trans, Homeomorph.trans_apply, c.coe_fibreHomeomorph_eqToHom,
      ← c.smul_fibreHomeomorph, mul_smul]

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
  refine ⟨δ, rfl, c.hom_ext fun z ↦ ?_⟩
  rw [eqToHom_refl, Category.comp_id, ← c.smul_fibreHomeomorph, hδ]

/-- **An arrow between two curves of a chart that fixes the total space is an identity**: if an
arrow `f` from the curve over `b` to the curve over `b'` sends each point of the fibre over `b` to
itself in the total space, then `b = b'` and `f` is the identity, read through `eqToHom`. -/
theorem exists_eq_eqToHom_of_fibreHomeomorph {b b' : c.B} (f : c.fibre b ⟶ c.fibre b')
    (hf : ∀ z, (c.fibreHomeomorph b' (f.toIso.gluedCurveHomeomorph z) : c.X) =
      c.fibreHomeomorph b z) :
    ∃ h : b = b', f = eqToHom (congrArg c.fibre h) := by
  obtain rfl : b' = b := c.eq_of_fibreHomeomorph (fun z ↦ f.toIso z) fun z ↦ by
    simpa [Iso.gluedCurveHomeomorph_mk] using hf (Quotient.mk _ z)
  refine ⟨rfl, c.hom_ext fun z ↦ ?_⟩
  simpa [AuxiliaryMarkedCurve.id_def] using hf z

/-- **An element of the group that fixes the fibre over `b` pointwise is the unit**: it fixes `b`,
and the automorphism of the curve over `b` that it induces acts on the fibre as the identity does,
so it is the identity, and the stabilizer of `b` maps injectively to these automorphisms
(`CurveChart.bijective_stabilizerToAut`). -/
theorem eq_one_of_forall_smul_fibreHomeomorph_eq {b : c.B} {δ : c.Γ}
    (h : ∀ z, δ • (c.fibreHomeomorph b z : c.X) = c.fibreHomeomorph b z) : δ = 1 := by
  have hb : δ • b = b := by
    obtain ⟨y, hy⟩ := c.family.nonempty_fibre b
    obtain ⟨z, -⟩ := (c.fibreHomeomorph b).surjective ⟨y, hy⟩
    have := congrArg c.family.proj (h z)
    rwa [c.proj_smul, c.family.mem_fibre_iff.mp (c.fibreHomeomorph b z).property] at this
  refine congrArg Subtype.val ((c.bijective_stabilizerToAut b).1
    (((c.stabilizerToAut_eq_iff b ⟨δ, hb⟩ 1).2 fun z ↦ ?_).trans (map_one _).symm))
  rw [h z, ← (c.stabilizerToAut_eq_iff b 1 1).1 (map_one _) z, OneMemClass.coe_one, one_smul]

/-- **An element of the group that fixes the points given by an arrow to a fibre is the unit**:
if `δ` fixes the point `c.pointOf φ w` of the total space for every point `w` of the source of an
arrow `φ` to the curve over `b`, then `δ = 1`, since these points fill the fibre over `b`. -/
theorem eq_one_of_forall_smul_pointOf_eq {ι Flag : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    {δ : c.Γ} (h : ∀ w, δ • c.pointOf φ w = c.pointOf φ w) : δ = 1 :=
  c.eq_one_of_forall_smul_fibreHomeomorph_eq fun q ↦ by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    obtain ⟨w, rfl⟩ := EquivLike.surjective φ z
    simpa only [pointOf_def] using h w

variable {c} (p : c.Γ →* Equiv.Perm (Fin r)) (hp : Function.Injective p)
  (hperm : ∀ γ b, (c.fibreIso γ b).perm = p γ)
include hp hperm

/-- **An arrow between curves of the chart that fixes each auxiliary mark is an identity**: it
lies over one point and is the identity, read through `eqToHom`, when each arrow `fibreIso γ b`
permutes the auxiliary marks by `p γ`, for an injective homomorphism `p` from the group of the
chart to the permutations of the auxiliary marks. -/
theorem exists_eq_eqToHom_of_perm_eq_refl {b b' : c.B} (f : c.fibre b ⟶ c.fibre b')
    (hf : f.perm = Equiv.refl _) : ∃ h : b = b', f = eqToHom (congrArg c.fibre h) := by
  obtain ⟨δ, rfl, rfl⟩ := c.exists_fibreIso_comp_eqToHom_eq f
  obtain rfl : δ = 1 := hp <| by
    rw [map_one, Equiv.Perm.one_def]
    simpa [AuxiliaryMarkedCurve.comp_def, hperm] using hf
  refine ⟨(one_smul c.Γ b).symm, ?_⟩
  rw [← cancel_mono (eqToHom (congrArg c.fibre (one_smul c.Γ b)))]
  simp

/-- **An arrow between curves of the chart that fixes each auxiliary mark lies over one point**,
when each arrow `fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective
homomorphism `p` from the group of the chart to the permutations of the auxiliary marks. -/
theorem eq_of_perm_eq_refl {b b' : c.B} (f : c.fibre b ⟶ c.fibre b')
    (hf : f.perm = Equiv.refl _) : b = b' :=
  (exists_eq_eqToHom_of_perm_eq_refl p hp hperm f hf).1

/-- **An automorphism of a curve of the chart that fixes each auxiliary mark is the identity**,
when each arrow `fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective
homomorphism `p` from the group of the chart to the permutations of the auxiliary marks. -/
theorem eq_one_of_perm_eq_refl {b : c.B} {e : AuxiliaryAut 𝓘(ℂ) ∞ (c.fibre b).marking}
    (he : e.perm = Equiv.refl _) : e = 1 := by
  obtain ⟨_, h⟩ := exists_eq_eqToHom_of_perm_eq_refl p hp hperm (e : c.fibre b ⟶ c.fibre b) he
  rwa [eqToHom_refl, AuxiliaryMarkedCurve.id_def, ← AuxiliaryAut.one_def] at h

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
  obtain ⟨rfl, he⟩ := exists_eq_eqToHom_of_perm_eq_refl p hp hperm
    (φ.symm.trans φ' : c.fibre b ⟶ c.fibre b')
    (by rw [AuxiliaryIso.perm_trans, AuxiliaryIso.perm_symm, h, Equiv.symm_trans_self])
  rw [eqToHom_refl, AuxiliaryMarkedCurve.id_def] at he
  simpa [← AuxiliaryIso.trans_assoc] using (congrArg φ.trans he).symm

/-- **Two isomorphisms onto a curve of the chart that permute the auxiliary marks alike are
equal**, when each arrow `fibreIso γ b` permutes the auxiliary marks by `p γ`, for an injective
homomorphism `p` from the group of the chart to the permutations of the auxiliary marks. -/
theorem auxiliaryIso_eq_of_perm_eq {ι Flag : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B} {φ φ' : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking}
    (h : φ.perm = φ'.perm) : φ = φ' :=
  eq_of_heq (Sigma.mk.inj_iff.mp (sigma_mk_eq_of_perm_eq p hp hperm h)).2

end SymplecticGeometry.CurveChart

end
