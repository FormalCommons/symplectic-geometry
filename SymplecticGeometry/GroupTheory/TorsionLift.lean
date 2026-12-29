/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.Torsion
import TauCeti.Algebra.Module.Torsion.Free.Quotient

/-!
# Lifting homomorphisms off the torsion subgroup

Let `G` be a finitely generated abelian group, `V` an abelian group and `Λ` a subgroup of `V`. A
homomorphism `f : G →+ V ⧸ Λ` is the reduction modulo `Λ` of a homomorphism `G →+ V` as soon as
it vanishes on the torsion subgroup of `G`. This is the case `R = ℤ`, with the reduction
`V → V ⧸ Λ` as the surjection, of Tau Ceti's `TauCeti.exists_comp_eq_of_torsion_le_ker`, which
lifts linear maps that kill torsion along surjections, over a principal ideal domain.

Conversely, a homomorphism into a torsion-free monoid is trivial on torsion, since it sends
torsion elements to torsion elements. So when `V` has no torsion, the reduction modulo `Λ` of a
homomorphism `G →+ V` vanishes on torsion. The statement `CommGroup.torsion_le_ker` is the group
counterpart of Tau Ceti's `LinearMap.torsion_le_ker`, which is about modules over a domain.

This is used for the flux homomorphism of a Hamiltonian fibration, whose target is a quotient
`H¹(F) ⧸ Γ` of a real vector space by the flux group.

## Main results

* `CommGroup.torsion_le_ker`: a homomorphism into a torsion-free monoid is trivial on the torsion
  subgroup of its source; its additive form is `AddCommGroup.torsion_le_ker`.
* `AddMonoidHom.exists_lift_of_torsion_le_ker`: a homomorphism from a finitely generated abelian
  group to `V ⧸ Λ` that vanishes on torsion is the reduction of a homomorphism to `V`.
* `AddMonoidHom.torsion_le_ker_of_lift`: for `V` torsion-free, the reduction of a homomorphism
  to `V` vanishes on torsion.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

namespace CommGroup

variable {G H : Type*} [CommGroup G] [Monoid H]

/-- A homomorphism into a torsion-free monoid is trivial on the torsion subgroup of its
source. -/
@[to_additive /-- A homomorphism into a torsion-free additive monoid vanishes on the torsion
subgroup of its source. -/]
theorem torsion_le_ker [IsMulTorsionFree H] (g : G →* H) : torsion G ≤ g.ker :=
  fun x hx ↦ (isOfFinOrder_iff_eq_one (g x)).mp (g.isOfFinOrder hx)

end CommGroup

namespace AddMonoidHom

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] {Λ : AddSubgroup V}

/-- A homomorphism `f : G →+ V ⧸ Λ` from a finitely generated abelian group that vanishes on the
torsion subgroup of `G` is the reduction modulo `Λ` of a homomorphism `g : G →+ V`. -/
theorem exists_lift_of_torsion_le_ker [AddGroup.FG G] (f : G →+ V ⧸ Λ)
    (hf : AddCommGroup.torsion G ≤ f.ker) :
    ∃ g : G →+ V, (QuotientAddGroup.mk' Λ).comp g = f := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 ‹_›
  obtain ⟨g, hg⟩ := TauCeti.exists_comp_eq_of_torsion_le_ker
    (g := (QuotientAddGroup.mk' Λ).toIntLinearMap) (QuotientAddGroup.mk'_surjective Λ)
    (φ := f.toIntLinearMap) fun x hx ↦
      hf (by rwa [← Submodule.torsion_int, Submodule.mem_toAddSubgroup])
  exact ⟨g.toAddMonoidHom, ext fun x ↦ congr($hg x)⟩

/-- If `V` is torsion-free, the reduction modulo `Λ` of a homomorphism `g : G →+ V` vanishes on
the torsion subgroup of `G`. -/
theorem torsion_le_ker_of_lift [IsAddTorsionFree V] {f : G →+ V ⧸ Λ} {g : G →+ V}
    (h : (QuotientAddGroup.mk' Λ).comp g = f) : AddCommGroup.torsion G ≤ f.ker := by
  subst h
  intro x hx
  rw [mem_ker, comp_apply, mem_ker.mp (AddCommGroup.torsion_le_ker g hx), map_zero]

end AddMonoidHom

end
