/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Lifting homomorphisms to a quotient group off the torsion subgroup

Let `G` be a finitely generated abelian group and `Λ` an additive subgroup of an abelian group
`V`. A homomorphism `f : G →+ V ⧸ Λ` lifts to a homomorphism `G →+ V` as soon as it vanishes on
the torsion subgroup of `G`: the quotient of `G` by its torsion is a finitely generated
torsion-free abelian group, hence a free `ℤ`-module, and a free module lifts along the surjection
`V → V ⧸ Λ`. When `V` has no torsion, the converse holds, since a homomorphism `G →+ V` sends
torsion elements to torsion elements.

This is used for the flux homomorphism of a Hamiltonian fibration, whose target is a quotient
`H¹(F) ⧸ Γ` of a real vector space by the flux group.

## Main results

* `AddMonoidHom.exists_lift_of_torsion_le_ker`: a homomorphism from a finitely generated abelian
  group to `V ⧸ Λ` that vanishes on torsion is the reduction of a homomorphism to `V`.
* `AddMonoidHom.torsion_le_ker_of_lift`: for `V` torsion-free, the reduction of a homomorphism
  to `V` vanishes on torsion.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

namespace AddMonoidHom

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] {Λ : AddSubgroup V}

/-- A homomorphism `f : G →+ V ⧸ Λ` from a finitely generated abelian group that vanishes on the
torsion subgroup of `G` is the reduction modulo `Λ` of a homomorphism `g : G →+ V`. -/
theorem exists_lift_of_torsion_le_ker [AddGroup.FG G] (f : G →+ V ⧸ Λ)
    (hf : AddCommGroup.torsion G ≤ f.ker) :
    ∃ g : G →+ V, (QuotientAddGroup.mk' Λ).comp g = f := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (QuotientAddGroup.mk' Λ).toIntLinearMap
    (QuotientAddGroup.lift _ f hf).toIntLinearMap (QuotientAddGroup.mk'_surjective Λ)
  refine ⟨h.toAddMonoidHom.comp (QuotientAddGroup.mk' (AddCommGroup.torsion G)), ?_⟩
  ext x
  simpa using congr($hh (QuotientAddGroup.mk' _ x))

/-- If `V` is torsion-free, the reduction modulo `Λ` of a homomorphism `g : G →+ V` vanishes on
the torsion subgroup of `G`. -/
theorem torsion_le_ker_of_lift [IsAddTorsionFree V] {f : G →+ V ⧸ Λ} {g : G →+ V}
    (h : (QuotientAddGroup.mk' Λ).comp g = f) : AddCommGroup.torsion G ≤ f.ker := by
  subst h
  intro x hx
  have : g x ∈ AddCommGroup.torsion V := AddCommGroup.le_comap_torsion g hx
  rw [AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mp ‹_›, AddSubgroup.mem_bot] at this
  simp [this]

end AddMonoidHom

end
