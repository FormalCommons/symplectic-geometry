/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Orbits of a sigma type of torsors

Let `α i` be torsors under an additive group `G`, indexed by `i : ι`. The group `G` acts on the
sigma type `Σ i, α i` fibrewise (`Sigma.vadd_mk`). This file records that this action is free,
that its orbits are exactly the fibres, and hence that its orbit space is `ι`.

## Main definitions

* `Sigma.addOrbitRelQuotientEquiv`: the orbit space of `Σ i, α i` is equivalent to `ι`, by the
  index of a point.

## Main results

* `Sigma.vadd_eq_self_iff`: the action of `G` on `Σ i, α i` is free.
* `Sigma.addOrbitRel_iff`: two points lie in one orbit exactly when they lie in one fibre.
* `Sigma.instFiniteAddOrbitRelQuotient`: for finite `ι` there are finitely many orbits.

Tau Ceti's `MulAction.orbitRelQuotientSigmaEquiv` describes the orbit space of a fibrewise
multiplicative action on a sigma type for arbitrary fibres; here the fibres are torsors, so that
each fibre is a single orbit.
-/

public section

namespace Sigma

variable {G ι : Type*} [AddGroup G] {α : ι → Type*} [∀ i, AddTorsor G (α i)]

/-- **The action of a group on a sigma type of torsors under it is free.** -/
theorem vadd_eq_self_iff {g : G} {p : Σ i, α i} : g +ᵥ p = p ↔ g = 0 := by
  obtain ⟨i, a⟩ := p
  rw [vadd_mk, mk.inj_iff, heq_iff_eq, ← vadd_right_cancel_iff a, zero_vadd]
  exact and_iff_right rfl

/-- **The orbits of a sigma type of torsors are its fibres**: two points lie in one orbit exactly
when they have the same index. -/
theorem addOrbitRel_iff {p q : Σ i, α i} :
    AddAction.orbitRel G (Σ i, α i) p q ↔ p.1 = q.1 := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ by rw [← hg]; rfl, ?_⟩
  rintro (rfl : i = j)
  exact ⟨a -ᵥ b, by rw [vadd_mk, vsub_vadd]⟩

/-- The orbit space of a sigma type of torsors is the index type: an orbit goes to the common
index of its points. The inverse sends `i` to the orbit of any point of `α i`, the torsors being
nonempty. -/
noncomputable def addOrbitRelQuotientEquiv :
    AddAction.orbitRel.Quotient G (Σ i, α i) ≃ ι where
  toFun := Quotient.lift Sigma.fst fun _ _ ↦ addOrbitRel_iff.1
  invFun i := Quotient.mk (AddAction.orbitRel G (Σ i, α i)) ⟨i, Classical.arbitrary (α i)⟩
  left_inv := Quotient.ind fun _ ↦ Quotient.sound (addOrbitRel_iff.2 rfl)
  right_inv _ := rfl

/-- The equivalence sends the orbit of a point to its index. -/
@[simp]
theorem addOrbitRelQuotientEquiv_mk (p : Σ i, α i) :
    addOrbitRelQuotientEquiv (Quotient.mk (AddAction.orbitRel G (Σ i, α i)) p) = p.1 :=
  (rfl)

/-- The inverse of the equivalence sends `i` to the orbit of any point of `α i`. -/
theorem addOrbitRelQuotientEquiv_symm_apply (i : ι) (a : α i) :
    (addOrbitRelQuotientEquiv (G := G)).symm i =
      Quotient.mk (AddAction.orbitRel G (Σ i, α i)) ⟨i, a⟩ :=
  addOrbitRelQuotientEquiv.symm_apply_eq.2 (addOrbitRelQuotientEquiv_mk ⟨i, a⟩).symm

/-- A sigma type of torsors over a finite index type has finitely many orbits. -/
instance instFiniteAddOrbitRelQuotient [Finite ι] :
    Finite (AddAction.orbitRel.Quotient G (Σ i, α i)) :=
  .of_equiv ι addOrbitRelQuotientEquiv.symm

end Sigma
