/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Separation.Basic

/-!
# The empty open set and complements of finite sets

The bottom element `⊥ : Opens X` of the open sets of a topological space has no points
(`TopologicalSpace.Opens.isEmpty_bot`), and neither has a supremum of open sets over an empty
finset (`TopologicalSpace.Opens.isEmpty_biSup_of_not_nonempty`). As an instance, the first lets
the empty open set serve as an empty space, for instance as an empty open submanifold, without
an inline proof each time.

In a T1 space a finite set is closed, so the complement of a finite set `B` is an open set,
`B.complOpens` (`Finset.complOpens`), with `Finset.coe_complOpens`, `Finset.mem_complOpens` and
`Finset.complOpens_empty`;
an equivalence `e` maps the complement of the image of `B` under `e⁻¹` onto that of `B`
(`Finset.mem_complOpens_map_equiv_symm_iff`), and a map that sends exactly the points off `B'`
to points off `B` sends exactly the points of `B'` into `B`
(`Finset.mem_iff_apply_mem_of_mem_complOpens_iff`).
It carries the manifold structure of an open subset, for instance as the domain of a map defined
away from finitely many points.
-/

public section

namespace TopologicalSpace.Opens

/-- The empty open set of a topological space has no points. -/
instance isEmpty_bot {X : Type*} [TopologicalSpace X] : IsEmpty (⊥ : Opens X) :=
  ⟨fun x ↦ x.property⟩

/-- A supremum of open sets over an empty finset has no points. -/
theorem isEmpty_biSup_of_not_nonempty {X α : Type*} [TopologicalSpace X] {s : Finset α}
    (h : ¬s.Nonempty) (f : α → Opens X) : IsEmpty (⨆ a ∈ s, f a : Opens X) := by
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  simpa using isEmpty_bot

end TopologicalSpace.Opens

namespace Finset

variable {X : Type*} [TopologicalSpace X] [T1Space X]

/-- The complement of a finite subset `B` of a T1 space, as an open set. -/
def complOpens (B : Finset X) : TopologicalSpace.Opens X :=
  ⟨(B : Set X)ᶜ, B.finite_toSet.isClosed.isOpen_compl⟩

@[simp]
theorem coe_complOpens (B : Finset X) : (B.complOpens : Set X) = (B : Set X)ᶜ :=
  (rfl)

@[simp]
theorem mem_complOpens {B : Finset X} {x : X} : x ∈ B.complOpens ↔ x ∉ B :=
  Iff.rfl

/-- The complement of the empty set is the whole space. -/
@[simp]
theorem complOpens_empty : (∅ : Finset X).complOpens = ⊤ := by
  ext
  simp

/-- A point lies off the image of `B` under the inverse of an equivalence `e` exactly when its
image under `e` lies off `B`. -/
theorem mem_complOpens_map_equiv_symm_iff {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (e : X ≃ Y) (B : Finset Y) (x : X) :
    x ∈ (B.map e.symm.toEmbedding).complOpens ↔ e x ∈ B.complOpens := by
  simp [Finset.mem_map_equiv]

/-- If a map `f` sends exactly the points off `B'` to points off `B`, then it sends exactly the
points of `B'` into `B`. -/
theorem mem_iff_apply_mem_of_mem_complOpens_iff {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {B' : Finset X} {B : Finset Y} {f : X → Y}
    (hB : ∀ x, x ∈ B'.complOpens ↔ f x ∈ B.complOpens) (x : X) : x ∈ B' ↔ f x ∈ B := by
  simpa using (hB x).not

end Finset

end
