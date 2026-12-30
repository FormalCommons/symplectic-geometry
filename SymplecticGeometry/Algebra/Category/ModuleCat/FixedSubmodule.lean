/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule

/-!
# The elements of a functor to modules fixed by a family of endomorphisms

Let `G : C ⥤ ModuleCat k` be a functor and `φ i` a family of natural endomorphisms of `G`. At each
object `c`, the elements of `G.obj c` that every `φ i` fixes form a submodule, the intersection of
the fixed submodules `LinearMap.fixedSubmodule` of the maps `(φ i).app c`. By naturality, the maps
`G.map f` send fixed elements to fixed elements, so these submodules form a subfunctor of `G`.

## Main declarations

* `CategoryTheory.Functor.fixedSubmodule G φ c`: the elements of `G.obj c` that every `φ i` fixes,
  characterized by `CategoryTheory.Functor.mem_fixedSubmodule_iff`.
* `CategoryTheory.Functor.map_mem_fixedSubmodule`: the maps `G.map f` preserve them, and
  `CategoryTheory.Functor.apply_mem_fixedSubmodule`: so does a natural transformation that
  intertwines two families of endomorphisms.
* `CategoryTheory.Functor.fixedSubfunctor G φ`: the subfunctor of `G` that they form.
-/

public section

open CategoryTheory

universe v

namespace CategoryTheory.Functor

variable {C : Type*} [Category C] {k : Type*} [Ring k] (G : C ⥤ ModuleCat.{v} k) {ι : Type*}
  (φ : ι → (G ⟶ G))

/-- The elements of `G.obj c` that every natural endomorphism `φ i` of `G` fixes, as a
submodule. -/
def fixedSubmodule (c : C) : Submodule k (G.obj c) :=
  ⨅ i, ((φ i).app c).hom.fixedSubmodule

theorem fixedSubmodule_def (c : C) :
    G.fixedSubmodule φ c = ⨅ i, ((φ i).app c).hom.fixedSubmodule :=
  (rfl)

variable {G φ}

@[simp]
theorem mem_fixedSubmodule_iff {c : C} {x : G.obj c} :
    x ∈ G.fixedSubmodule φ c ↔ ∀ i, (φ i).app c x = x := by
  simp [fixedSubmodule_def]

/-- The maps `G.map f` send elements that every `φ i` fixes to elements that every `φ i` fixes. -/
theorem map_mem_fixedSubmodule {c d : C} (f : c ⟶ d) {x : G.obj c}
    (hx : x ∈ G.fixedSubmodule φ c) : G.map f x ∈ G.fixedSubmodule φ d := by
  rw [mem_fixedSubmodule_iff] at hx ⊢
  intro i
  rw [NatTrans.naturality_apply, hx i]

/-- A natural transformation `f : G ⟶ G'` that intertwines each `φ i` with `φ' i` sends elements
that every `φ i` fixes to elements that every `φ' i` fixes. -/
theorem apply_mem_fixedSubmodule {G' : C ⥤ ModuleCat.{v} k} {φ' : ι → (G' ⟶ G')} (f : G ⟶ G')
    (hf : ∀ i, φ i ≫ f = f ≫ φ' i) {c : C} {x : G.obj c} (hx : x ∈ G.fixedSubmodule φ c) :
    f.app c x ∈ G'.fixedSubmodule φ' c := by
  rw [mem_fixedSubmodule_iff] at hx ⊢
  intro i
  rw [← NatTrans.comp_app_apply, ← hf i, NatTrans.comp_app_apply, hx i]

variable (G φ)

/-- The subfunctor of `G` of the elements that every natural endomorphism `φ i` fixes: its value
at `c` is `G.fixedSubmodule φ c`, and its maps are the restrictions of those of `G`. -/
@[expose, simps obj]
def fixedSubfunctor : C ⥤ ModuleCat.{v} k where
  obj c := ModuleCat.of k (G.fixedSubmodule φ c)
  map f := ModuleCat.ofHom ((G.map f).hom.restrict fun _ hx ↦ map_mem_fixedSubmodule f hx)
  map_id c := by
    ext x
    exact congrArg (fun g ↦ g.hom x.val) (G.map_id c)
  map_comp f g := by
    ext x
    exact congrArg (fun h ↦ h.hom x.val) (G.map_comp f g)

variable {G φ}

@[simp]
theorem coe_fixedSubfunctor_map_apply {c d : C} (f : c ⟶ d) (x : (G.fixedSubfunctor φ).obj c) :
    (((G.fixedSubfunctor φ).map f).hom x).val = G.map f x.val :=
  (rfl)

end CategoryTheory.Functor

end
