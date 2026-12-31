/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule
public import SymplecticGeometry.Algebra.Category.ModuleCat.Subfunctor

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
* `CategoryTheory.Functor.fixedSubfunctor G φ`: the subfunctor of `G` that they form, the
  case of `CategoryTheory.Functor.submoduleSubfunctor` for these submodules, with its inclusion
  `CategoryTheory.Functor.fixedSubfunctorι G φ` into `G`, which every `φ i` fixes, and
  `CategoryTheory.Functor.fixedSubfunctorLift`: a natural transformation to `G` that every `φ i`
  fixes factors through it.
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
at `c` is `G.fixedSubmodule φ c`, and its maps are the restrictions of those of `G`. It is
`CategoryTheory.Functor.submoduleSubfunctor` for the fixed submodules. -/
abbrev fixedSubfunctor : C ⥤ ModuleCat.{v} k :=
  G.submoduleSubfunctor (G.fixedSubmodule φ) @fun _ _ f _ hx ↦ map_mem_fixedSubmodule f hx

/-- The inclusion of the subfunctor `G.fixedSubfunctor φ` into `G`. -/
abbrev fixedSubfunctorι : G.fixedSubfunctor φ ⟶ G :=
  G.submoduleSubfunctorι _ _

/-- Each `φ i` fixes the inclusion of `G.fixedSubfunctor φ` into `G`. -/
@[reassoc (attr := simp)]
theorem fixedSubfunctorι_comp (i : ι) : G.fixedSubfunctorι φ ≫ φ i = G.fixedSubfunctorι φ := by
  ext c x
  exact mem_fixedSubmodule_iff.mp (submoduleSubfunctorι_app_apply_mem _ _ _ x) i

variable {G φ}

/-- A natural transformation `f : H ⟶ G` that every `φ i` fixes takes its values in
`G.fixedSubfunctor φ`: this is `f` with its codomain restricted. -/
abbrev fixedSubfunctorLift {H : C ⥤ ModuleCat.{v} k} (f : H ⟶ G) (hf : ∀ i, f ≫ φ i = f) :
    H ⟶ G.fixedSubfunctor φ :=
  submoduleSubfunctorLift f fun _ _ ↦
    mem_fixedSubmodule_iff.mpr fun i ↦ by rw [← NatTrans.comp_app_apply, hf i]

end CategoryTheory.Functor

end
