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
* `CategoryTheory.Functor.fixedSubfunctor G φ`: the subfunctor of `G` that they form, with its
  inclusion `CategoryTheory.Functor.fixedSubfunctorι G φ` into `G`, which every `φ i` fixes, and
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
at `c` is `G.fixedSubmodule φ c`, and its maps are the restrictions of those of `G`. -/
@[expose, simps obj]
def fixedSubfunctor : C ⥤ ModuleCat.{v} k where
  obj c := ModuleCat.of k (G.fixedSubmodule φ c)
  map f := ModuleCat.ofHom ((G.map f).hom.restrict fun _ hx ↦ map_mem_fixedSubmodule f hx)
  map_id c := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

variable {G φ}

@[simp]
theorem coe_fixedSubfunctor_map_apply {c d : C} (f : c ⟶ d) (x : (G.fixedSubfunctor φ).obj c) :
    (((G.fixedSubfunctor φ).map f).hom x).val = G.map f x.val :=
  (rfl)

variable (G φ)

/-- The inclusion of the subfunctor `G.fixedSubfunctor φ` into `G`. -/
def fixedSubfunctorι : G.fixedSubfunctor φ ⟶ G where
  app c := ModuleCat.ofHom (G.fixedSubmodule φ c).subtype

@[simp]
theorem fixedSubfunctorι_app_apply {c : C} (x : (G.fixedSubfunctor φ).obj c) :
    (G.fixedSubfunctorι φ).app c x = x.val :=
  (rfl)

/-- Each `φ i` fixes the inclusion of `G.fixedSubfunctor φ` into `G`. -/
@[reassoc (attr := simp)]
theorem fixedSubfunctorι_comp (i : ι) : G.fixedSubfunctorι φ ≫ φ i = G.fixedSubfunctorι φ := by
  ext c x
  exact mem_fixedSubmodule_iff.mp x.property i

variable {G φ}

/-- A natural transformation `f : H ⟶ G` that every `φ i` fixes takes its values in
`G.fixedSubfunctor φ`: this is `f` with its codomain restricted. -/
def fixedSubfunctorLift {H : C ⥤ ModuleCat.{v} k} (f : H ⟶ G) (hf : ∀ i, f ≫ φ i = f) :
    H ⟶ G.fixedSubfunctor φ where
  app c := ModuleCat.ofHom <| (f.app c).hom.codRestrict _ fun x ↦
    mem_fixedSubmodule_iff.mpr fun i ↦ by rw [← NatTrans.comp_app_apply, hf i]
  naturality c d g := by
    ext x
    -- The values of the lift are those of `f` by definition: no lemma states it yet here.
    exact Subtype.ext (NatTrans.naturality_apply f g x)

@[simp]
theorem coe_fixedSubfunctorLift_app_apply {H : C ⥤ ModuleCat.{v} k} (f : H ⟶ G)
    (hf : ∀ i, f ≫ φ i = f) {c : C} (x : H.obj c) :
    ((fixedSubfunctorLift f hf).app c x).val = f.app c x :=
  (rfl)

@[reassoc (attr := simp)]
theorem fixedSubfunctorLift_comp_fixedSubfunctorι {H : C ⥤ ModuleCat.{v} k} (f : H ⟶ G)
    (hf : ∀ i, f ≫ φ i = f) : fixedSubfunctorLift f hf ≫ G.fixedSubfunctorι φ = f := by
  ext c x
  simp

end CategoryTheory.Functor

end
