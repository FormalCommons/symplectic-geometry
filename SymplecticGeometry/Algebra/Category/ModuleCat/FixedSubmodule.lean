/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import SymplecticGeometry.Algebra.Category.ModuleCat.Subfunctor
public import TauCeti.Algebra.Category.ModuleCat.Invariants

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
* `CategoryTheory.Functor.fixedSubfunctorIso`: a natural isomorphism `G ≅ G'` that intertwines
  two families of endomorphisms restricts to their subfunctors of fixed elements, and
  `CategoryTheory.Functor.fixedSubfunctorIsoConj`: so does any natural isomorphism
  `α : G ≅ G'` for a family `φ` and its conjugate family `α.inv ≫ φ i ≫ α.hom`.
* `CategoryTheory.Functor.limIsoFixedSubfunctor N`: for a family of actions
  `N : C ⥤ (SingleObj Γ ⥤ ModuleCat k)` of a monoid `Γ`, the limits of the actions `N.obj c` are,
  naturally in `c`, the subfunctor of the elements of `(N.obj c).obj *` fixed by every
  `(N.obj c).map g`. It reads Tau Ceti's limit cone `ModuleCat.isLimitInvariantsCone` of the
  invariants `ModuleCat.invariants` in this form.
-/

public section

open CategoryTheory Limits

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
  submoduleSubfunctorLift _ f fun _ _ ↦
    mem_fixedSubmodule_iff.mpr fun i ↦ by rw [← NatTrans.comp_app_apply, hf i]

/-- A natural isomorphism `α : G ≅ G'` that intertwines each `φ i` with `φ' i` restricts to a
natural isomorphism from `G.fixedSubfunctor φ` to `G'.fixedSubfunctor φ'`. -/
def fixedSubfunctorIso {G' : C ⥤ ModuleCat.{v} k} {φ' : ι → (G' ⟶ G')} (α : G ≅ G')
    (hα : ∀ i, φ i ≫ α.hom = α.hom ≫ φ' i) : G.fixedSubfunctor φ ≅ G'.fixedSubfunctor φ' where
  hom := fixedSubfunctorLift (G.fixedSubfunctorι φ ≫ α.hom) fun i ↦ by
    rw [Category.assoc, ← hα, fixedSubfunctorι_comp_assoc]
  inv := fixedSubfunctorLift (G'.fixedSubfunctorι φ' ≫ α.inv) fun i ↦ by
    rw [Category.assoc, ← (CommSq.vert_inv ⟨hα i⟩).w, fixedSubfunctorι_comp_assoc]
  hom_inv_id := by
    ext c x
    exact Subtype.ext (by simp)
  inv_hom_id := by
    ext c x
    exact Subtype.ext (by simp)

@[simp]
theorem coe_fixedSubfunctorIso_hom_app_apply {G' : C ⥤ ModuleCat.{v} k} {φ' : ι → (G' ⟶ G')}
    (α : G ≅ G') (hα : ∀ i, φ i ≫ α.hom = α.hom ≫ φ' i) {c : C} (x : (G.fixedSubfunctor φ).obj c) :
    (((fixedSubfunctorIso α hα).hom.app c).hom x).val = α.hom.app c x.val := by
  simp [fixedSubfunctorIso]

@[simp]
theorem coe_fixedSubfunctorIso_inv_app_apply {G' : C ⥤ ModuleCat.{v} k} {φ' : ι → (G' ⟶ G')}
    (α : G ≅ G') (hα : ∀ i, φ i ≫ α.hom = α.hom ≫ φ' i) {c : C}
    (x : (G'.fixedSubfunctor φ').obj c) :
    (((fixedSubfunctorIso α hα).inv.app c).hom x).val = α.inv.app c x.val := by
  simp [fixedSubfunctorIso]

/-- The isomorphism `fixedSubfunctorIso α hα` commutes with the inclusions into `G` and `G'`. -/
@[reassoc (attr := simp)]
theorem fixedSubfunctorIso_hom_comp_fixedSubfunctorι {G' : C ⥤ ModuleCat.{v} k}
    {φ' : ι → (G' ⟶ G')} (α : G ≅ G') (hα : ∀ i, φ i ≫ α.hom = α.hom ≫ φ' i) :
    (fixedSubfunctorIso α hα).hom ≫ G'.fixedSubfunctorι φ' = G.fixedSubfunctorι φ ≫ α.hom := by
  ext c x
  simp

/-- The inverse of `fixedSubfunctorIso α hα` commutes with the inclusions into `G'` and `G`. -/
@[reassoc (attr := simp)]
theorem fixedSubfunctorIso_inv_comp_fixedSubfunctorι {G' : C ⥤ ModuleCat.{v} k}
    {φ' : ι → (G' ⟶ G')} (α : G ≅ G') (hα : ∀ i, φ i ≫ α.hom = α.hom ≫ φ' i) :
    (fixedSubfunctorIso α hα).inv ≫ G.fixedSubfunctorι φ = G'.fixedSubfunctorι φ' ≫ α.inv := by
  ext c x
  simp

/-- A natural isomorphism `α : G ≅ G'` restricts to a natural isomorphism from the elements of
`G` fixed by every `φ i` to the elements of `G'` fixed by every `φ' i`, when each `φ' i` is the
conjugate `α.inv ≫ φ i ≫ α.hom`. -/
def fixedSubfunctorIsoConj {G' : C ⥤ ModuleCat.{v} k} {φ' : ι → (G' ⟶ G')} (α : G ≅ G')
    (hφ' : ∀ i, φ' i = α.inv ≫ φ i ≫ α.hom) : G.fixedSubfunctor φ ≅ G'.fixedSubfunctor φ' :=
  fixedSubfunctorIso α fun i ↦ by simp [hφ']

theorem fixedSubfunctorIsoConj_def {G' : C ⥤ ModuleCat.{v} k} {φ' : ι → (G' ⟶ G')} (α : G ≅ G')
    (hφ' : ∀ i, φ' i = α.inv ≫ φ i ≫ α.hom) :
    fixedSubfunctorIsoConj α hφ' = fixedSubfunctorIso α fun i ↦ by simp [hφ'] :=
  (rfl)

@[simp]
theorem coe_fixedSubfunctorIsoConj_hom_app_apply {G' : C ⥤ ModuleCat.{v} k} {φ' : ι → (G' ⟶ G')}
    (α : G ≅ G') (hφ' : ∀ i, φ' i = α.inv ≫ φ i ≫ α.hom) {c : C} (x : (G.fixedSubfunctor φ).obj c) :
    (((fixedSubfunctorIsoConj α hφ').hom.app c).hom x).val = α.hom.app c x.val := by
  rw [fixedSubfunctorIsoConj_def, coe_fixedSubfunctorIso_hom_app_apply]

@[simp]
theorem coe_fixedSubfunctorIsoConj_inv_app_apply {G' : C ⥤ ModuleCat.{v} k} {φ' : ι → (G' ⟶ G')}
    (α : G ≅ G') (hφ' : ∀ i, φ' i = α.inv ≫ φ i ≫ α.hom) {c : C}
    (x : (G'.fixedSubfunctor φ').obj c) :
    (((fixedSubfunctorIsoConj α hφ').inv.app c).hom x).val = α.inv.app c x.val := by
  rw [fixedSubfunctorIsoConj_def, coe_fixedSubfunctorIso_inv_app_apply]

/-! ### Limits of actions as fixed elements -/

section SingleObj

variable {Γ : Type*} [Monoid Γ] (N : C ⥤ (SingleObj Γ ⥤ ModuleCat.{v} k))

/-- At each `c`, the elements of `(N.obj c).obj *` that every `g ∈ Γ` fixes, as elements of the
functor `c ↦ (N.obj c).obj *` fixed by the natural endomorphisms `g ↦ (N.obj c).map g`, are Tau
Ceti's invariants `ModuleCat.invariants (N.obj c)`. -/
theorem fixedSubmodule_evaluation_eq_invariants (c : C) :
    (N ⋙ (evaluation _ _).obj (SingleObj.star Γ)).fixedSubmodule
        (fun g ↦ whiskerLeft N ((evaluation _ _).map (X := SingleObj.star Γ)
          (Y := SingleObj.star Γ) g)) c =
      ModuleCat.invariants (N.obj c) := by
  ext x
  rw [mem_fixedSubmodule_iff, ModuleCat.mem_invariants_iff]
  -- the morphisms `* ⟶ *` of `SingleObj Γ` are the elements of `Γ`
  exact Iff.rfl

/-- The limit of the action `N.obj c` of `Γ` is the submodule of the elements of `(N.obj c).obj *`
that every `g ∈ Γ` fixes: the component at `c` of `limIsoFixedSubfunctor N`. -/
noncomputable def limIsoFixedSubmodule (c : C) :
    limit (N.obj c) ≅ ((N ⋙ (evaluation _ _).obj (SingleObj.star Γ)).fixedSubfunctor
      (fun g ↦ whiskerLeft N ((evaluation _ _).map (X := SingleObj.star Γ)
        (Y := SingleObj.star Γ) g))).obj c :=
  limit.isoLimitCone ⟨_, ModuleCat.isLimitInvariantsCone (N.obj c)⟩ ≪≫
    (LinearEquiv.ofEq _ _ (fixedSubmodule_evaluation_eq_invariants N c).symm).toModuleIso

/-- The isomorphism `limIsoFixedSubmodule N c` sends an element of the limit to its projection
to `(N.obj c).obj *`. -/
@[simp]
theorem coe_limIsoFixedSubmodule_hom_apply (c : C) (x : ↑(limit (N.obj c))) :
    ((limIsoFixedSubmodule N c).hom x).val = limit.π (N.obj c) (SingleObj.star Γ) x := by
  rw [← limit.isoLimitCone_hom_π ⟨_, ModuleCat.isLimitInvariantsCone (N.obj c)⟩]
  rfl

/-- The projection to `(N.obj c).obj *` of the inverse of `limIsoFixedSubmodule N c` is the
inclusion of the fixed elements. -/
@[simp]
theorem limit_π_limIsoFixedSubmodule_inv_apply (c : C)
    (x : ((N ⋙ (evaluation _ _).obj (SingleObj.star Γ)).fixedSubfunctor
      (fun g ↦ whiskerLeft N ((evaluation _ _).map (X := SingleObj.star Γ)
        (Y := SingleObj.star Γ) g))).obj c) :
    limit.π (N.obj c) (SingleObj.star Γ) ((limIsoFixedSubmodule N c).inv x) = x.val := by
  rw [← coe_limIsoFixedSubmodule_hom_apply, Iso.inv_hom_id_apply]

/-- **The limit of a family of actions is its subfunctor of fixed elements.** For a functor
`N : C ⥤ (SingleObj Γ ⥤ ModuleCat k)`, the limits of the actions `N.obj c` of `Γ` are, naturally
in `c`, the elements of `(N.obj c).obj *` that every `(N.obj c).map g` fixes. -/
noncomputable def limIsoFixedSubfunctor :
    N ⋙ lim ≅ (N ⋙ (evaluation _ _).obj (SingleObj.star Γ)).fixedSubfunctor
      (fun g ↦ whiskerLeft N ((evaluation _ _).map (X := SingleObj.star Γ)
        (Y := SingleObj.star Γ) g)) :=
  NatIso.ofComponents (limIsoFixedSubmodule N) fun {c d} f ↦ by
    ext x
    exact Subtype.ext (by simp)

@[simp]
theorem limIsoFixedSubfunctor_hom_app (c : C) :
    (limIsoFixedSubfunctor N).hom.app c = (limIsoFixedSubmodule N c).hom :=
  (rfl)

@[simp]
theorem limIsoFixedSubfunctor_inv_app (c : C) :
    (limIsoFixedSubfunctor N).inv.app c = (limIsoFixedSubmodule N c).inv :=
  (rfl)

end SingleObj

end CategoryTheory.Functor

end
