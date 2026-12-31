/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# The subfunctor of a functor to modules cut out by a stable family of submodules

Let `G : C ⥤ ModuleCat k` be a functor and `N c` a submodule of `G.obj c` for each object `c`,
such that the maps `G.map f` send `N c` into `N d`. Restricting the maps of `G` gives a functor
`c ↦ N c`, a subfunctor of `G`. This file builds it, its inclusion into `G`, and the
factorization through it of a natural transformation into `G` whose values lie in the submodules.

## Main declarations

* `CategoryTheory.Functor.submoduleSubfunctor G N hN`: the subfunctor of `G` with values `N c`,
  whose maps are the restrictions of those of `G` (`coe_submoduleSubfunctor_map_apply`).
* `CategoryTheory.Functor.submoduleSubfunctorι`: its inclusion into `G`, a monomorphism.
* `CategoryTheory.Functor.submoduleSubfunctorLift`: a natural transformation `H ⟶ G` whose values
  lie in the submodules, with its codomain restricted, and
  `CategoryTheory.Functor.submoduleSubfunctorLift_comp_submoduleSubfunctorι`.

## Implementation notes

Mathlib's `PresheafOfModules.Submodule` is this construction for presheaves of modules over a
presheaf of rings; a functor to `ModuleCat k` on an arbitrary category is not one of those.

The inclusion `CategoryTheory.Functor.submoduleSubfunctorι`, its `Mono` instances and the lift
`CategoryTheory.Functor.submoduleSubfunctorLift` adapt `CategoryTheory.Sheaf.supportedSubmoduleι`,
`CategoryTheory.Sheaf.mono_supportedSubmoduleι` and `CategoryTheory.Sheaf.supportedSubmoduleLift`
of Tau Ceti's `TauCeti/Topology/Sheaves/SupportedCohomology/Sections.lean`, from the sheaf of
sections supported in a closed set to any stable family of submodules of a functor, with the same
steps.
-/

public section

open CategoryTheory

universe v

namespace CategoryTheory.Functor

variable {C : Type*} [Category C] {k : Type*} [Ring k] (G : C ⥤ ModuleCat.{v} k)
  (N : ∀ c, Submodule k (G.obj c))
  (hN : ∀ ⦃c d : C⦄ (f : c ⟶ d) ⦃x : G.obj c⦄, x ∈ N c → G.map f x ∈ N d)

/-- The subfunctor of `G` cut out by a family of submodules `N c` that the maps of `G` preserve:
its value at `c` is `N c`, and its maps are the restrictions of those of `G`. -/
@[expose, simps obj]
def submoduleSubfunctor : C ⥤ ModuleCat.{v} k where
  obj c := ModuleCat.of k (N c)
  map f := ModuleCat.ofHom ((G.map f).hom.restrict fun _ hx ↦ hN f hx)
  map_id c := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

variable {G N hN}

@[simp]
theorem coe_submoduleSubfunctor_map_apply {c d : C} (f : c ⟶ d)
    (x : (G.submoduleSubfunctor N hN).obj c) :
    (((G.submoduleSubfunctor N hN).map f).hom x).val = G.map f x.val :=
  (rfl)

variable (G N hN)

/-- The inclusion of the subfunctor `G.submoduleSubfunctor N hN` into `G`. -/
@[expose] def submoduleSubfunctorι : G.submoduleSubfunctor N hN ⟶ G where
  app c := ModuleCat.ofHom (N c).subtype

@[simp]
theorem submoduleSubfunctorι_app_apply {c : C} (x : (G.submoduleSubfunctor N hN).obj c) :
    (G.submoduleSubfunctorι N hN).app c x = x.val :=
  (rfl)

/-- The image of the inclusion at `c` is the submodule `N c`. -/
@[simp]
theorem range_submoduleSubfunctorι_app (c : C) :
    LinearMap.range ((G.submoduleSubfunctorι N hN).app c).hom = N c :=
  (N c).range_subtype

/-- The inclusion takes its values in the submodules `N c`. -/
theorem submoduleSubfunctorι_app_apply_mem {c : C} (x : (G.submoduleSubfunctor N hN).obj c) :
    (G.submoduleSubfunctorι N hN).app c x ∈ N c := by
  rw [submoduleSubfunctorι_app_apply]
  exact x.property

instance mono_submoduleSubfunctorι_app (c : C) : Mono ((G.submoduleSubfunctorι N hN).app c) :=
  (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

instance mono_submoduleSubfunctorι : Mono (G.submoduleSubfunctorι N hN) :=
  NatTrans.mono_of_mono_app _

variable {G N hN}

/-- A natural transformation `f : H ⟶ G` whose values lie in the submodules `N c` factors through
`G.submoduleSubfunctor N hN`: this is `f` with its codomain restricted. -/
@[expose] def submoduleSubfunctorLift {H : C ⥤ ModuleCat.{v} k} (f : H ⟶ G)
    (hf : ∀ (c : C) (x : H.obj c), f.app c x ∈ N c) : H ⟶ G.submoduleSubfunctor N hN where
  app c := ModuleCat.ofHom <| (f.app c).hom.codRestrict _ (hf c)
  naturality c d g := by
    ext x
    -- The values of the lift are those of `f` by definition: no lemma states it yet here.
    exact Subtype.ext (NatTrans.naturality_apply f g x)

@[simp]
theorem coe_submoduleSubfunctorLift_app_apply {H : C ⥤ ModuleCat.{v} k} (f : H ⟶ G)
    (hf : ∀ (c : C) (x : H.obj c), f.app c x ∈ N c) {c : C} (x : H.obj c) :
    ((submoduleSubfunctorLift (hN := hN) f hf).app c x).val = f.app c x :=
  (rfl)

@[reassoc (attr := simp)]
theorem submoduleSubfunctorLift_comp_submoduleSubfunctorι {H : C ⥤ ModuleCat.{v} k}
    (f : H ⟶ G) (hf : ∀ (c : C) (x : H.obj c), f.app c x ∈ N c) :
    submoduleSubfunctorLift (hN := hN) f hf ≫ G.submoduleSubfunctorι N hN = f := by
  ext c x
  simp

/-- The factorization through `G.submoduleSubfunctor N hN` is unique. -/
theorem submoduleSubfunctorLift_unique {H : C ⥤ ModuleCat.{v} k} (f : H ⟶ G)
    (hf : ∀ (c : C) (x : H.obj c), f.app c x ∈ N c) (g : H ⟶ G.submoduleSubfunctor N hN)
    (hg : g ≫ G.submoduleSubfunctorι N hN = f) : g = submoduleSubfunctorLift f hf := by
  rw [← cancel_mono (G.submoduleSubfunctorι N hN), hg,
    submoduleSubfunctorLift_comp_submoduleSubfunctorι]

end CategoryTheory.Functor

end
