/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.CategoryTheory.SingleObj
public import SymplecticGeometry.Algebra.Category.ModuleCat.FixedSubmodule
public import SymplecticGeometry.Topology.Sheaves.Submodule
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The subsheaf of sections fixed by a family of endomorphisms

Let `F` be a sheaf of `k`-modules on a space `X` and `φ i` a family of endomorphisms of `F`. The
sections of `F` that every `φ i` fixes form a subsheaf of `F`, since being fixed is a condition
that can be checked near each point. For an action of a monoid `G` on a sheaf of modules, given as
a functor `SingleObj G ⥤ X.Sheaf (ModuleCat k)`, the subsheaf of the sections that every element of
`G` fixes is the limit of the action: the sheaf of invariants.

## Main declarations

* `TopCat.Sheaf.fixedPoints`: the subsheaf of the sections of a sheaf of modules that each of a
  family of endomorphisms fixes, cut out by the local family of submodules
  `TopCat.Sheaf.fixedPointsSubsheaf`, whose sections over `U` are identified by
  `TopCat.Sheaf.fixedPointsObjEquiv` with the submodule `F.obj.fixedSubmodule φ (op U)`
  (`CategoryTheory.Functor.fixedSubmodule`) of the sections of `F` that every `φ i` fixes,
  its inclusion `TopCat.Sheaf.fixedPointsι`, and the factorization `TopCat.Sheaf.fixedPointsLift`
  through it of a morphism into the sheaf that each endomorphism fixes; for a family of identities
  it is the whole sheaf (`TopCat.Sheaf.fixedPointsIsoSelf`).
* `TopCat.Sheaf.fixedPointsMap`: a morphism of sheaves that intertwines two families of
  endomorphisms maps fixed sections to fixed sections, functorially
  (`TopCat.Sheaf.fixedPointsMap_id`, `TopCat.Sheaf.fixedPointsMap_comp`). This is the sheaf
  version of Tau Ceti's `Representation.IntertwiningMap.invariantsMap`.
* `TopCat.Sheaf.isLimitFixedPointsCone`: for an action `J : SingleObj G ⥤ X.Sheaf (ModuleCat k)`
  of a monoid, the subsheaf of the sections that every `g` fixes, with its inclusion
  (`TopCat.Sheaf.fixedPointsCone`), is a limit of `J`: it is the sheaf of invariants of `J`.

## Implementation notes

The sheaf `TopCat.Sheaf.fixedPoints`, its inclusion `TopCat.Sheaf.fixedPointsι` and the lift
`TopCat.Sheaf.fixedPointsLift` are those of the general construction
`TopCat.Sheaf.Submodule.toSheaf`, `TopCat.Sheaf.Submodule.ι` and `TopCat.Sheaf.Submodule.lift`
of `SymplecticGeometry/Topology/Sheaves/Submodule.lean`, applied to the fixed sections.
The cone `TopCat.Sheaf.fixedPointsCone` and its limit property `TopCat.Sheaf.isLimitFixedPointsCone`
adapt `ModuleCat.invariantsCone` and `ModuleCat.isLimitInvariantsCone` of Tau Ceti's
`TauCeti/Algebra/Category/ModuleCat/Invariants.lean` from modules to sheaves of modules, with the
same steps.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace TopCat.Sheaf

variable {k : Type v} [Ring k] {X : TopCat.{u}}

section FixedPoints

variable (F : X.Sheaf (ModuleCat.{u} k)) {ι : Type*} (φ : ι → (F.obj ⟶ F.obj))

/-- The sections of `F` that every endomorphism `φ i` fixes, as a family of submodules that is
stable under restriction and local: a section is fixed if it is fixed near each point. -/
def fixedPointsSubsheaf : F.Submodule where
  obj U := F.obj.fixedSubmodule φ (op U)
  map_mem f _ hs := Functor.map_mem_fixedSubmodule f hs
  mem_of_locally_mem {U} s h := by
    choose V iV hxV hV using h
    rw [Functor.mem_fixedSubmodule_iff]
    intro i
    refine eq_of_locally_eq' F (fun x : U ↦ V x.val x.property) _ (fun x ↦ iV x.val x.property)
      (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV x hx⟩) _ _ fun x ↦ ?_
    rw [← NatTrans.naturality_apply]
    exact (Functor.mem_fixedSubmodule_iff.mp (hV x.val x.property)) i

@[simp]
theorem fixedPointsSubsheaf_obj (U : Opens X) :
    (fixedPointsSubsheaf F φ).obj U = F.obj.fixedSubmodule φ (op U) := (rfl)

/-- The subsheaf of the sections of a sheaf of modules `F` that every endomorphism `φ i` of `F`
fixes: its sections over `U` are the sections `s` of `F` over `U` with `φ i s = s` for all `i`
(`CategoryTheory.Functor.mem_fixedSubmodule_iff`), and its restriction maps are those of `F`. -/
@[expose] def fixedPoints : X.Sheaf (ModuleCat.{u} k) :=
  (fixedPointsSubsheaf F φ).toSheaf

/-- The sections of the subsheaf of fixed sections over `U` are the elements of
`F.obj.fixedSubmodule φ (op U)`: this is `TopCat.Sheaf.Submodule.objEquiv` for the local family of
fixed sections, so that statements about the elements of sections typecheck without unfolding
`TopCat.Sheaf.fixedPoints`. -/
def fixedPointsObjEquiv (U : Opens X) :
    (fixedPoints F φ).obj.obj (op U) ≃ₗ[k] F.obj.fixedSubmodule φ (op U) :=
  (fixedPointsSubsheaf F φ).objEquiv U

/-- The restriction maps of the subsheaf of fixed sections are those of `F`. -/
@[simp]
theorem fixedPoints_map_fixedPointsObjEquiv_symm_apply {U V : Opens X} (f : op U ⟶ op V)
    (s : F.obj.fixedSubmodule φ (op U)) :
    (fixedPoints F φ).obj.map f ((fixedPointsObjEquiv F φ U).symm s) =
      (fixedPointsObjEquiv F φ V).symm
        ⟨F.obj.map f s, Functor.map_mem_fixedSubmodule f s.property⟩ :=
  (fixedPointsSubsheaf F φ).toSheaf_map_objEquiv_symm_apply f s

/-- The inclusion of the subsheaf of fixed sections into `F`. -/
def fixedPointsι : fixedPoints F φ ⟶ F :=
  (fixedPointsSubsheaf F φ).ι

/-- Read in `F.obj.fixedSubmodule φ (op U)`, a section of the subsheaf of fixed sections is its
image under the inclusion into `F`. -/
@[simp]
theorem coe_fixedPointsObjEquiv_apply (U : Opens X) (s : (fixedPoints F φ).obj.obj (op U)) :
    ((fixedPointsObjEquiv F φ U) s : F.obj.obj (op U)) = (fixedPointsι F φ).hom.app (op U) s :=
  (fixedPointsSubsheaf F φ).coe_objEquiv_apply U s

/-- The inclusion into `F` maps the section of the subsheaf of fixed sections that an element of
`F.obj.fixedSubmodule φ (op U)` defines to that element. -/
@[simp]
theorem fixedPointsι_hom_app_fixedPointsObjEquiv_symm_apply (U : Opens X)
    (s : F.obj.fixedSubmodule φ (op U)) :
    (fixedPointsι F φ).hom.app (op U) ((fixedPointsObjEquiv F φ U).symm s) = s :=
  (fixedPointsSubsheaf F φ).ι_hom_app_objEquiv_symm_apply U s

/-- Read in `F.obj.fixedSubmodule φ`, the restriction maps of the subsheaf of fixed sections are
those of `F`. -/
theorem coe_fixedPointsObjEquiv_map_apply {U V : Opens X} (f : op U ⟶ op V)
    (s : (fixedPoints F φ).obj.obj (op U)) :
    ((fixedPointsObjEquiv F φ V) ((fixedPoints F φ).obj.map f s) : F.obj.obj (op V)) =
      F.obj.map f ((fixedPointsObjEquiv F φ U) s) :=
  (fixedPointsSubsheaf F φ).coe_objEquiv_map_apply f s

/-- A section of the subsheaf of fixed sections is determined by its image in `F`. -/
theorem fixedPointsι_hom_app_injective (U : Opens X) :
    Function.Injective ((fixedPointsι F φ).hom.app (op U)) :=
  (fixedPointsSubsheaf F φ).ι_hom_app_injective U

/-- The inclusion of the subsheaf of fixed sections takes its values in the fixed sections. -/
theorem fixedPointsι_hom_app_apply_mem (U : Opens X) (s : (fixedPoints F φ).obj.obj (op U)) :
    (fixedPointsι F φ).hom.app (op U) s ∈ F.obj.fixedSubmodule φ (op U) :=
  Submodule.ι_hom_app_apply_mem _ U s

theorem fixedPointsι_hom_comp (i : ι) : (fixedPointsι F φ).hom ≫ φ i = (fixedPointsι F φ).hom := by
  ext U s
  rw [NatTrans.comp_app_apply]
  exact Functor.mem_fixedSubmodule_iff.mp (fixedPointsι_hom_app_apply_mem F φ U.unop s) i

/-- The inclusion of the subsheaf of fixed sections is a monomorphism. -/
instance mono_fixedPointsι : Mono (fixedPointsι F φ) :=
  inferInstanceAs (Mono (fixedPointsSubsheaf F φ).ι)

variable {F φ} in
/-- A morphism `f : H ⟶ F` with `f ≫ φ i = f` for every `i` takes its values in the fixed
sections, so it factors through the subsheaf of fixed sections. -/
def fixedPointsLift {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F) (hf : ∀ i, f.hom ≫ φ i = f.hom) :
    H ⟶ fixedPoints F φ :=
  Submodule.lift (N := fixedPointsSubsheaf F φ) f fun U s ↦
    Functor.mem_fixedSubmodule_iff.mpr fun i ↦ by rw [← NatTrans.comp_app_apply, hf i]

variable {F φ} in
@[simp]
theorem fixedPointsι_hom_app_fixedPointsLift_hom_app {H : X.Sheaf (ModuleCat.{u} k)}
    (f : H ⟶ F) (hf : ∀ i, f.hom ≫ φ i = f.hom) (U : Opens X) (s : H.obj.obj (op U)) :
    (fixedPointsι F φ).hom.app (op U) ((fixedPointsLift f hf).hom.app (op U) s) =
      f.hom.app (op U) s :=
  Submodule.ι_hom_app_lift_hom_app _ _ U s

variable {F φ} in
@[reassoc (attr := simp)]
theorem fixedPointsLift_comp_fixedPointsι {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ i, f.hom ≫ φ i = f.hom) : fixedPointsLift f hf ≫ fixedPointsι F φ = f :=
  Submodule.lift_ι _ _

variable {F φ} in
/-- The factorization through the subsheaf of fixed sections is unique. -/
theorem fixedPointsLift_unique {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ i, f.hom ≫ φ i = f.hom) (g : H ⟶ fixedPoints F φ) (hg : g ≫ fixedPointsι F φ = f) :
    g = fixedPointsLift f hf :=
  Submodule.lift_unique _ _ g hg

/-- If every `φ i` is the identity, every section is fixed, and the subsheaf of fixed sections is
`F` itself, by its inclusion. -/
def fixedPointsIsoSelf (h : ∀ i, φ i = 𝟙 F.obj) : fixedPoints F φ ≅ F where
  hom := fixedPointsι F φ
  inv := fixedPointsLift (𝟙 F) fun i ↦ by rw [h i, Category.comp_id]
  hom_inv_id := by
    rw [← cancel_mono (fixedPointsι F φ), Category.assoc, fixedPointsLift_comp_fixedPointsι,
      Category.comp_id, Category.id_comp]

@[simp]
theorem fixedPointsIsoSelf_hom (h : ∀ i, φ i = 𝟙 F.obj) :
    (fixedPointsIsoSelf F φ h).hom = fixedPointsι F φ := (rfl)

section Map

variable {F φ} {F' F'' : X.Sheaf (ModuleCat.{u} k)} {φ' : ι → (F'.obj ⟶ F'.obj)}
  {φ'' : ι → (F''.obj ⟶ F''.obj)}

/-- If `f : F ⟶ F'` intertwines each endomorphism `φ i` of `F` with the endomorphism `φ' i` of
`F'`, then the inclusion of the sections of `F` that every `φ i` fixes, followed by `f`, is fixed
by each `φ' i`. -/
theorem fixedPointsι_comp_hom_comp (f : F ⟶ F') (hf : ∀ i, φ i ≫ f.hom = f.hom ≫ φ' i) (i : ι) :
    (fixedPointsι F φ ≫ f).hom ≫ φ' i = (fixedPointsι F φ ≫ f).hom := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, ← hf i, ← Category.assoc,
    fixedPointsι_hom_comp]

/-- A morphism `f : F ⟶ F'` that intertwines each endomorphism `φ i` of `F` with the endomorphism
`φ' i` of `F'` maps the sections that every `φ i` fixes to sections that every `φ' i` fixes: the
lift through the subsheaf of fixed sections of `F'` of the inclusion of that of `F` followed by
`f`. -/
def fixedPointsMap (f : F ⟶ F') (hf : ∀ i, φ i ≫ f.hom = f.hom ≫ φ' i) :
    fixedPoints F φ ⟶ fixedPoints F' φ' :=
  fixedPointsLift (fixedPointsι F φ ≫ f) (fixedPointsι_comp_hom_comp f hf)

theorem fixedPointsMap_def (f : F ⟶ F') (hf : ∀ i, φ i ≫ f.hom = f.hom ≫ φ' i) :
    fixedPointsMap f hf =
      fixedPointsLift (fixedPointsι F φ ≫ f) (fixedPointsι_comp_hom_comp f hf) :=
  (rfl)

@[reassoc (attr := simp)]
theorem fixedPointsMap_comp_fixedPointsι (f : F ⟶ F') (hf : ∀ i, φ i ≫ f.hom = f.hom ≫ φ' i) :
    fixedPointsMap f hf ≫ fixedPointsι F' φ' = fixedPointsι F φ ≫ f :=
  fixedPointsLift_comp_fixedPointsι _ _

/-- The map of fixed sections is the only morphism of the subsheaves of fixed sections that,
followed by the inclusion, is the inclusion followed by `f`. -/
theorem fixedPointsMap_unique (f : F ⟶ F') (hf : ∀ i, φ i ≫ f.hom = f.hom ≫ φ' i)
    (g : fixedPoints F φ ⟶ fixedPoints F' φ')
    (hg : g ≫ fixedPointsι F' φ' = fixedPointsι F φ ≫ f) :
    g = fixedPointsMap f hf := by
  rw [← cancel_mono (fixedPointsι F' φ'), hg, fixedPointsMap_comp_fixedPointsι]

@[simp]
theorem fixedPointsι_hom_app_fixedPointsMap_hom_app (f : F ⟶ F')
    (hf : ∀ i, φ i ≫ f.hom = f.hom ≫ φ' i) (U : Opens X) (s : (fixedPoints F φ).obj.obj (op U)) :
    (fixedPointsι F' φ').hom.app (op U) ((fixedPointsMap f hf).hom.app (op U) s) =
      f.hom.app (op U) ((fixedPointsι F φ).hom.app (op U) s) :=
  fixedPointsι_hom_app_fixedPointsLift_hom_app _ _ U s

/-- On sections, read in `F.obj.fixedSubmodule φ`, the map of fixed sections is `f`. -/
@[simp]
theorem fixedPointsMap_hom_app_fixedPointsObjEquiv_symm_apply (f : F ⟶ F')
    (hf : ∀ i, φ i ≫ f.hom = f.hom ≫ φ' i) (U : Opens X) (s : F.obj.fixedSubmodule φ (op U)) :
    (fixedPointsMap f hf).hom.app (op U) ((fixedPointsObjEquiv F φ U).symm s) =
      (fixedPointsObjEquiv F' φ' U).symm
        ⟨f.hom.app (op U) s, Functor.apply_mem_fixedSubmodule f.hom hf s.property⟩ := by
  apply fixedPointsι_hom_app_injective
  simp

@[simp]
theorem fixedPointsMap_id (hf : ∀ i, φ i ≫ (𝟙 F : F ⟶ F).hom = (𝟙 F : F ⟶ F).hom ≫ φ i) :
    fixedPointsMap (𝟙 F) hf = 𝟙 (fixedPoints F φ) := by
  rw [← cancel_mono (fixedPointsι F φ), fixedPointsMap_comp_fixedPointsι, Category.comp_id,
    Category.id_comp]

/-- If `f : F ⟶ F'` intertwines each endomorphism `φ i` of `F` with the endomorphism `φ' i` of
`F'`, and `f' : F' ⟶ F''` intertwines each `φ' i` with the endomorphism `φ'' i` of `F''`, then
`f ≫ f'` intertwines each `φ i` with `φ'' i`. -/
theorem comp_comp_hom_eq_comp_hom_comp (f : F ⟶ F') (f' : F' ⟶ F'')
    (hf : ∀ i, φ i ≫ f.hom = f.hom ≫ φ' i) (hf' : ∀ i, φ' i ≫ f'.hom = f'.hom ≫ φ'' i) (i : ι) :
    φ i ≫ (f ≫ f').hom = (f ≫ f').hom ≫ φ'' i := by
  rw [ObjectProperty.FullSubcategory.comp_hom]
  exact ((CommSq.mk (hf i)).vert_comp (CommSq.mk (hf' i))).w

theorem fixedPointsMap_comp (f : F ⟶ F') (f' : F' ⟶ F'') (hf : ∀ i, φ i ≫ f.hom = f.hom ≫ φ' i)
    (hf' : ∀ i, φ' i ≫ f'.hom = f'.hom ≫ φ'' i) :
    fixedPointsMap (f ≫ f') (comp_comp_hom_eq_comp_hom_comp f f' hf hf') =
      fixedPointsMap f hf ≫ fixedPointsMap f' hf' := by
  rw [← cancel_mono (fixedPointsι F'' φ''), fixedPointsMap_comp_fixedPointsι, Category.assoc,
    fixedPointsMap_comp_fixedPointsι, fixedPointsMap_comp_fixedPointsι_assoc]

end Map

section SingleObj

variable {G : Type*} [Monoid G] (J : SingleObj G ⥤ X.Sheaf (ModuleCat.{u} k))

/-- For an action `J` of a monoid `G` on a sheaf of modules, the cone over `J` whose point is the
subsheaf of the sections that every element of `G` fixes, with its inclusion. It is
`implicit_reducible`, as `CategoryTheory.SingleObj.functor` is, so that its point unifies with
`fixedPoints` in the lemmas that `simps` and `reassoc` generate. -/
@[expose, simps, implicit_reducible]
def fixedPointsCone : Limits.Cone J where
  pt := fixedPoints (J.obj (SingleObj.star G)) fun g : G ↦ (J.map g).hom
  π := SingleObj.natTrans (fixedPointsι _ _) fun g ↦ by
    ext1
    simp [fixedPointsι_hom_comp]

variable {J} in
/-- The leg at the object of `SingleObj G` of a cone over an action `J` is fixed by every
`J.map g`, as a morphism of presheaves. -/
theorem cone_π_app_hom_comp_map_hom (s : Limits.Cone J) (g : G) :
    (s.π.app (SingleObj.star G)).hom ≫ (J.map g).hom = (s.π.app (SingleObj.star G)).hom := by
  rw [← ObjectProperty.FullSubcategory.comp_hom, s.w g]

/-- The subsheaf of the sections that every element of `G` fixes is the limit of the action
`J : SingleObj G ⥤ X.Sheaf (ModuleCat k)`: the invariants of the action. -/
def isLimitFixedPointsCone : Limits.IsLimit (fixedPointsCone J) where
  lift s := fixedPointsLift (s.π.app (SingleObj.star G)) (cone_π_app_hom_comp_map_hom s)
  fac _ _ := fixedPointsLift_comp_fixedPointsι _ _
  uniq _ m hm := fixedPointsLift_unique _ _ m (hm (SingleObj.star G))

theorem isLimitFixedPointsCone_lift (s : Limits.Cone J) :
    (isLimitFixedPointsCone J).lift s =
      fixedPointsLift (s.π.app (SingleObj.star G)) (cone_π_app_hom_comp_map_hom s) :=
  (rfl)

/-- The lift into the subsheaf of fixed sections, followed by its inclusion, is the leg of the
cone at the object of `SingleObj G`. -/
@[reassoc (attr := simp)]
theorem isLimitFixedPointsCone_lift_comp_fixedPointsι (s : Limits.Cone J) :
    (isLimitFixedPointsCone J).lift s ≫ fixedPointsι _ _ = s.π.app (SingleObj.star G) :=
  (isLimitFixedPointsCone J).fac s (SingleObj.star G)

end SingleObj

end FixedPoints

end TopCat.Sheaf

end
