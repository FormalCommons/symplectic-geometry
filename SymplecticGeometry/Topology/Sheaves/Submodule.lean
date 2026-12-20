/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Subsheaves of a sheaf of modules cut out by submodules

Let `F` be a sheaf of `k`-modules on a space `X`. A family of submodules `N U` of the sections
`F(U)`, one for each open set `U`, that is stable under restriction and local (a section lies in
`N U` as soon as it lies in `N V` near each point of `U`) is again a sheaf of `k`-modules, with the
restriction maps of `F`. This file builds that sheaf, its inclusion into `F`, and the factorization
through it of a morphism into `F` that takes its values in the submodules.

## Main declarations

* `TopCat.Sheaf.Submodule F`: a family of submodules of the sections of `F` that is stable under
  restriction and local.
* `TopCat.Sheaf.Submodule.toSheaf`: the sheaf of modules that it defines, with its sections
  `TopCat.Sheaf.Submodule.toSheaf_obj_obj` and its restriction maps
  `TopCat.Sheaf.Submodule.toSheaf_map_apply_coe`.
* `TopCat.Sheaf.Submodule.ι`: its inclusion into `F`, a monomorphism, whose image on the
  sections over `U` is `N U` (`TopCat.Sheaf.Submodule.range_ι_hom_app`).
* `TopCat.Sheaf.Submodule.lift`: the factorization through it of a morphism into `F` whose
  values lie in the submodules, with `TopCat.Sheaf.Submodule.lift_ι` and
  `TopCat.Sheaf.Submodule.lift_unique`.

## Implementation notes

Mathlib's `SheafOfModules.Submodule` (`Mathlib/Algebra/Category/ModuleCat/Sheaf/Submodule.lean`),
with Tau Ceti's `SheafOfModules.Submodule.lift` and `SheafOfModules.Submodule.lift_ι`, is the
same construction for sheaves of modules over a sheaf of rings. A sheaf `X.Sheaf (ModuleCat k)`
is not one of those: neither library identifies it with a sheaf of modules over the constant
sheaf of rings `k`, and building that identification, and moving the subsheaf along it, would take
more than the direct construction here.

The inclusion `TopCat.Sheaf.Submodule.ι`, its `Mono` instance, the lift
`TopCat.Sheaf.Submodule.lift` and `TopCat.Sheaf.Submodule.lift_ι` adapt
`CategoryTheory.Sheaf.supportedSubmoduleι`, `CategoryTheory.Sheaf.mono_supportedSubmoduleι`,
`CategoryTheory.Sheaf.supportedSubmoduleLift` and `CategoryTheory.Sheaf.supportedSubmoduleLift_ι`
of Tau Ceti's `TauCeti/Topology/Sheaves/SupportedCohomology/Sections.lean`, from the subsheaf of
sections with support in a closed set to any local family of submodules, with the same steps.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace TopCat.Sheaf

variable {k : Type v} [Ring k] {X : TopCat.{u}}

/-- A family of submodules `obj U` of the sections of a sheaf of modules `F` over the open sets
`U`, stable under the restriction maps of `F` and local: a section of `F` over `U` lies in
`obj U` if each point of `U` has an open neighbourhood `V ⊆ U` such that its restriction to `V`
lies in `obj V`. Such a family is a sheaf of modules, `TopCat.Sheaf.Submodule.toSheaf`. -/
structure Submodule (F : X.Sheaf (ModuleCat.{u} k)) where
  /-- The submodule of the sections of `F` over `U`. -/
  obj (U : Opens X) : _root_.Submodule k (F.obj.obj (op U))
  /-- The submodules are stable under the restriction maps of `F`. -/
  map_mem {U V : Opens X} (f : op U ⟶ op V) {s : F.obj.obj (op U)} (hs : s ∈ obj U) :
    F.obj.map f s ∈ obj V
  /-- Lying in the submodules is a local condition. -/
  mem_of_locally_mem {U : Opens X} (s : F.obj.obj (op U))
    (h : ∀ x ∈ U, ∃ (V : Opens X) (i : V ⟶ U), x ∈ V ∧ F.obj.map i.op s ∈ obj V) : s ∈ obj U

namespace Submodule

variable {F : X.Sheaf (ModuleCat.{u} k)} (N : F.Submodule)

@[ext]
theorem ext {N₁ N₂ : F.Submodule} (h : ∀ U, N₁.obj U = N₂.obj U) : N₁ = N₂ := by
  cases N₁
  cases N₂
  congr
  exact funext h

/-- The presheaf of the sections of `F` that lie in the submodules of `N`. -/
@[expose] def toPresheaf : X.Presheaf (ModuleCat.{u} k) where
  obj U := ModuleCat.of k (N.obj U.unop)
  map f := ModuleCat.ofHom <| (F.obj.map f).hom.restrict fun _ hs ↦ N.map_mem f hs
  map_id U := by ext; simp
  map_comp f g := by ext; simp

theorem isSheaf_toPresheaf : N.toPresheaf.IsSheaf := by
  rw [Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hcomp : Presheaf.IsCompatible F.obj U fun i ↦ (sf i).val := fun i j ↦
    congr_arg Subtype.val (hsf i j)
  obtain ⟨s, hs, hsu⟩ := existsUnique_gluing F U _ hcomp
  have hmem : s ∈ N.obj (iSup U) := N.mem_of_locally_mem s fun x hx ↦ by
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    exact ⟨U j, Opens.leISup U j, hj, (hs j).symm ▸ (sf j).property⟩
  refine ⟨⟨s, hmem⟩, fun j ↦ Subtype.ext (hs j), fun t ht ↦ Subtype.ext (hsu t.val fun j ↦ ?_)⟩
  exact congr_arg Subtype.val (ht j)

/-- The subsheaf of `F` cut out by `N`: its sections over `U` are the elements of `N.obj U`
(`toSheaf_obj_obj`), and its restriction maps are those of `F` (`toSheaf_map_apply_coe`). -/
@[expose] def toSheaf : X.Sheaf (ModuleCat.{u} k) :=
  ⟨N.toPresheaf, N.isSheaf_toPresheaf⟩

theorem toSheaf_obj_obj (U : Opens X) :
    N.toSheaf.obj.obj (op U) = ModuleCat.of k (N.obj U) := (rfl)

@[simp]
theorem toSheaf_map_apply_coe {U V : Opens X} (f : op U ⟶ op V) (s : N.toSheaf.obj.obj (op U)) :
    Subtype.val (N.toSheaf.obj.map f s) = F.obj.map f (Subtype.val s) :=
  (rfl)

/-- The inclusion into `F` of the subsheaf cut out by `N`. -/
def ι : N.toSheaf ⟶ F :=
  ObjectProperty.homMk
    { app U := ModuleCat.ofHom (N.obj U.unop).subtype
      naturality _ _ _ := rfl }

@[simp]
theorem ι_hom_app_apply (U : Opens X) (s : N.toSheaf.obj.obj (op U)) :
    N.ι.hom.app (op U) s = Subtype.val s := (rfl)

/-- The image of the inclusion on the sections over `U` is the submodule `N.obj U`. -/
@[simp]
theorem range_ι_hom_app (U : Opens X) :
    LinearMap.range (N.ι.hom.app (op U)).hom = N.obj U :=
  (N.obj U).range_subtype

/-- The inclusion takes each section of the subsheaf over `U` into the submodule `N.obj U`. -/
theorem ι_hom_app_apply_mem (U : Opens X) (s : N.toSheaf.obj.obj (op U)) :
    N.ι.hom.app (op U) s ∈ N.obj U :=
  (N.range_ι_hom_app U).le (LinearMap.mem_range_self _ s)

instance : Mono N.ι := by
  have (U : (Opens X)ᵒᵖ) : Mono (N.ι.hom.app U) :=
    ConcreteCategory.mono_of_injective _ Subtype.val_injective
  have : Mono N.ι.hom := NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono _ _ _

variable {N} in
/-- A morphism `f : H ⟶ F` whose values lie in the submodules of `N` factors through the
subsheaf cut out by `N`. -/
def lift {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ (U : Opens X) (s : H.obj.obj (op U)), f.hom.app (op U) s ∈ N.obj U) :
    H ⟶ N.toSheaf :=
  ObjectProperty.homMk
    { app U := ModuleCat.ofHom <| LinearMap.codRestrict _ (f.hom.app U).hom (hf U.unop)
      naturality _ _ g := by
        ext s
        exact Subtype.ext (NatTrans.naturality_apply f.hom g s) }

variable {N} in
@[simp]
theorem lift_hom_app_apply_coe {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ (U : Opens X) (s : H.obj.obj (op U)), f.hom.app (op U) s ∈ N.obj U) (U : Opens X)
    (s : H.obj.obj (op U)) :
    Subtype.val ((lift f hf).hom.app (op U) s) = f.hom.app (op U) s := (rfl)

variable {N} in
@[reassoc (attr := simp)]
theorem lift_ι {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ (U : Opens X) (s : H.obj.obj (op U)), f.hom.app (op U) s ∈ N.obj U) :
    lift f hf ≫ N.ι = f := by
  ext U s
  exact lift_hom_app_apply_coe f hf U.unop s

variable {N} in
/-- The factorization through the subsheaf cut out by `N` is unique. -/
theorem lift_unique {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ (U : Opens X) (s : H.obj.obj (op U)), f.hom.app (op U) s ∈ N.obj U)
    (g : H ⟶ N.toSheaf) (hg : g ≫ N.ι = f) : g = lift f hf := by
  rw [← cancel_mono N.ι, hg, lift_ι]

end Submodule

end TopCat.Sheaf

end
