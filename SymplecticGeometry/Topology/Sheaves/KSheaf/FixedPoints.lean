/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import SymplecticGeometry.Topology.Sheaves.FixedPoints
public import TauCeti.Topology.Sheaves.KSheaf.OfPresheaf
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import SymplecticGeometry.Topology.Sheaves.KSheaf.OfPresheaf

/-!
# The K-sheaf of the subsheaf of fixed sections

Let `F` be a sheaf of `k`-modules on a space `X` and `φ i`, for `i` in a finite type `ι`,
endomorphisms of `F`. The value on a compact set `K` of the K-presheaf of `F`
(`TopCat.Presheaf.toKPresheaf`) is the module of germs of sections of `F` along `K`, and each
`φ i` acts on it. This file shows that the K-presheaf of the subsheaf
`TopCat.Sheaf.fixedPoints F φ` of the sections that every `φ i` fixes is, on each compact set
`K`, the submodule of the germs along `K` that every `φ i` fixes, naturally in `K`. On a locally
compact Hausdorff space the K-presheaf of a sheaf `G` is, by definition, the K-sheaf
`(TopCat.sheafEquivKSheaf _ X).functor.obj G` of Tau Ceti (see its simp lemma
`TopCat.sheafEquivKSheaf_functor_obj_obj`), so this computes the K-sheaf of the fixed sections.

The point is that a germ along `K` that each `φ i` fixes is the germ of a section over an open
neighbourhood `U` of `K`, and `φ i` fixes that section on a smaller open neighbourhood `W i` of
`K`. As `ι` is finite, the intersection of `U` and the `W i` is still an open neighbourhood of
`K`, on which every `φ i` fixes the section. For an infinite family this can fail.

## Main declarations

* `TopCat.Sheaf.kFixedPointsFunctor F φ`: the germs along compact sets that every `φ i` fixes,
  as a subfunctor of the K-presheaf of `F`. It is the general construction
  `CategoryTheory.Functor.fixedSubfunctor` for the K-presheaf of `F` and the endomorphisms
  `Presheaf.toKPresheafFunctorMap (φ i)`, so its value on `K` is the submodule
  `CategoryTheory.Functor.fixedSubmodule` of the germs along `K` that every `φ i` fixes.
* `TopCat.Sheaf.toKPresheafFixedPointsIso F φ`: for finite `ι`, the natural isomorphism from the
  K-presheaf of `TopCat.Sheaf.fixedPoints F φ` to `TopCat.Sheaf.kFixedPointsFunctor F φ`, and
  `TopCat.Sheaf.coe_toKPresheafFixedPointsIso_hom_app_kGerm_apply`: it sends the germ along `K` of
  a fixed section over an open neighbourhood of `K` to the germ along `K` of that section of `F`;
  conversely, `TopCat.Sheaf.toKPresheafFixedPointsIso_inv_app_kGerm_apply`: its inverse sends the
  germ of a section of `F` that every `φ i` fixes to the germ of that section, read as a fixed
  section.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.1.8 (sheaves and K-sheaves).
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace TopCat.Sheaf

variable {k : Type u} [Ring k] {X : TopCat.{u}} (F : X.Sheaf (ModuleCat.{u} k)) {ι : Type*}
  (φ : ι → (F.obj ⟶ F.obj))

/-- The germs along compact sets that every `φ i` fixes, as a functor of the compact set: the
subfunctor of the K-presheaf of `F` of the germs that every `Presheaf.toKPresheafFunctorMap (φ i)`
fixes. -/
noncomputable abbrev kFixedPointsFunctor : (Compacts X)ᵒᵖ ⥤ ModuleCat.{u} k :=
  (Presheaf.toKPresheaf F.obj).fixedSubfunctor fun i ↦ Presheaf.toKPresheafFunctorMap (φ i)

variable {F φ} in
/-- The germ along `K` of a section that every `φ i` fixes is a germ that every `φ i` fixes. -/
theorem kGerm_mem_fixedSubmodule (K : Compacts X) (U : Opens X) (hU : (K : Set X) ⊆ U)
    {s : F.obj.obj (op U)} (hs : s ∈ F.obj.fixedSubmodule φ (op U)) :
    Presheaf.kGerm F.obj K U hU s ∈
      (Presheaf.toKPresheaf F.obj).fixedSubmodule (fun i ↦ Presheaf.toKPresheafFunctorMap (φ i))
        (op K) := by
  rw [Functor.mem_fixedSubmodule_iff] at hs
  rw [Functor.mem_fixedSubmodule_iff]
  intro i
  simp only [Presheaf.toKPresheafFunctorMap_app, Presheaf.kGerm_toKPresheafFunctorMapApp_apply,
    hs i]

/-- On germs, each `φ i` fixes the inclusion of the fixed sections. -/
@[reassoc]
theorem toKPresheafFunctorMap_fixedPointsι_hom_comp (i : ι) :
    Presheaf.toKPresheafFunctorMap (fixedPointsι F φ).hom ≫ Presheaf.toKPresheafFunctorMap (φ i) =
      Presheaf.toKPresheafFunctorMap (fixedPointsι F φ).hom := by
  rw [← Presheaf.toKPresheafFunctor_map, ← Presheaf.toKPresheafFunctor_map, ← Functor.map_comp,
    fixedPointsι_hom_comp]

/-- The natural map from the germs along compact sets of the fixed sections to the germs that
every `φ i` fixes: the inclusion of the fixed sections on germs, with its codomain restricted. -/
noncomputable def toKPresheafFixedPointsHom :
    Presheaf.toKPresheaf (fixedPoints F φ).obj ⟶ kFixedPointsFunctor F φ :=
  Functor.fixedSubfunctorLift (Presheaf.toKPresheafFunctorMap (fixedPointsι F φ).hom)
    (toKPresheafFunctorMap_fixedPointsι_hom_comp F φ)

/- Not `@[simp]`: Tau Ceti's dsimp lemma `TopCat.Presheaf.toKPresheaf_obj` rewrites the implicit
objects of `ModuleCat.Hom.hom` on the left-hand side, so `simp` would never use it. Use it with
`simp only`. -/
theorem coe_toKPresheafFixedPointsHom_app_apply (K : Compacts X)
    (x : (Presheaf.toKPresheaf (fixedPoints F φ).obj).obj (op K)) :
    (((toKPresheafFixedPointsHom F φ).app (op K)).hom x).val =
      (Presheaf.toKPresheafFunctorMap (fixedPointsι F φ).hom).app (op K) x :=
  Functor.coe_submoduleSubfunctorLift_app_apply _ _ _ x

theorem toKPresheafFixedPointsHom_injective (K : Compacts X) :
    Function.Injective ((toKPresheafFixedPointsHom F φ).app (op K)) := by
  intro x y hxy
  replace hxy := congrArg Subtype.val hxy
  obtain ⟨U, hU, s, rfl⟩ :=
    Presheaf.exists_kGerm_apply_eq_of_concreteCategory (fixedPoints F φ).obj x
  obtain ⟨V, hV, t, rfl⟩ :=
    Presheaf.exists_kGerm_apply_eq_of_concreteCategory (fixedPoints F φ).obj y
  simp only [coe_toKPresheafFixedPointsHom_app_apply, Presheaf.toKPresheafFunctorMap_app,
    Presheaf.kGerm_toKPresheafFunctorMapApp_apply,
    Presheaf.kGerm_apply_eq_kGerm_apply_iff_of_concreteCategory] at hxy
  obtain ⟨W, hW, iU, iV, h⟩ := hxy
  refine (Presheaf.kGerm_apply_eq_kGerm_apply_iff_of_concreteCategory _ hU hV s t).2
    ⟨W, hW, iU, iV, fixedPointsι_hom_app_injective F φ W ?_⟩
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]

/-- A germ along `K` that each of finitely many `φ i` fixes is the germ of a fixed section: it is
the germ of a section over an open neighbourhood `U` of `K`, which `φ i` fixes on an open
neighbourhood `W i` of `K`, and so every `φ i` fixes it on `U ⊓ ⨅ i, W i`. -/
theorem toKPresheafFixedPointsHom_surjective [Finite ι] (K : Compacts X) :
    Function.Surjective ((toKPresheafFixedPointsHom F φ).app (op K)) := by
  rintro ⟨y, hy⟩
  obtain ⟨U, hU, s, rfl⟩ := Presheaf.exists_kGerm_apply_eq_of_concreteCategory F.obj y
  rw [Functor.mem_fixedSubmodule_iff] at hy
  simp only [Presheaf.toKPresheafFunctorMap_app, Presheaf.kGerm_toKPresheafFunctorMapApp_apply,
    Presheaf.kGerm_apply_eq_kGerm_apply_iff_of_concreteCategory] at hy
  choose W hW iU iV h using hy
  let W' : Opens X := U ⊓ ⨅ i, W i
  have hW' : (K : Set X) ⊆ W' := by
    rw [Opens.coe_inf, Opens.coe_iInf]
    exact Set.subset_inter hU (Set.subset_iInter hW)
  let j : W' ⟶ U := homOfLE inf_le_left
  have jW (i : ι) : W' ⟶ W i := homOfLE (inf_le_right.trans (iInf_le _ i))
  have hs : F.obj.map j.op s ∈ F.obj.fixedSubmodule φ (op W') := by
    rw [Functor.mem_fixedSubmodule_iff]
    intro i
    have e₁ : j = jW i ≫ iU i := Subsingleton.elim _ _
    have e₂ : j = jW i ≫ iV i := Subsingleton.elim _ _
    rw [NatTrans.naturality_apply]
    nth_rw 1 [e₁]
    rw [e₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, h i]
  refine ⟨Presheaf.kGerm (fixedPoints F φ).obj K W' hW'
    ((fixedPointsObjEquiv F φ W').symm ⟨_, hs⟩), Subtype.ext ?_⟩
  simp only [coe_toKPresheafFixedPointsHom_app_apply, Presheaf.toKPresheafFunctorMap_app,
    Presheaf.kGerm_toKPresheafFunctorMapApp_apply,
    fixedPointsι_hom_app_fixedPointsObjEquiv_symm_apply]
  exact Presheaf.kGerm_res_apply F.obj K j hW' s

/-- **The germs of fixed sections are the fixed germs**, for a finite family of endomorphisms.
For a sheaf of modules `F` and endomorphisms `φ i` of `F` indexed by a finite type, the value on
each compact set `K` of the K-presheaf of the subsheaf `TopCat.Sheaf.fixedPoints F φ` of fixed
sections is, naturally in `K`, the submodule of the value on `K` of the K-presheaf of `F` of the
germs that every `φ i` fixes. On a locally compact Hausdorff space, the K-presheaf of a sheaf `G`
is the K-sheaf `(TopCat.sheafEquivKSheaf _ X).functor.obj G`
(`TopCat.sheafEquivKSheaf_functor_obj_obj`), so this is the value on `K` of the K-sheaf of the
fixed sections. -/
noncomputable def toKPresheafFixedPointsIso [Finite ι] :
    (Presheaf.toKPresheaf (fixedPoints F φ).obj) ≅ kFixedPointsFunctor F φ :=
  NatIso.ofComponents
    (fun K ↦ (LinearEquiv.ofBijective ((toKPresheafFixedPointsHom F φ).app K).hom
      ⟨toKPresheafFixedPointsHom_injective F φ K.unop,
        toKPresheafFixedPointsHom_surjective F φ K.unop⟩).toModuleIso)
    fun f ↦ (toKPresheafFixedPointsHom F φ).naturality f

@[simp]
theorem toKPresheafFixedPointsIso_hom_app [Finite ι] (K : Compacts X) :
    (toKPresheafFixedPointsIso F φ).hom.app (op K) = (toKPresheafFixedPointsHom F φ).app (op K) :=
  (rfl)

/-- `TopCat.Sheaf.toKPresheafFixedPointsIso` sends the germ along `K` of a fixed section over an
open neighbourhood `U` of `K` to the germ along `K` of that section of `F`. -/
theorem coe_toKPresheafFixedPointsIso_hom_app_kGerm_apply [Finite ι] (K : Compacts X)
    (U : Opens X) (hU : (K : Set X) ⊆ U) (s : (fixedPoints F φ).obj.obj (op U)) :
    ((toKPresheafFixedPointsIso F φ).hom.app (op K)
        (Presheaf.kGerm (fixedPoints F φ).obj K U hU s)).val =
      Presheaf.kGerm F.obj K U hU ((fixedPointsι F φ).hom.app (op U) s) := by
  simp only [toKPresheafFixedPointsIso_hom_app, coe_toKPresheafFixedPointsHom_app_apply,
    Presheaf.toKPresheafFunctorMap_app, Presheaf.kGerm_toKPresheafFunctorMapApp_apply]

/-- The inverse of `TopCat.Sheaf.toKPresheafFixedPointsIso` sends the germ along `K` of a section
`s` of `F` over an open neighbourhood `U` of `K` that every `φ i` fixes to the germ along `K` of
`s`, read as a section of `TopCat.Sheaf.fixedPoints F φ`. -/
theorem toKPresheafFixedPointsIso_inv_app_kGerm_apply [Finite ι] (K : Compacts X)
    (U : Opens X) (hU : (K : Set X) ⊆ U) (s : F.obj.obj (op U))
    (hs : s ∈ F.obj.fixedSubmodule φ (op U)) :
    (toKPresheafFixedPointsIso F φ).inv.app (op K)
        (⟨Presheaf.kGerm F.obj K U hU s, kGerm_mem_fixedSubmodule K U hU hs⟩ :
          (kFixedPointsFunctor F φ).obj (op K)) =
      Presheaf.kGerm (fixedPoints F φ).obj K U hU ((fixedPointsObjEquiv F φ U).symm ⟨s, hs⟩) := by
  have h := coe_toKPresheafFixedPointsIso_hom_app_kGerm_apply F φ K U hU
    ((fixedPointsObjEquiv F φ U).symm ⟨s, hs⟩)
  rw [fixedPointsι_hom_app_fixedPointsObjEquiv_symm_apply] at h
  have h' : (toKPresheafFixedPointsIso F φ).hom.app (op K)
      (Presheaf.kGerm (fixedPoints F φ).obj K U hU ((fixedPointsObjEquiv F φ U).symm ⟨s, hs⟩)) =
      ⟨Presheaf.kGerm F.obj K U hU s, kGerm_mem_fixedSubmodule K U hU hs⟩ :=
    Subtype.ext h
  rw [← h']
  exact Iso.hom_inv_id_app_apply _ _ _

end TopCat.Sheaf

end
