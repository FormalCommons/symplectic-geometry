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

* `TopCat.Sheaf.kFixedPointsSubmodule F φ K`: the germs along `K` that every `φ i` fixes, as a
  submodule of the value on `K` of the K-presheaf of `F`; as a functor of `K`,
  `TopCat.Sheaf.kFixedPointsFunctor F φ`.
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

/-- The germs along a compact set `K` that every endomorphism `φ i` fixes, as a submodule of the
value on `K` of the K-presheaf of `F`, on which `φ i` acts by `Presheaf.toKPresheafFunctorMap`. -/
noncomputable def kFixedPointsSubmodule (K : Compacts X) :
    _root_.Submodule k ((Presheaf.toKPresheaf F.obj).obj (op K)) :=
  ⨅ i, LinearMap.eqLocus ((Presheaf.toKPresheafFunctorMap (φ i)).app (op K)).hom LinearMap.id

variable {F φ} in
theorem mem_kFixedPointsSubmodule_iff {K : Compacts X}
    {x : (Presheaf.toKPresheaf F.obj).obj (op K)} :
    x ∈ kFixedPointsSubmodule F φ K ↔
      ∀ i, (Presheaf.toKPresheafFunctorMap (φ i)).app (op K) x = x := by
  simp [kFixedPointsSubmodule]

variable {F φ} in
/-- The restriction maps of the K-presheaf of `F` send germs that every `φ i` fixes to germs that
every `φ i` fixes. -/
theorem map_mem_kFixedPointsSubmodule {K L : Compacts X} (f : op K ⟶ op L)
    {x : (Presheaf.toKPresheaf F.obj).obj (op K)} (hx : x ∈ kFixedPointsSubmodule F φ K) :
    (Presheaf.toKPresheaf F.obj).map f x ∈ kFixedPointsSubmodule F φ L := by
  rw [mem_kFixedPointsSubmodule_iff] at hx ⊢
  intro i
  rw [NatTrans.naturality_apply, hx i]

/-- The germs along compact sets that every `φ i` fixes, as a functor of the compact set: the
subfunctor of the K-presheaf of `F` cut out by `TopCat.Sheaf.kFixedPointsSubmodule`. -/
@[expose, simps obj]
noncomputable def kFixedPointsFunctor : (Compacts X)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj K := ModuleCat.of k (kFixedPointsSubmodule F φ K.unop)
  map f := ModuleCat.ofHom (((Presheaf.toKPresheaf F.obj).map f).hom.restrict
      fun _ hx ↦ map_mem_kFixedPointsSubmodule f hx)
  map_id K := by
    ext x
    exact congrArg (fun g ↦ g.hom x.val) ((Presheaf.toKPresheaf F.obj).map_id K)
  map_comp f g := by
    ext x
    exact congrArg (fun g ↦ g.hom x.val) ((Presheaf.toKPresheaf F.obj).map_comp f g)

variable {F φ} in
@[simp]
theorem coe_kFixedPointsFunctor_map_apply {K L : Compacts X} (f : op K ⟶ op L)
    (x : (kFixedPointsFunctor F φ).obj (op K)) :
    (((kFixedPointsFunctor F φ).map f).hom x).val = (Presheaf.toKPresheaf F.obj).map f x.val :=
  (rfl)

variable {F φ} in
/-- The germ along `K` of a section that every `φ i` fixes is a germ that every `φ i` fixes. -/
theorem kGerm_mem_kFixedPointsSubmodule (K : Compacts X) (U : Opens X) (hU : (K : Set X) ⊆ U)
    {s : F.obj.obj (op U)} (hs : s ∈ fixedPointsSubmodule F φ U) :
    Presheaf.kGerm F.obj K U hU s ∈ kFixedPointsSubmodule F φ K := by
  rw [mem_fixedPointsSubmodule_iff] at hs
  rw [mem_kFixedPointsSubmodule_iff]
  intro i
  simp only [Presheaf.toKPresheafFunctorMap_app, Presheaf.kGerm_toKPresheafFunctorMapApp_apply,
    hs i]

/-- On germs along `K`, the inclusion of the fixed sections takes its values in the germs that
every `φ i` fixes. -/
theorem toKPresheafFunctorMap_fixedPointsι_apply_mem (K : Compacts X)
    (x : (Presheaf.toKPresheaf (fixedPoints F φ).obj).obj (op K)) :
    (Presheaf.toKPresheafFunctorMap (fixedPointsι F φ).hom).app (op K) x ∈
      kFixedPointsSubmodule F φ K := by
  rw [mem_kFixedPointsSubmodule_iff]
  intro i
  rw [← NatTrans.comp_app_apply, ← Presheaf.toKPresheafFunctor_map,
    ← Presheaf.toKPresheafFunctor_map, ← Functor.map_comp, fixedPointsι_hom_comp]

/-- The map from the germs along `K` of the fixed sections to the germs along `K` that every `φ i`
fixes: the inclusion of the fixed sections on germs, with its codomain restricted. -/
noncomputable def toKPresheafFixedPointsHom (K : Compacts X) :
    (Presheaf.toKPresheaf (fixedPoints F φ).obj).obj (op K) ⟶
      (kFixedPointsFunctor F φ).obj (op K) :=
  ModuleCat.ofHom <| LinearMap.codRestrict _
    ((Presheaf.toKPresheafFunctorMap (fixedPointsι F φ).hom).app (op K)).hom
    (toKPresheafFunctorMap_fixedPointsι_apply_mem F φ K)

/- Not `@[simp]`: Tau Ceti's dsimp lemma `TopCat.Presheaf.toKPresheaf_obj` rewrites the implicit
objects of `ModuleCat.Hom.hom` on the left-hand side, so `simp` would never use it. Use it with
`simp only`. -/
theorem coe_toKPresheafFixedPointsHom_apply (K : Compacts X)
    (x : (Presheaf.toKPresheaf (fixedPoints F φ).obj).obj (op K)) :
    ((toKPresheafFixedPointsHom F φ K).hom x).val =
      (Presheaf.toKPresheafFunctorMap (fixedPointsι F φ).hom).app (op K) x :=
  (rfl)

theorem toKPresheafFixedPointsHom_injective (K : Compacts X) :
    Function.Injective (toKPresheafFixedPointsHom F φ K) := by
  intro x y hxy
  replace hxy := congrArg Subtype.val hxy
  obtain ⟨U, hU, s, rfl⟩ :=
    Presheaf.exists_kGerm_apply_eq_of_concreteCategory (fixedPoints F φ).obj x
  obtain ⟨V, hV, t, rfl⟩ :=
    Presheaf.exists_kGerm_apply_eq_of_concreteCategory (fixedPoints F φ).obj y
  simp only [coe_toKPresheafFixedPointsHom_apply, Presheaf.toKPresheafFunctorMap_app,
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
    Function.Surjective (toKPresheafFixedPointsHom F φ K) := by
  rintro ⟨y, hy⟩
  obtain ⟨U, hU, s, rfl⟩ := Presheaf.exists_kGerm_apply_eq_of_concreteCategory F.obj y
  rw [mem_kFixedPointsSubmodule_iff] at hy
  simp only [Presheaf.toKPresheafFunctorMap_app, Presheaf.kGerm_toKPresheafFunctorMapApp_apply,
    Presheaf.kGerm_apply_eq_kGerm_apply_iff_of_concreteCategory] at hy
  choose W hW iU iV h using hy
  let W' : Opens X := U ⊓ ⨅ i, W i
  have hW' : (K : Set X) ⊆ W' := by
    rw [Opens.coe_inf, Opens.coe_iInf]
    exact Set.subset_inter hU (Set.subset_iInter hW)
  let j : W' ⟶ U := homOfLE inf_le_left
  have jW (i : ι) : W' ⟶ W i := homOfLE (inf_le_right.trans (iInf_le _ i))
  have hs : F.obj.map j.op s ∈ fixedPointsSubmodule F φ W' := by
    rw [mem_fixedPointsSubmodule_iff]
    intro i
    have e₁ : j = jW i ≫ iU i := Subsingleton.elim _ _
    have e₂ : j = jW i ≫ iV i := Subsingleton.elim _ _
    rw [NatTrans.naturality_apply]
    nth_rw 1 [e₁]
    rw [e₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, h i]
  refine ⟨Presheaf.kGerm (fixedPoints F φ).obj K W' hW'
    ((fixedPointsObjEquiv F φ W').symm ⟨_, hs⟩), Subtype.ext ?_⟩
  simp only [coe_toKPresheafFixedPointsHom_apply, Presheaf.toKPresheafFunctorMap_app,
    Presheaf.kGerm_toKPresheafFunctorMapApp_apply,
    fixedPointsι_hom_app_fixedPointsObjEquiv_symm_apply]
  exact Presheaf.kGerm_res_apply F.obj K j hW' s

/-- The maps `TopCat.Sheaf.toKPresheafFixedPointsHom` commute with the restriction maps. -/
@[reassoc]
theorem toKPresheafFixedPointsHom_naturality {K L : Compacts X} (f : op K ⟶ op L) :
    (Presheaf.toKPresheaf (fixedPoints F φ).obj).map f ≫ toKPresheafFixedPointsHom F φ L =
      toKPresheafFixedPointsHom F φ K ≫ (kFixedPointsFunctor F φ).map f := by
  ext x
  exact Subtype.ext
    (NatTrans.naturality_apply (Presheaf.toKPresheafFunctorMap (fixedPointsι F φ).hom) f x)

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
    (fun K ↦ (LinearEquiv.ofBijective (toKPresheafFixedPointsHom F φ K.unop).hom
      ⟨toKPresheafFixedPointsHom_injective F φ K.unop,
        toKPresheafFixedPointsHom_surjective F φ K.unop⟩).toModuleIso)
    fun f ↦ toKPresheafFixedPointsHom_naturality F φ f

@[simp]
theorem toKPresheafFixedPointsIso_hom_app [Finite ι] (K : Compacts X) :
    (toKPresheafFixedPointsIso F φ).hom.app (op K) = toKPresheafFixedPointsHom F φ K :=
  (rfl)

/-- `TopCat.Sheaf.toKPresheafFixedPointsIso` sends the germ along `K` of a fixed section over an
open neighbourhood `U` of `K` to the germ along `K` of that section of `F`. -/
theorem coe_toKPresheafFixedPointsIso_hom_app_kGerm_apply [Finite ι] (K : Compacts X)
    (U : Opens X) (hU : (K : Set X) ⊆ U) (s : (fixedPoints F φ).obj.obj (op U)) :
    ((toKPresheafFixedPointsIso F φ).hom.app (op K)
        (Presheaf.kGerm (fixedPoints F φ).obj K U hU s) : kFixedPointsSubmodule F φ K).val =
      Presheaf.kGerm F.obj K U hU ((fixedPointsι F φ).hom.app (op U) s) := by
  simp only [toKPresheafFixedPointsIso_hom_app, coe_toKPresheafFixedPointsHom_apply,
    Presheaf.toKPresheafFunctorMap_app, Presheaf.kGerm_toKPresheafFunctorMapApp_apply]

/-- The inverse of `TopCat.Sheaf.toKPresheafFixedPointsIso` sends the germ along `K` of a section
`s` of `F` over an open neighbourhood `U` of `K` that every `φ i` fixes to the germ along `K` of
`s`, read as a section of `TopCat.Sheaf.fixedPoints F φ`. -/
theorem toKPresheafFixedPointsIso_inv_app_kGerm_apply [Finite ι] (K : Compacts X)
    (U : Opens X) (hU : (K : Set X) ⊆ U) (s : F.obj.obj (op U))
    (hs : s ∈ fixedPointsSubmodule F φ U) :
    (toKPresheafFixedPointsIso F φ).inv.app (op K)
        (⟨Presheaf.kGerm F.obj K U hU s, kGerm_mem_kFixedPointsSubmodule K U hU hs⟩ :
          (kFixedPointsFunctor F φ).obj (op K)) =
      Presheaf.kGerm (fixedPoints F φ).obj K U hU ((fixedPointsObjEquiv F φ U).symm ⟨s, hs⟩) := by
  have h := coe_toKPresheafFixedPointsIso_hom_app_kGerm_apply F φ K U hU
    ((fixedPointsObjEquiv F φ U).symm ⟨s, hs⟩)
  rw [fixedPointsι_hom_app_fixedPointsObjEquiv_symm_apply] at h
  have h' : (toKPresheafFixedPointsIso F φ).hom.app (op K)
      (Presheaf.kGerm (fixedPoints F φ).obj K U hU ((fixedPointsObjEquiv F φ U).symm ⟨s, hs⟩)) =
      ⟨Presheaf.kGerm F.obj K U hU s, kGerm_mem_kFixedPointsSubmodule K U hU hs⟩ :=
    Subtype.ext h
  rw [← h']
  exact Iso.hom_inv_id_app_apply _ _ _

end TopCat.Sheaf

end
