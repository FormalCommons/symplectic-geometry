/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Topology.Sheaves.Stalks
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Basic
import Mathlib.Algebra.Module.FunLike
import SymplecticGeometry.Topology.ContinuousMap.Basic

/-!
# The stalks of the sheaf of locally constant module-valued functions

For a ring `k`, a `k`-module `M` and a topological space `X`, the stalk at any point `x` of the
sheaf of locally constant `M`-valued functions, `TopCat.locallyConstantModuleCatSheaf X k M`, is
`M`: the germ of a locally constant function `f` corresponds to its value `f x`, and `m : M` to
the germ of the constant function `m`. This needs no hypothesis on `X`. In particular two
sections have the same germ at `x` exactly when their values at `x` agree.

The module `M` lives in the universe of the points of `X`: Mathlib's stalks
(`TopCat.Presheaf.stalk`) are defined for presheaves valued in a category whose morphisms lie in
that universe, and the sheaf takes values in `ModuleCat.{max v w} k` for `M : Type w`.

The proof adapts Tau Ceti's computation of the stalks of the sheaf of locally constant
ring-valued functions, `TopCat.locallyConstantRingCatStalkIso`, and its step
`TopCat.germ_locallyConstant_eq_const`, to values in a module. Sections are read as functions
through `TopCat.locallyConstantModuleCatSheafObjEquiv`.

## Main definitions

* `TopCat.locallyConstantModuleCatSheafStalkEquiv X k M x`: the stalk at `x` is `M`, as a
  `k`-linear equivalence that evaluates germs at `x`.

## Main results

* `TopCat.germ_locallyConstantModuleCatSheaf_eq_germ_const`: the germ of a section at `x` is the
  germ of the constant global section with its value at `x`.
* `TopCat.locallyConstantModuleCatSheafStalkEquiv_germ`: the equivalence sends the germ of a
  section to its value at `x`.
* `TopCat.locallyConstantModuleCatSheafStalkEquiv_symm_apply`: its inverse sends `m` to the germ
  of the constant global section `m`.
* `TopCat.germ_locallyConstantModuleCatSheaf_eq_iff`: two sections have the same germ at `x` if
  and only if their values at `x` agree.
* `TopCat.locallyConstantModuleCatSheafStalkEquiv_naturality`: the equivalence is natural in `M`,
  for the morphisms of sheaves `TopCat.locallyConstantModuleCatSheafMap X f` given by linear maps.
* `TopCat.isIso_stalkFunctor_map_locallyConstantModuleCatSheafMap_iff`: in particular the stalk map
  of that morphism at any point is an isomorphism if and only if `f` is bijective.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u v

namespace TopCat

variable {X : TopCat.{v}} {k : Type u} [Ring k] {M : Type v} [AddCommGroup M] [Module k M]

/-- Evaluation at a point `x` of `U` of the sections over `U`. -/
private def locallyConstantModuleCatSheafEvalAt (x : X) (U : Opens X) (hx : x ∈ U) :
    (locallyConstantModuleCatSheaf X k M).presheaf.obj (op U) ⟶ ModuleCat.of k M :=
  ModuleCat.ofHom <| FunLike.evalLinearMap k (LocallyConstant U M) ⟨x, hx⟩ ∘ₗ
    (locallyConstantModuleCatSheafObjEquiv X k M (op U)).symm.toLinearMap

private theorem locallyConstantModuleCatSheafEvalAt_apply (x : X) (U : Opens X) (hx : x ∈ U)
    (t : (locallyConstantModuleCatSheaf X k M).presheaf.obj (op U)) :
    locallyConstantModuleCatSheafEvalAt x U hx t =
      (locallyConstantModuleCatSheafObjEquiv X k M (op U)).symm t ⟨x, hx⟩ :=
  (rfl)

private theorem map_locallyConstantModuleCatSheafEvalAt (x : X) {U V : Opens X} (i : V ⟶ U)
    (hx : x ∈ V) :
    (locallyConstantModuleCatSheaf X k M).presheaf.map i.op ≫
        locallyConstantModuleCatSheafEvalAt x V hx =
      locallyConstantModuleCatSheafEvalAt x U (i.le hx) := by
  refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  rw [ConcreteCategory.comp_apply, locallyConstantModuleCatSheafEvalAt_apply,
    locallyConstantModuleCatSheafEvalAt_apply, locallyConstantModuleCatSheafObjEquiv_symm_map,
    LocallyConstant.coe_comap_apply, ContinuousMap.inclusion_apply_of_opens_le]

/-- Evaluation at `x` of the germs of the sheaf of locally constant `M`-valued functions. -/
private def locallyConstantModuleCatSheafStalkEval (x : X) :
    (locallyConstantModuleCatSheaf X k M).presheaf.stalk x ⟶ ModuleCat.of k M :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ (locallyConstantModuleCatSheaf X k M).presheaf)
    { pt := ModuleCat.of k M
      ι :=
        { app U := locallyConstantModuleCatSheafEvalAt x U.unop.val U.unop.property
          naturality _ _ i :=
            (map_locallyConstantModuleCatSheafEvalAt x i.unop _).trans
              (Category.comp_id _).symm } }

private theorem locallyConstantModuleCatSheafStalkEval_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (t : (locallyConstantModuleCatSheaf X k M).presheaf.obj (op U)) :
    locallyConstantModuleCatSheafStalkEval x
        ((locallyConstantModuleCatSheaf X k M).presheaf.germ U x hx t) =
      (locallyConstantModuleCatSheafObjEquiv X k M (op U)).symm t ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc
      (F := (OpenNhds.inclusion x).op ⋙ (locallyConstantModuleCatSheaf X k M).presheaf)
      _ (op ⟨U, hx⟩)) t |>.trans (locallyConstantModuleCatSheafEvalAt_apply x U hx t)

variable (X k M) in
/-- The germ at `x` of a section of the sheaf of locally constant `M`-valued functions is the germ
of the constant global section with its value at `x`. -/
theorem germ_locallyConstantModuleCatSheaf_eq_germ_const (x : X) (U : Opens X) (hx : x ∈ U)
    (t : (locallyConstantModuleCatSheaf X k M).presheaf.obj (op U)) :
    (locallyConstantModuleCatSheaf X k M).presheaf.germ U x hx t =
      (locallyConstantModuleCatSheaf X k M).presheaf.germ ⊤ x (Opens.mem_top x)
        (locallyConstantModuleCatSheafObjEquiv X k M (op ⊤)
          (LocallyConstant.const _ ((locallyConstantModuleCatSheafObjEquiv X k M (op U)).symm t
            ⟨x, hx⟩))) := by
  obtain ⟨V, hV, hxV, hf⟩ :=
    ((locallyConstantModuleCatSheafObjEquiv X k M (op U)).symm t).isLocallyConstant.exists_open
      ⟨x, hx⟩
  obtain ⟨W, hW⟩ : ∃ W : Opens X, (W : Set X) = Subtype.val '' V :=
    ⟨⟨_, U.isOpen.isOpenMap_subtypeVal _ hV⟩, rfl⟩
  have hWU : W ≤ U := by
    intro y hy
    replace hy : y ∈ (W : Set X) := hy
    rw [hW] at hy
    obtain ⟨y, _, rfl⟩ := hy
    exact y.property
  have hxW : x ∈ W := by rw [← SetLike.mem_coe, hW]; exact ⟨⟨x, hx⟩, hxV, rfl⟩
  refine Presheaf.germ_ext _ W hxW (homOfLE hWU) (homOfLE le_top) ?_
  apply (locallyConstantModuleCatSheafObjEquiv X k M (op W)).symm.injective
  ext ⟨y, hy⟩
  have hy' : y ∈ Subtype.val '' V := by rw [← hW]; exact hy
  obtain ⟨z, hz, rfl⟩ := hy'
  rw [locallyConstantModuleCatSheafObjEquiv_symm_map,
    locallyConstantModuleCatSheafObjEquiv_symm_map, LinearEquiv.symm_apply_apply]
  exact hf z hz

/-- The stalk at `x` is `M`, as an isomorphism in `ModuleCat k`; the underlying linear
equivalence is `locallyConstantModuleCatSheafStalkEquiv`. -/
private def locallyConstantModuleCatSheafStalkIso (x : X) :
    (locallyConstantModuleCatSheaf X k M).presheaf.stalk x ≅ ModuleCat.of k M where
  hom := locallyConstantModuleCatSheafStalkEval x
  inv := ModuleCat.ofHom
      ((locallyConstantModuleCatSheafObjEquiv X k M (op ⊤)).toLinearMap ∘ₗ
        LocallyConstant.constₗ k) ≫
    (locallyConstantModuleCatSheaf X k M).presheaf.germ ⊤ x (Opens.mem_top x)
  hom_inv_id := by
    refine Presheaf.stalk_hom_ext _ fun U hx ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      locallyConstantModuleCatSheafStalkEval_germ, Category.comp_id,
      germ_locallyConstantModuleCatSheaf_eq_germ_const X k M x U hx t]
    simp only [ConcreteCategory.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_toLinearMap]
    exact congrArg _ (congrArg _ (LocallyConstant.ext (LocallyConstant.constₗ_apply_apply k _)))
  inv_hom_id := by
    refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    refine (locallyConstantModuleCatSheafStalkEval_germ x ⊤ (Opens.mem_top x) _).trans ?_
    simp

variable (X k M) in
/-- The stalk at `x` of the sheaf of locally constant `M`-valued functions is `M`: the
`k`-linear equivalence sends the germ of a section to its value at `x`, and `m : M` to the germ
of the constant global section `m`. -/
def locallyConstantModuleCatSheafStalkEquiv (x : X) :
    (locallyConstantModuleCatSheaf X k M).presheaf.stalk x ≃ₗ[k] M :=
  (locallyConstantModuleCatSheafStalkIso x).toLinearEquiv

/-- The stalk equivalence sends the germ of a section to the value of its function at `x`. -/
@[simp]
theorem locallyConstantModuleCatSheafStalkEquiv_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (t : (locallyConstantModuleCatSheaf X k M).presheaf.obj (op U)) :
    locallyConstantModuleCatSheafStalkEquiv X k M x
        ((locallyConstantModuleCatSheaf X k M).presheaf.germ U x hx t) =
      (locallyConstantModuleCatSheafObjEquiv X k M (op U)).symm t ⟨x, hx⟩ :=
  locallyConstantModuleCatSheafStalkEval_germ x U hx t

/-- The inverse of the stalk equivalence sends `m` to the germ of the constant global
section `m`. -/
@[simp]
theorem locallyConstantModuleCatSheafStalkEquiv_symm_apply (x : X) (m : M) :
    (locallyConstantModuleCatSheafStalkEquiv X k M x).symm m =
      (locallyConstantModuleCatSheaf X k M).presheaf.germ ⊤ x (Opens.mem_top x)
        (locallyConstantModuleCatSheafObjEquiv X k M (op ⊤) (LocallyConstant.const _ m)) :=
  (rfl)

/-- Two sections of the sheaf of locally constant `M`-valued functions, over possibly different
neighbourhoods of `x`, have the same germ at `x` if and only if their values at `x` agree. -/
@[simp]
theorem germ_locallyConstantModuleCatSheaf_eq_iff (x : X) {U V : Opens X} (hxU : x ∈ U)
    (hxV : x ∈ V) (s : (locallyConstantModuleCatSheaf X k M).presheaf.obj (op U))
    (t : (locallyConstantModuleCatSheaf X k M).presheaf.obj (op V)) :
    (locallyConstantModuleCatSheaf X k M).presheaf.germ U x hxU s =
        (locallyConstantModuleCatSheaf X k M).presheaf.germ V x hxV t ↔
      (locallyConstantModuleCatSheafObjEquiv X k M (op U)).symm s ⟨x, hxU⟩ =
        (locallyConstantModuleCatSheafObjEquiv X k M (op V)).symm t ⟨x, hxV⟩ := by
  rw [← (locallyConstantModuleCatSheafStalkEquiv X k M x).injective.eq_iff,
    locallyConstantModuleCatSheafStalkEquiv_germ, locallyConstantModuleCatSheafStalkEquiv_germ]

variable {N : Type v} [AddCommGroup N] [Module k N]

/-- The stalk equivalence is natural in the module: on stalks at `x`, the morphism of sheaves given
by a linear map `f : M →ₗ[k] N` corresponds to `f`.

The image of `s` under the morphism is marked `no_index`: before simp looks the lemma up, it
rewrites the stalk written with `Presheaf.stalkFunctor` in the type of that image, so a key that
indexed the image would not match. -/
@[simp]
theorem locallyConstantModuleCatSheafStalkEquiv_naturality (x : X) (f : M →ₗ[k] N)
    (s : (locallyConstantModuleCatSheaf X k M).presheaf.stalk x) :
    locallyConstantModuleCatSheafStalkEquiv X k N x
        (no_index ((Presheaf.stalkFunctor _ x).map (locallyConstantModuleCatSheafMap X f).hom s)) =
      f (locallyConstantModuleCatSheafStalkEquiv X k M x s) := by
  rw [← (locallyConstantModuleCatSheafStalkEquiv X k M x).symm_apply_apply s,
    locallyConstantModuleCatSheafStalkEquiv_symm_apply, Presheaf.stalkFunctor_map_germ_apply,
    locallyConstantModuleCatSheafStalkEquiv_germ,
    locallyConstantModuleCatSheafObjEquiv_symm_hom_app]
  simp

/-- The stalk map at `x` of the morphism of sheaves given by a linear map `f : M →ₗ[k] N` is an
isomorphism if and only if `f` is bijective. -/
theorem isIso_stalkFunctor_map_locallyConstantModuleCatSheafMap_iff (x : X) (f : M →ₗ[k] N) :
    IsIso ((Presheaf.stalkFunctor _ x).map (locallyConstantModuleCatSheafMap X f).hom) ↔
      Function.Bijective f := by
  have h : locallyConstantModuleCatSheafStalkEquiv X k N x ∘
      (Presheaf.stalkFunctor _ x).map (locallyConstantModuleCatSheafMap X f).hom =
        f ∘ locallyConstantModuleCatSheafStalkEquiv X k M x :=
    funext (locallyConstantModuleCatSheafStalkEquiv_naturality x f)
  rw [ConcreteCategory.isIso_iff_bijective,
    ← EquivLike.comp_bijective _ (locallyConstantModuleCatSheafStalkEquiv X k N x), h,
    EquivLike.bijective_comp]

end TopCat

end
