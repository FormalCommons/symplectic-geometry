/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Basic
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic
import SymplecticGeometry.CategoryTheory.Sites.Sheaf

/-!
# Trivializing a sheaf of modules by a global section

Let `F` be a sheaf of `k`-modules on a topological space `X` and `s` a global section of `F`.
Locally constant functions act on the sections of `F` (Tau Ceti's
`TopCat.Sheaf.instModuleLocallyConstant`), so `f ↦ f • s|_U` is a morphism from the sheaf of
locally constant `k`-valued functions to `F`. If at every point `x` the germ of `s` freely
generates the stalk, that is if `c ↦ c • sₓ` is a bijection from `k` onto `Fₓ`, this morphism is
an isomorphism, which trivializes `F`.

The proof works on sections. Over an open `U`, the map is injective because `f • s|_U` has germ
`f x • sₓ` at `x`. It is surjective because the coefficient of a section `t` at `x`, the scalar
`c` with `tₓ = c • sₓ`, is locally constant: `t` and `c • s` agree near `x`, so the coefficient
is `c` near `x`.

The sheaf and its coefficients live in one universe, as Tau Ceti's action of locally constant
functions on sections requires.

## Main definitions

* `TopCat.Sheaf.locallyConstantSMulHom F s`: the morphism of sheaves
  `TopCat.locallyConstantModuleCatSheaf X k k ⟶ F` that sends `f` to `f • s|_U`.
* `TopCat.Sheaf.locallyConstantSMulIso hs`: the same morphism as an isomorphism, when `s`
  freely generates every stalk.
* `TopCat.Sheaf.locallyConstantSMulEquiv hs U`: the same map on the sections over `U`, as a
  `k`-linear equivalence; its inverse sends a section to its coefficient function.

## Main results

* `TopCat.Presheaf.isLocallyConstant_of_germ_eq_smul_germ`: on an open `U`, the coefficient
  function `a` of a section `t` against a section `s` whose germs are torsion-free, that is with
  `tₓ = a x • sₓ` at every point of `U`, is locally constant.
* `TopCat.Sheaf.isIso_locallyConstantSMulHom`: the morphism is an isomorphism when `s` freely
  generates every stalk.
* `TopCat.Sheaf.bijective_locallyConstantSMulHom_hom_app`: under the same hypothesis, it is a
  bijection on the sections over every open.
* `TopCat.Sheaf.germ_eq_locallyConstantSMulEquiv_symm_apply_smul`: the germ of a section `t` at
  `x` is its coefficient at `x` times `sₓ`.
* `TopCat.Sheaf.locallyConstantSMulIso_inv_hom_app_apply`: on sections, the inverse of the
  isomorphism is the inverse of `locallyConstantSMulEquiv`.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat.Presheaf

variable {X : TopCat.{u}} {k : Type u} [Ring k]

/-- Let `s` and `t` be sections of a presheaf of `k`-modules over an open `U`, such that at every
point `x` of `U` the map `c ↦ c • sₓ` from `k` to the stalk is injective. A function `a` on `U`
with `tₓ = a x • sₓ` at every point `x` of `U` is locally constant: near `x`, the sections `t`
and `a x • s` agree, so there `a` takes the value `a x`. -/
theorem isLocallyConstant_of_germ_eq_smul_germ (F : X.Presheaf (ModuleCat.{u} k)) {U : Opens X}
    {s t : F.obj (op U)}
    (hs : ∀ x (hx : x ∈ U), Function.Injective fun c : k ↦ c • F.germ U x hx s)
    {a : U → k} (ha : ∀ x : U, F.germ U x x.property t = a x • F.germ U x x.property s) :
    IsLocallyConstant a := by
  refine (IsLocallyConstant.iff_exists_open a).2 fun x ↦ ?_
  have h : F.germ U x x.property t = F.germ U x x.property (a x • s) := by
    rw [map_smul, ha]
  obtain ⟨W, hxW, iW, jW, hW⟩ := germ_eq F x x.property x.property _ _ h
  refine ⟨Subtype.val ⁻¹' W, W.isOpen.preimage continuous_subtypeVal, hxW, fun y hy ↦
    hs y y.property ?_⟩
  have hy := congrArg (F.germ W y hy) hW
  rwa [germ_res_apply, germ_res_apply, ha, map_smul] at hy

end TopCat.Presheaf

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {k : Type u} [Ring k] (F : X.Sheaf (ModuleCat.{u} k))
  (s : F.presheaf.obj (op ⊤))

/-- The `k`-linear map `f ↦ f • s|_U` from locally constant functions on `U` to sections over
`U`; the components of `locallyConstantSMulHom`. -/
private def locallyConstantSMulₗ (U : Opens X) :
    LocallyConstant U k →ₗ[k] F.presheaf.obj (op U) where
  toFun f := f • F.presheaf.map (homOfLE le_top).op s
  map_add' f g := add_smul f g _
  map_smul' c f := Presheaf.section_ext F _ _ _ fun x hx ↦ by
    simp [germ_smul, mul_smul]

private theorem germ_locallyConstantSMulₗ (U : Opens X) (f : LocallyConstant U k) (x : X)
    (hx : x ∈ U) :
    F.presheaf.germ U x hx (locallyConstantSMulₗ F s U f) =
      f ⟨x, hx⟩ • F.presheaf.germ ⊤ x _root_.trivial s := by
  simp [locallyConstantSMulₗ]

/-- For a global section `s` of a sheaf of `k`-modules `F`, the morphism from the sheaf of
locally constant `k`-valued functions to `F` that sends a locally constant function `f` on `U` to
`f • s|_U`. -/
def locallyConstantSMulHom : TopCat.locallyConstantModuleCatSheaf X k k ⟶ F where
  hom :=
    { app U := ConcreteCategory.ofHom (locallyConstantSMulₗ F s U.unop ∘ₗ
        (TopCat.locallyConstantModuleCatSheafObjEquiv X k k U).symm.toLinearMap)
      naturality U V i := by
        ext t
        obtain ⟨f, rfl⟩ := (TopCat.locallyConstantModuleCatSheafObjEquiv X k k U).surjective t
        simp only [locallyConstantSMulₗ, ConcreteCategory.hom_ofHom, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.coe_mk,
          AddHom.coe_mk, ModuleCat.hom_comp, TopCat.locallyConstantModuleCatSheaf_map_objEquiv]
        rw [← i.op_unop, map_smul_locallyConstant, ← ConcreteCategory.comp_apply,
          ← Functor.map_comp]
        -- both sides restrict `s` from `⊤` to `V`, and morphisms of opens are unique
        rfl }

/-- The image of a section `t` over `U` is the locally constant function of `t` times the
restriction of `s` to `U`. -/
@[simp]
theorem locallyConstantSMulHom_hom_app_apply (U : (Opens X)ᵒᵖ)
    (t : (TopCat.locallyConstantModuleCatSheaf X k k).presheaf.obj U) :
    (F.locallyConstantSMulHom s).hom.app U t =
      (TopCat.locallyConstantModuleCatSheafObjEquiv X k k U).symm t •
        F.presheaf.map (homOfLE le_top).op s := by
  simp [locallyConstantSMulHom, locallyConstantSMulₗ]

/-- The image of the section of a locally constant function `f` on `U` is `f • s|_U`. -/
theorem locallyConstantSMulHom_hom_app_objEquiv (U : (Opens X)ᵒᵖ)
    (f : LocallyConstant U.unop k) :
    (F.locallyConstantSMulHom s).hom.app U
        (TopCat.locallyConstantModuleCatSheafObjEquiv X k k U f) =
      f • F.presheaf.map (homOfLE le_top).op s := by
  rw [locallyConstantSMulHom_hom_app_apply, LinearEquiv.symm_apply_apply]

/-- The germ at `x` of the image of a section `t` over `U` is the value at `x` of the locally
constant function of `t`, times `sₓ`. -/
theorem germ_locallyConstantSMulHom_hom_app_apply (U : Opens X)
    (t : (TopCat.locallyConstantModuleCatSheaf X k k).presheaf.obj (op U)) (x : X) (hx : x ∈ U) :
    F.presheaf.germ U x hx ((F.locallyConstantSMulHom s).hom.app (op U) t) =
      (TopCat.locallyConstantModuleCatSheafObjEquiv X k k (op U)).symm t ⟨x, hx⟩ •
        F.presheaf.germ ⊤ x _root_.trivial s := by
  rw [locallyConstantSMulHom_hom_app_apply]
  exact germ_locallyConstantSMulₗ F s U _ x hx

/-- The germ at `x` of the image of a locally constant function `f` is `f x • sₓ`. -/
theorem germ_locallyConstantSMulHom_hom_app_objEquiv (U : Opens X) (f : LocallyConstant U k)
    (x : X) (hx : x ∈ U) :
    F.presheaf.germ U x hx ((F.locallyConstantSMulHom s).hom.app (op U)
        (TopCat.locallyConstantModuleCatSheafObjEquiv X k k (op U) f)) =
      f ⟨x, hx⟩ • F.presheaf.germ ⊤ x _root_.trivial s := by
  rw [germ_locallyConstantSMulHom_hom_app_apply, LinearEquiv.symm_apply_apply]

variable {F s}

/-- If a global section `s` freely generates every stalk, then `f ↦ f • s|_U` is a bijection from
the locally constant functions on `U` onto the sections over `U`. -/
theorem bijective_locallyConstantSMulHom_hom_app
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s)
    (U : Opens X) :
    Function.Bijective ((F.locallyConstantSMulHom s).hom.app (op U)) := by
  rw [← Function.Bijective.of_comp_iff _
    (TopCat.locallyConstantModuleCatSheafObjEquiv X k k (op U)).bijective]
  refine ⟨fun f g hfg ↦ LocallyConstant.ext fun ⟨x, hx⟩ ↦ (hs x).1 ?_, fun t ↦ ?_⟩
  · have := congrArg (F.presheaf.germ U x hx) hfg
    exact (germ_locallyConstantSMulHom_hom_app_objEquiv F s U f x hx).symm.trans
      (this.trans (germ_locallyConstantSMulHom_hom_app_objEquiv F s U g x hx))
  · -- the coefficient of `t` at each point of `U`
    let e (x : X) : k ≃ F.presheaf.stalk x := Equiv.ofBijective _ (hs x)
    let c (x : U) : k := (e x).symm (F.presheaf.germ U x x.property t)
    have hc (x : U) :
        c x • F.presheaf.germ ⊤ x _root_.trivial s = F.presheaf.germ U x x.property t :=
      (e x).apply_symm_apply _
    have hlc : IsLocallyConstant c :=
      Presheaf.isLocallyConstant_of_germ_eq_smul_germ F.presheaf
        (s := F.presheaf.map (homOfLE le_top).op s) (t := t)
        (fun y hy ↦ by simpa only [Presheaf.germ_res_apply] using (hs y).1)
        fun y ↦ by rw [Presheaf.germ_res_apply]; exact (hc y).symm
    refine ⟨⟨c, hlc⟩, Presheaf.section_ext F _ _ _ fun x hx ↦ ?_⟩
    rw [Function.comp_apply, germ_locallyConstantSMulHom_hom_app_objEquiv]
    exact hc ⟨x, hx⟩

/-- If a global section `s` of a sheaf of `k`-modules freely generates every stalk, that is if
`c ↦ c • sₓ` is a bijection from `k` onto `Fₓ` for every `x`, then `f ↦ f • s|_U` is an
isomorphism from the sheaf of locally constant `k`-valued functions onto `F`. -/
theorem isIso_locallyConstantSMulHom
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s) :
    IsIso (F.locallyConstantSMulHom s) :=
  Sheaf.isIso_of_bijective_app _ fun U ↦ bijective_locallyConstantSMulHom_hom_app hs U.unop

/-- A sheaf of `k`-modules with a global section `s` that freely generates every stalk is
isomorphic to the sheaf of locally constant `k`-valued functions, by `f ↦ f • s|_U`. -/
def locallyConstantSMulIso
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s) :
    TopCat.locallyConstantModuleCatSheaf X k k ≅ F :=
  have := isIso_locallyConstantSMulHom hs
  asIso (F.locallyConstantSMulHom s)

@[simp]
theorem locallyConstantSMulIso_hom
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s) :
    (locallyConstantSMulIso hs).hom = F.locallyConstantSMulHom s :=
  (rfl)

/-- If a global section `s` freely generates every stalk, the map `f ↦ f • s|_U` as a `k`-linear
equivalence from the locally constant functions on `U` onto the sections over `U`. Its inverse
sends a section to its coefficient function. -/
def locallyConstantSMulEquiv
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s)
    (U : Opens X) : LocallyConstant U k ≃ₗ[k] F.presheaf.obj (op U) :=
  (TopCat.locallyConstantModuleCatSheafObjEquiv X k k (op U)).trans
    (((sheafToPresheaf _ _).mapIso (locallyConstantSMulIso hs)).app (op U)).toLinearEquiv

@[simp]
theorem locallyConstantSMulEquiv_apply
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s)
    (U : Opens X) (f : LocallyConstant U k) :
    locallyConstantSMulEquiv hs U f = (F.locallyConstantSMulHom s).hom.app (op U)
      (TopCat.locallyConstantModuleCatSheafObjEquiv X k k (op U) f) :=
  (rfl)

/-- The germ at `x` of a section `t` over `U` is its coefficient at `x` times `sₓ`, where the
coefficient function of `t` is its image under the inverse of `locallyConstantSMulEquiv`. -/
theorem germ_eq_locallyConstantSMulEquiv_symm_apply_smul
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s)
    (U : Opens X) (t : F.presheaf.obj (op U)) (x : X) (hx : x ∈ U) :
    F.presheaf.germ U x hx t =
      (locallyConstantSMulEquiv hs U).symm t ⟨x, hx⟩ • F.presheaf.germ ⊤ x _root_.trivial s := by
  conv_lhs => rw [← (locallyConstantSMulEquiv hs U).apply_symm_apply t]
  rw [locallyConstantSMulEquiv_apply, germ_locallyConstantSMulHom_hom_app_objEquiv]

/-- On the sections over `U`, the inverse of `locallyConstantSMulIso` is the inverse of
`locallyConstantSMulEquiv`, which sends a section to its coefficient function. -/
theorem locallyConstantSMulIso_inv_hom_app_apply
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s)
    (U : Opens X) (t : F.presheaf.obj (op U)) :
    (locallyConstantSMulIso hs).inv.hom.app (op U) t =
      TopCat.locallyConstantModuleCatSheafObjEquiv X k k (op U)
        ((locallyConstantSMulEquiv hs U).symm t) := by
  simp [locallyConstantSMulEquiv]

end TopCat.Sheaf

end
