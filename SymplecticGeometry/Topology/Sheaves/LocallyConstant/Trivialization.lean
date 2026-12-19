/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic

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
    { app U := ModuleCat.ofHom (locallyConstantSMulₗ F s U.unop)
      naturality U V i := by
        ext f
        have h : F.presheaf.map i.unop.op (F.presheaf.map (homOfLE le_top).op s) =
            F.presheaf.map (homOfLE le_top).op s := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        exact ((map_smul_locallyConstant F i.unop f _).trans (congrArg (_ • ·) h)).symm }

@[simp]
theorem locallyConstantSMulHom_hom_app_apply (U : (Opens X)ᵒᵖ)
    (f : LocallyConstant U.unop k) :
    (F.locallyConstantSMulHom s).hom.app U f = f • F.presheaf.map (homOfLE le_top).op s :=
  (rfl)

/-- The germ at `x` of the image of a locally constant function `f` is `f x • sₓ`. -/
theorem germ_locallyConstantSMulHom_hom_app_apply (U : Opens X) (f : LocallyConstant U k)
    (x : X) (hx : x ∈ U) :
    F.presheaf.germ U x hx ((F.locallyConstantSMulHom s).hom.app (op U) f) =
      f ⟨x, hx⟩ • F.presheaf.germ ⊤ x _root_.trivial s :=
  germ_locallyConstantSMulₗ F s U f x hx

variable {F s}

/-- If a global section `s` freely generates every stalk, then `f ↦ f • s|_U` is a bijection from
the locally constant functions on `U` onto the sections over `U`. -/
theorem bijective_locallyConstantSMulHom_hom_app
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s)
    (U : Opens X) :
    Function.Bijective ((F.locallyConstantSMulHom s).hom.app (op U)) := by
  refine ⟨fun f g hfg ↦ LocallyConstant.ext fun ⟨x, hx⟩ ↦ (hs x).1 ?_, fun t ↦ ?_⟩
  · have := congrArg (F.presheaf.germ U x hx) hfg
    exact (germ_locallyConstantSMulHom_hom_app_apply F s U f x hx).symm.trans
      (this.trans (germ_locallyConstantSMulHom_hom_app_apply F s U g x hx))
  · -- the coefficient of `t` at each point of `U`
    let e (x : X) : k ≃ F.presheaf.stalk x := Equiv.ofBijective _ (hs x)
    let c (x : U) : k := (e x).symm (F.presheaf.germ U x x.property t)
    have hc (x : U) :
        c x • F.presheaf.germ ⊤ x _root_.trivial s = F.presheaf.germ U x x.property t :=
      (e x).apply_symm_apply _
    have hlc : IsLocallyConstant c := by
      refine (IsLocallyConstant.iff_exists_open c).2 fun x ↦ ?_
      have h : F.presheaf.germ ⊤ x _root_.trivial (c x • s) = F.presheaf.germ U x x.property t := by
        rw [map_smul, hc]
      obtain ⟨W, hxW, iW, jW, hW⟩ := Presheaf.germ_eq F.presheaf x _root_.trivial x.property _ _ h
      refine ⟨Subtype.val ⁻¹' W, W.isOpen.preimage continuous_subtypeVal, hxW, fun y hy ↦ ?_⟩
      refine (e y).injective ?_
      rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, hc,
        ← Presheaf.germ_res_apply F.presheaf iW y hy,
        ← Presheaf.germ_res_apply F.presheaf jW y hy, ← hW, map_smul, map_smul]
    refine ⟨⟨c, hlc⟩, Presheaf.section_ext F _ _ _ fun x hx ↦ ?_⟩
    rw [germ_locallyConstantSMulHom_hom_app_apply]
    exact hc ⟨x, hx⟩

/-- If a global section `s` of a sheaf of `k`-modules freely generates every stalk, that is if
`c ↦ c • sₓ` is a bijection from `k` onto `Fₓ` for every `x`, then `f ↦ f • s|_U` is an
isomorphism from the sheaf of locally constant `k`-valued functions onto `F`. -/
theorem isIso_locallyConstantSMulHom
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s) :
    IsIso (F.locallyConstantSMulHom s) := by
  have (U : (Opens X)ᵒᵖ) : IsIso ((F.locallyConstantSMulHom s).hom.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_locallyConstantSMulHom_hom_app hs U.unop)
  have : IsIso ((Sheaf.forget _ X).map (F.locallyConstantSMulHom s)) :=
    NatIso.isIso_of_isIso_app (F.locallyConstantSMulHom s).hom
  exact isIso_of_fully_faithful (Sheaf.forget _ X) _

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
  LinearEquiv.ofBijective ((F.locallyConstantSMulHom s).hom.app (op U)).hom
    (bijective_locallyConstantSMulHom_hom_app hs U)

@[simp]
theorem locallyConstantSMulEquiv_apply
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s)
    (U : Opens X) (f : LocallyConstant U k) :
    locallyConstantSMulEquiv hs U f = (F.locallyConstantSMulHom s).hom.app (op U) f :=
  (rfl)

/-- The germ at `x` of a section `t` over `U` is its coefficient at `x` times `sₓ`, where the
coefficient function of `t` is its image under the inverse of `locallyConstantSMulEquiv`. -/
theorem germ_eq_locallyConstantSMulEquiv_symm_apply_smul
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s)
    (U : Opens X) (t : F.presheaf.obj (op U)) (x : X) (hx : x ∈ U) :
    F.presheaf.germ U x hx t =
      (locallyConstantSMulEquiv hs U).symm t ⟨x, hx⟩ • F.presheaf.germ ⊤ x _root_.trivial s := by
  conv_lhs => rw [← (locallyConstantSMulEquiv hs U).apply_symm_apply t]
  rw [locallyConstantSMulEquiv_apply, germ_locallyConstantSMulHom_hom_app_apply]

/-- On the sections over `U`, the inverse of `locallyConstantSMulIso` is the inverse of
`locallyConstantSMulEquiv`, which sends a section to its coefficient function. -/
theorem locallyConstantSMulIso_inv_hom_app_apply
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s)
    (U : Opens X) (t : F.presheaf.obj (op U)) :
    (locallyConstantSMulIso hs).inv.hom.app (op U) t = (locallyConstantSMulEquiv hs U).symm t := by
  refine (locallyConstantSMulEquiv hs U).injective ?_
  rw [LinearEquiv.apply_symm_apply]
  -- The sections of `locallyConstantModuleCatSheaf` are `LocallyConstant U k` only up to
  -- unfolding, so `rw` cannot reach the composite; `exact` unfolds it.
  exact congrArg (fun φ : F ⟶ F ↦ φ.hom.app (op U) t) (locallyConstantSMulIso hs).inv_hom_id

end TopCat.Sheaf

end
