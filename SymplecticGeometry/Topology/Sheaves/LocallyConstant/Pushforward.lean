/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import SymplecticGeometry.Topology.Algebra.Module.HalfSpace
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sheaves.Functors
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Basic
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Stalks
import Mathlib.Algebra.Category.ModuleCat.Basic
import SymplecticGeometry.Topology.LocallyConstant.DenseExtend
import SymplecticGeometry.CategoryTheory.Sites.Sheaf

/-!
# Pushforwards of sheaves of locally constant functions

For a continuous map `f : X ⟶ Y`, composition with `f` sends a locally constant function on an
open `U ⊆ Y` to one on `f⁻¹(U)`. This is a morphism from the sheaf of `k`-modules of locally
constant `M`-valued functions on `Y` to the pushforward along `f` of the same sheaf on `X`,
`TopCat.Hom.locallyConstantModuleCatComap`.

It is an isomorphism when `f` is inducing and has dense range and every point of `Y` has
arbitrarily small neighbourhoods whose traces on the range of `f` are preconnected: then every
locally constant function on `f⁻¹(U)` extends uniquely to `U`. The case in view is the inclusion of
an open set `W ⊆ Y` near whose every point `Y` looks like a closed half-space near its boundary,
with `W` the open half-space: there the pushforward of the constant sheaf of `W` is the constant
sheaf of `Y`.

The morphism is the module version of Tau Ceti's `TopCat.Hom.locallyConstantAddCommGrpComap`,
which is for abelian groups of locally constant ring-valued functions.

## Main definitions

* `TopCat.Hom.locallyConstantModuleCatComap k M f`: composition with `f`, from the sheaf of locally
  constant functions on `Y` to the pushforward of that on `X`.

## Main results

* `TopCat.Hom.stalkFunctor_map_locallyConstantModuleCatComap_comp_stalkPushforward`: on stalks,
  read as `M` by evaluation at `f x` and at `x`, the morphism at `f x` followed by Mathlib's
  comparison map `TopCat.Presheaf.stalkPushforward` is the identity of `M`.
* `TopCat.Hom.isIso_locallyConstantModuleCatComap`: the morphism is an isomorphism for an
  inducing map with dense range whose range has arbitrarily small preconnected traces.
* `TopCat.isIso_locallyConstantModuleCatComap_halfSpace`: the case of the open half-space
  `{x | 0 < f x}` inside the closed half-space `{x | 0 ≤ f x}`.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u v w

namespace TopCat

variable (k : Type u) [Ring k] (M : Type w) [AddCommGroup M] [Module k M] {X Y : TopCat.{v}}
  (f : X ⟶ Y)

/-- Composition with a continuous map `f : X ⟶ Y`, as the morphism from the sheaf of `k`-modules of
locally constant `M`-valued functions on `Y` to its pushforward along `f` from `X`: a locally
constant function `g` on an open `U ⊆ Y` goes to `g ∘ f` on `f⁻¹(U)`. -/
def Hom.locallyConstantModuleCatComap :
    locallyConstantModuleCatSheaf Y k M ⟶
      (Sheaf.pushforward (ModuleCat.{max v w} k) f).obj (locallyConstantModuleCatSheaf X k M) where
  hom :=
    { app U := ConcreteCategory.ofHom
        ((locallyConstantModuleCatSheafObjEquiv X k M
            (op ((Opens.map f).obj U.unop))).toLinearMap ∘ₗ
          LocallyConstant.comapₗ k (f.hom.restrictPreimage U.unop) ∘ₗ
            (locallyConstantModuleCatSheafObjEquiv Y k M U).symm.toLinearMap)
      naturality U V i := by
        ext t
        obtain ⟨g, rfl⟩ := (locallyConstantModuleCatSheafObjEquiv Y k M U).surjective t
        -- The sections of the pushforward over `V` are those of the sheaf on `X` over `f⁻¹(V)`,
        -- but `simp` does not see through the pushforward in the implicit arguments of
        -- composition; restate the goal on the sheaf on `X`.
        change locallyConstantModuleCatSheafObjEquiv X k M (op ((Opens.map f).obj V.unop))
            (LocallyConstant.comap (f.hom.restrictPreimage V.unop)
              ((locallyConstantModuleCatSheafObjEquiv Y k M V).symm
                ((locallyConstantModuleCatSheaf Y k M).presheaf.map i
                  (locallyConstantModuleCatSheafObjEquiv Y k M U g)))) =
          (locallyConstantModuleCatSheaf X k M).presheaf.map ((Opens.map f).map i.unop).op
            (locallyConstantModuleCatSheafObjEquiv X k M (op ((Opens.map f).obj U.unop))
              (LocallyConstant.comap (f.hom.restrictPreimage U.unop)
                ((locallyConstantModuleCatSheafObjEquiv Y k M U).symm
                  (locallyConstantModuleCatSheafObjEquiv Y k M U g))))
        rw [locallyConstantModuleCatSheaf_map_objEquiv, locallyConstantModuleCatSheaf_map_objEquiv,
          LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        rfl }

/-- The component of `f.locallyConstantModuleCatComap k M` at `U` sends the section of a locally
constant function `g` on `U` to the section of `g` composed with the restriction of `f` to
`f⁻¹(U) ⟶ U`. -/
-- A pre-simp lemma: `simp` rewrites the sections of the pushforward in the implicit arguments of
-- the left-hand side to sections over `f⁻¹(U)`, after which an ordinary `simp` lemma no longer
-- matches.
-- Stated in the type of the right side, which is that of the left side only up to unfolding, so
-- that `simp only` with this lemma proves its statement. On a goal stated in the type of the left
-- side, `simp only` with this lemma alone stops at `b = b`, while plain `simp` and `rw` close it:
-- `simp` first rewrites the pushforward in the implicit arguments, so that the types agree.
@[simp↓]
theorem Hom.locallyConstantModuleCatComap_hom_app_objEquiv (U : (Opens Y)ᵒᵖ)
    (g : LocallyConstant U.unop M) :
    Eq (α := (locallyConstantModuleCatSheaf X k M).presheaf.obj (op ((Opens.map f).obj U.unop)))
      ((f.locallyConstantModuleCatComap k M).hom.app U
        (locallyConstantModuleCatSheafObjEquiv Y k M U g))
      (locallyConstantModuleCatSheafObjEquiv X k M (op ((Opens.map f).obj U.unop))
        (g.comap (f.hom.restrictPreimage U.unop))) := by
  -- The component is, by definition, the composite of the inverse of the equivalence on `Y`,
  -- composition with `f`, and the equivalence on `X`.
  change locallyConstantModuleCatSheafObjEquiv X k M (op ((Opens.map f).obj U.unop))
      (((locallyConstantModuleCatSheafObjEquiv Y k M U).symm
        (locallyConstantModuleCatSheafObjEquiv Y k M U g)).comap
          (f.hom.restrictPreimage U.unop)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The function of the image of a section `t` under `f.locallyConstantModuleCatComap k M` is the
function of `t` composed with the restriction of `f` to `f⁻¹(U) ⟶ U`. -/
-- A pre-simp lemma, as `Hom.locallyConstantModuleCatComap_hom_app_objEquiv` is. The domain of the
-- restriction of `f` is `(Opens.map f).obj U` with its topology as an open of `X`, so that both
-- sides have the same type up to reducible unfolding: otherwise `simp` rewrites the left-hand side
-- of a goal of this form and then cannot close it by `rfl`. `by exact` delays the elaboration of
-- the restriction, whose own type `C(f⁻¹(U), U)` would otherwise fix the domain and its topology as
-- those of the preimage.
@[simp↓]
theorem Hom.locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app
    (U : (Opens Y)ᵒᵖ) (t : (locallyConstantModuleCatSheaf Y k M).presheaf.obj U) :
    (locallyConstantModuleCatSheafObjEquiv X k M (op ((Opens.map f).obj U.unop))).symm
        ((f.locallyConstantModuleCatComap k M).hom.app U t) =
      ((locallyConstantModuleCatSheafObjEquiv Y k M U).symm t).comap
        (X := (Opens.map f).obj U.unop) (by exact f.hom.restrictPreimage U.unop) := by
  obtain ⟨g, rfl⟩ := (locallyConstantModuleCatSheafObjEquiv Y k M U).surjective t
  rw [locallyConstantModuleCatComap_hom_app_objEquiv, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- The function of the image of a section `t` over an open `V ⊆ Y` under
`f.locallyConstantModuleCatComap k M` is the function of `t` composed with the restriction of `f`
to `f⁻¹(V) ⟶ V`; the open of `Y` is written `op V`. -/
-- The form of the open that `simp` produces from the pushforward over `op V`, as for
-- `Hom.locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app_op_apply`.
@[simp↓]
theorem Hom.locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app_op
    (V : Opens Y) (t : (locallyConstantModuleCatSheaf Y k M).presheaf.obj (op V)) :
    (locallyConstantModuleCatSheafObjEquiv X k M (op ((Opens.map f).obj V))).symm
        ((f.locallyConstantModuleCatComap k M).hom.app (op V) t) =
      ((locallyConstantModuleCatSheafObjEquiv Y k M (op V)).symm t).comap
        (X := (Opens.map f).obj V) (by exact f.hom.restrictPreimage V) :=
  locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app k M f (op V) t

/-- The function of the image of a section `t` under `f.locallyConstantModuleCatComap k M` takes
the value at `x` that the function of `t` takes at `f x`. -/
-- A pre-simp lemma, so that `simp` uses it before
-- `Hom.locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app`: the
-- restriction of `f` in the right-hand side of that lemma has the type `C(f⁻¹(U), U)` only up to
-- unfolding `Opens.map`, so `LocallyConstant.coe_comap_apply` does not evaluate it at a point.
@[simp↓]
theorem Hom.locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app_apply
    (U : (Opens Y)ᵒᵖ) (t : (locallyConstantModuleCatSheaf Y k M).presheaf.obj U)
    (x : (Opens.map f).obj U.unop) :
    (locallyConstantModuleCatSheafObjEquiv X k M (op ((Opens.map f).obj U.unop))).symm
        ((f.locallyConstantModuleCatComap k M).hom.app U t) x =
      (locallyConstantModuleCatSheafObjEquiv Y k M U).symm t ⟨f x, x.property⟩ := by
  rw [locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app]
  -- `x` is a point of `f⁻¹(U)`, the domain of the restriction of `f`, once `Opens.map` is unfolded
  exact LocallyConstant.coe_comap_apply _ _ x

/-- The function of the image of a section `t` under `f.locallyConstantModuleCatComap k M` takes
the value at `x` that the function of `t` takes at `f x`; the open of `X` is written
`(Opens.map f).op.obj U`. -/
-- The open of `X` can be written in two ways that are equal by definition but not syntactically:
-- the simp lemmas of Mathlib's pushforward give `op ((Opens.map f).obj U.unop)`, the form of
-- `Hom.locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app_apply`,
-- while the equivalence written with `_` elaborates to `(Opens.map f).op.obj U`. The type of the
-- equivalence depends on the open, so `simp` cannot rewrite one form into the other there, and a
-- lemma for each form is needed.
@[simp↓]
theorem Hom.locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app_apply'
    (U : (Opens Y)ᵒᵖ) (t : (locallyConstantModuleCatSheaf Y k M).presheaf.obj U)
    (x : (Opens.map f).obj U.unop) :
    (locallyConstantModuleCatSheafObjEquiv X k M ((Opens.map f).op.obj U)).symm
        ((f.locallyConstantModuleCatComap k M).hom.app U t) x =
      (locallyConstantModuleCatSheafObjEquiv Y k M U).symm t ⟨f x, x.property⟩ :=
  locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app_apply k M f U t x

/-- The function of the image of a section `t` over an open `V ⊆ Y` under
`f.locallyConstantModuleCatComap k M` takes the value at `x` that the function of `t` takes at
`f x`; the open of `Y` is written `op V` and that of `X` is `op ((Opens.map f).obj V)`. -/
-- A third form of the open, the one that `simp` produces from the pushforward over `op V` by
-- `Opposite.unop_op`: the pattern `unop U` of the lemma for `U : (Opens Y)ᵒᵖ` does not match `V`.
@[simp↓]
theorem
    Hom.locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app_op_apply
    (V : Opens Y) (t : (locallyConstantModuleCatSheaf Y k M).presheaf.obj (op V))
    (x : (Opens.map f).obj V) :
    (locallyConstantModuleCatSheafObjEquiv X k M (op ((Opens.map f).obj V))).symm
        ((f.locallyConstantModuleCatComap k M).hom.app (op V) t) x =
      (locallyConstantModuleCatSheafObjEquiv Y k M (op V)).symm t ⟨f x, x.property⟩ :=
  locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app_apply k M f
    (op V) t x

section Stalks

variable {X' Y' : TopCat.{w}} (g : X' ⟶ Y')

/-- On stalks, `g.locallyConstantModuleCatComap k M` at `g x` followed by Mathlib's comparison map
`TopCat.Presheaf.stalkPushforward` to the stalk at `x` is evaluation at `g x` followed by the
inverse of evaluation at `x`: the germ at `g x` of a locally constant function `t` goes to the
germ at `x` of `t ∘ g`, whose value at `x` is `t (g x)`. -/
theorem Hom.stalkFunctor_map_locallyConstantModuleCatComap_comp_stalkPushforward (x : X') :
    (Presheaf.stalkFunctor (ModuleCat.{w} k) (g x)).map
          (g.locallyConstantModuleCatComap k M).hom ≫
        (locallyConstantModuleCatSheaf X' k M).presheaf.stalkPushforward _ g x =
      (locallyConstantModuleCatSheafStalkEquiv Y' k M (g x)).toModuleIso.hom ≫
        (locallyConstantModuleCatSheafStalkEquiv X' k M x).toModuleIso.inv := by
  rw [Iso.eq_comp_inv]
  refine Presheaf.stalk_hom_ext _ fun V hx ↦ ?_
  refine (whisker_eq _ (Category.assoc _ _ _)).trans <|
    (Presheaf.stalkFunctor_map_germ_assoc _ _ _ _ _).trans <|
      (whisker_eq _ (Presheaf.stalkPushforward_germ_assoc _ _ _ _ _ _ _)).trans ?_
  ext t
  refine (ConcreteCategory.comp_apply _ _ t).trans <|
    (ConcreteCategory.comp_apply _ _ _).trans <| .trans ?_ (ConcreteCategory.comp_apply _ _ t).symm
  exact (locallyConstantModuleCatSheafStalkEquiv_germ x _ hx _).trans <|
    (Hom.locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app_op_apply
      k M g V t ⟨x, hx⟩).trans (locallyConstantModuleCatSheafStalkEquiv_germ (g x) V hx t).symm

end Stalks

/-- Composition with an inducing map `f` with dense range is an isomorphism from the sheaf of
locally constant functions on `Y` to the pushforward of that on `X`, when every point of `Y` has
arbitrarily small neighbourhoods whose traces on the range of `f` are preconnected. -/
theorem Hom.isIso_locallyConstantModuleCatComap (hf : IsInducing f) (hd : DenseRange f)
    (h : ∀ y, ∀ s ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ s ∧ IsPreconnected (V ∩ Set.range f)) :
    IsIso (f.locallyConstantModuleCatComap k M) := by
  refine Sheaf.isIso_of_bijective_app _ fun U ↦ ?_
  have hc := LocallyConstant.comap_restrictPreimage_bijective_of_isPreconnected_inter_range
    (M := M) f.hom hf hd h U.unop.isOpen
  have key : ⇑(ConcreteCategory.hom ((f.locallyConstantModuleCatComap k M).hom.app U)) =
      locallyConstantModuleCatSheafObjEquiv X k M (op ((Opens.map f).obj U.unop)) ∘
        LocallyConstant.comap (f.hom.restrictPreimage U.unop) ∘
          (locallyConstantModuleCatSheafObjEquiv Y k M U).symm := by
    funext t
    exact (LinearEquiv.apply_symm_apply _ _).symm.trans <| congrArg _ <|
      locallyConstantModuleCatSheafObjEquiv_symm_locallyConstantModuleCatComap_hom_app k M f U t
  rw [key]
  exact (LinearEquiv.bijective _).comp (hc.comp (LinearEquiv.bijective _))

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : StrongDual ℝ E)

/-- For a nonzero continuous linear functional `φ`, the pushforward from the open half-space
`{x | 0 < φ x}` to the closed half-space `{x | 0 ≤ φ x}` of the sheaf of locally constant
functions is the sheaf of locally constant functions of the closed half-space, by composition with
the inclusion. -/
theorem isIso_locallyConstantModuleCatComap_halfSpace (hφ : φ ≠ 0) :
    IsIso (Hom.locallyConstantModuleCatComap k M
      (Opens.inclusion' (X := TopCat.of {x : E | 0 ≤ φ x}) φ.openHalfSpace)) := by
  refine Hom.isIso_locallyConstantModuleCatComap k M _
    (Opens.isOpenEmbedding (X := TopCat.of {x : E | 0 ≤ φ x}) φ.openHalfSpace).isInducing ?_ ?_
  · rw [DenseRange, Opens.set_range_inclusion']
    exact φ.dense_openHalfSpace hφ
  · rw [Opens.set_range_inclusion']
    exact φ.exists_isPreconnected_inter_openHalfSpace

end TopCat

end
