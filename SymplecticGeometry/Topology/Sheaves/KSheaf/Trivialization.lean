/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Trivialization
public import TauCeti.Topology.Sheaves.KSheaf.Equivalence
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Stalks
import SymplecticGeometry.GroupTheory.GroupAction.Hom

/-!
# Trivializing the sheaf of a K-sheaf by a constant section

A morphism `σ` from the constant K-presheaf with value `Z` to a K-presheaf `F` is a compatible
family of morphisms `Z ⟶ F(K)`, one for each compact set `K`. Since the value of `F.toPresheaf`
on an open set `U` is the limit of the values of `F` on the compact subsets of `U`, such a family
gives a morphism `Z ⟶ F.toPresheaf(U)`, `TopCat.KPresheaf.toPresheafLiftConst`, whose component
on each compact `K ⊆ U` is `σ_K`.

For a K-sheaf `F` of `k`-modules on a locally compact Hausdorff space and `σ` from the constant
K-presheaf with value `k`, the image of `1` is a global section of the sheaf attached to `F` by
Tau Ceti's equivalence `TopCat.sheafEquivKSheaf`. Its germ at `x` is `σ_{x}(1)` under the
identification of the stalk with `F({x})` (`TopCat.KSheaf.sheafStalkIso`). So if every `σ_{x}` is
an isomorphism, the section freely generates every stalk, and the sheaf is isomorphic to the sheaf
of locally constant `k`-valued functions (`TopCat.Sheaf.locallyConstantSMulIso`). This is
`TopCat.KSheaf.locallyConstantSMulIso`.

## Main definitions

* `TopCat.KPresheaf.toPresheafLiftConst F U σ`: the section of `F.toPresheaf` over `U` given by a
  morphism `σ` from a constant K-presheaf.
* `TopCat.KSheaf.locallyConstantSMulIso hσ`: the isomorphism between the sheaf of locally constant
  `k`-valued functions and the sheaf of `F`, when `σ` is an isomorphism at every point.

## Main results

* `TopCat.KSheaf.stalkIso_hom_smul_germ_toPresheafLiftConst`: under `stalkIso`, the germ at `x` of
  `c` times the global section that `σ` gives is `σ_{x}(c)`.
* `TopCat.KSheaf.locallyConstantSMulIso_stalk`: on the stalks at `x`, read as `k` and as `F({x})`,
  `locallyConstantSMulIso hσ` is `σ_{x}`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Definition A.1.6 and Lemma A.1.8.
-/

public section

noncomputable section

universe v w u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.KPresheaf

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} [HasLimitsOfSize.{w, w} C]

/-- A morphism `σ` from the constant K-presheaf with value `Z` to `F` gives a morphism from `Z` to
the sections of `F.toPresheaf` over any open `U`, whose component on a compact `K ⊆ U` is
`σ_K`. -/
def toPresheafLiftConst (F : KPresheaf C X) (U : Opens X) {Z : C}
    (σ : (Functor.const (Compacts X)ᵒᵖ).obj Z ⟶ F) : Z ⟶ F.toPresheaf.obj (op U) :=
  (F.isLimitKRestrictCone U).lift
    { pt := Z
      π :=
        { app K := σ.app (op K.unop.val)
          naturality _ _ _ := σ.naturality _ } }

/-- The component on a compact `K ⊆ U` of `toPresheafLiftConst F U σ` is `σ_K`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem toPresheafLiftConst_kRestrict (F : KPresheaf C X) (U : Opens X) {Z : C}
    (σ : (Functor.const (Compacts X)ᵒᵖ).obj Z ⟶ F) (K : Compacts X) (h : (K : Set X) ⊆ U) :
    F.toPresheafLiftConst U σ ≫ F.kRestrict U K h = σ.app (op K) :=
  by rw [toPresheafLiftConst]; exact (F.isLimitKRestrictCone U).fac _ (op ⟨K, h⟩)

/-- For opens `V ⊆ U`, restricting `toPresheafLiftConst F U σ` to `V` gives
`toPresheafLiftConst F V σ`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem toPresheaf_map_toPresheafLiftConst (F : KPresheaf C X) {U V : Opens X} (i : V ⟶ U)
    {Z : C} (σ : (Functor.const (Compacts X)ᵒᵖ).obj Z ⟶ F) :
    F.toPresheafLiftConst U σ ≫ F.toPresheafMap i = F.toPresheafLiftConst V σ :=
  F.toPresheaf_hom_ext fun K hK => by simp [Category.assoc]

end TopCat.KPresheaf

namespace TopCat.KSheaf

variable {X : TopCat.{u}} [T2Space X] [LocallyCompactSpace X] {k : Type u} [Ring k]
  {F : KSheaf (ModuleCat.{u} k) X}
  {σ : (Functor.const (Compacts X)ᵒᵖ).obj (ModuleCat.of k k) ⟶ F.obj}

/-- Read in `F({x})` through `TopCat.KSheaf.stalkIso`, the germ at `x` of `c • s` is `σ_{x}(c)`,
where `s` is the global section of `F.obj.toPresheaf` that `σ` gives. -/
theorem stalkIso_hom_smul_germ_toPresheafLiftConst (x : X) (c : k) :
    (stalkIso F x).hom (c • F.obj.toPresheaf.germ ⊤ x (Opens.mem_top x)
      (F.obj.toPresheafLiftConst ⊤ σ (1 : k))) = σ.app (op {x}) c := by
  rw [map_smul, germ_stalkIso_hom_apply, KPresheaf.toPresheafLiftConst_kRestrict_apply,
    ← map_smul, smul_eq_mul, mul_one]

/-- If a morphism `σ` from the constant K-presheaf with value `k` to a K-sheaf `F` of `k`-modules
is an isomorphism `k ≅ F({x})` at every point `x`, the global section of the sheaf of `F` that
`σ` gives freely generates every stalk: `c ↦ c • sₓ` is a bijection from `k` onto the stalk. -/
theorem bijective_smul_germ_toPresheafLiftConst (hσ : ∀ x : X, IsIso (σ.app (op {x})))
    (x : X) :
    Function.Bijective fun c : k ↦
      c • ((sheafEquivKSheaf (ModuleCat.{u} k) X).inverse.obj F).presheaf.germ ⊤ x (Opens.mem_top x)
        (F.obj.toPresheafLiftConst ⊤ σ (1 : k)) := by
  refine ((ConcreteCategory.bijective_of_isIso (stalkIso F x).hom).bijective_smul_map_iff _).1 ?_
  have hb := ConcreteCategory.bijective_of_isIso (σ.app (op {x}))
  simp only [← funext (stalkIso_hom_smul_germ_toPresheafLiftConst (σ := σ) x), map_smul] at hb
  exact hb

/-- **A K-sheaf with a constant section that is an isomorphism at every point is constant.** If a
morphism `σ` from the constant K-presheaf with value `k` to a K-sheaf `F` of `k`-modules on a
locally compact Hausdorff space is an isomorphism `k ≅ F({x})` at every point `x`, the sheaf of
`F` is isomorphic to the sheaf of locally constant `k`-valued functions. The isomorphism sends a
locally constant `f` on `U` to `f • s|_U`, where `s` is the global section that `σ` gives. -/
def locallyConstantSMulIso (hσ : ∀ x : X, IsIso (σ.app (op {x}))) :
    locallyConstantModuleCatSheaf X k k ≅ (sheafEquivKSheaf (ModuleCat.{u} k) X).inverse.obj F :=
  Sheaf.locallyConstantSMulIso (bijective_smul_germ_toPresheafLiftConst hσ)

/-- The isomorphism `locallyConstantSMulIso` is `TopCat.Sheaf.locallyConstantSMulIso` for the
global section that `σ` gives. -/
theorem locallyConstantSMulIso_def (hσ : ∀ x : X, IsIso (σ.app (op {x}))) :
    locallyConstantSMulIso hσ =
      Sheaf.locallyConstantSMulIso (bijective_smul_germ_toPresheafLiftConst hσ) :=
  (rfl)

/-- On the stalks at `x`, read as `k` through evaluation at `x` on the side of the locally
constant functions and as `F({x})` through `TopCat.KSheaf.sheafStalkIso`, the isomorphism
`locallyConstantSMulIso hσ` is the component `σ_{x} : k ⟶ F({x})`. -/
@[reassoc]
theorem locallyConstantSMulIso_stalk (hσ : ∀ x : X, IsIso (σ.app (op {x}))) (x : X) :
    (locallyConstantModuleCatSheafStalkEquiv X k k x).toModuleIso.inv ≫
        (Presheaf.stalkFunctor (ModuleCat.{u} k) x).map (locallyConstantSMulIso hσ).hom.hom ≫
        (sheafStalkIso F x).hom =
      σ.app (op {x}) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  -- `change`: the composite applied to `c`, with the inverse of the stalk equivalence unfolded
  change (sheafStalkIso F x).hom ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
      (locallyConstantSMulIso hσ).hom.hom
        ((locallyConstantModuleCatSheafStalkEquiv X k k x).symm c)) = σ.app (op {x}) c
  rw [locallyConstantModuleCatSheafStalkEquiv_symm_apply, Presheaf.stalkFunctor_map_germ_apply,
    locallyConstantSMulIso_def]
  -- `erw`: the sheaf of `F` has the presheaf `F.obj.toPresheaf` only up to unfolding
  -- `sheafEquivKSheaf`, so the lemmas about either do not match the other syntactically
  erw [Sheaf.locallyConstantSMulIso_hom, Sheaf.germ_locallyConstantSMulHom_hom_app_objEquiv]
  rw [LocallyConstant.coe_const, Function.const_apply, sheafStalkIso_eq_stalkIso]
  -- `exact`: the goal takes the germ in the sheaf of `F` and the lemma in `F.obj.toPresheaf`,
  -- the same presheaf up to unfolding `sheafEquivKSheaf`
  exact stalkIso_hom_smul_germ_toPresheafLiftConst x c

end TopCat.KSheaf
