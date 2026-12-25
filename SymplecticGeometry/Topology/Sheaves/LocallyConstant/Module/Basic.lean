/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.LocalPredicate
import TauCeti.Topology.Sheaves.LocallyConstant.Basic

/-!
# The sheaf of locally constant module-valued functions

For a ring `k`, a `k`-module `M` and a topological space `X`, the locally constant `M`-valued
functions on the open subsets of `X` form a sheaf of `k`-modules, with restriction of functions as
its restriction maps. A `k`-linear map `M →ₗ[k] N` acts on it by composition, which makes it a
functor from `k`-modules to sheaves of `k`-modules on `X`.

Tau Ceti has the same sheaf for values in a ring, as a sheaf of rings
(`TopCat.locallyConstantRingCatSheaf`) and of abelian groups
(`TopCat.locallyConstantAddCommGrpSheaf`). Here the values lie in a module, and the sheaf condition
comes from Tau Ceti's local predicate of local constancy,
`TopCat.isLocallyConstantLocalPredicate`.

## Main definitions

* `TopCat.locallyConstantModuleCatPresheaf X k M`: the presheaf `U ↦ LocallyConstant U M`.
* `TopCat.locallyConstantModuleCatSheaf X k M`: the same presheaf, as a sheaf of `k`-modules.
* `TopCat.locallyConstantModuleCatPresheafObjEquiv X k M U` and
  `TopCat.locallyConstantModuleCatSheafObjEquiv X k M U`: the sections over `U` of the presheaf and
  of the sheaf are the locally constant functions on `U`, as `k`-linear equivalences. Statements
  about sections go through them, with `simp` lemmas for restriction and for
  `TopCat.locallyConstantModuleCatSheafMap`, rather than through the definition of the presheaf.
* `TopCat.locallyConstantModuleCatSheafMap X f`: the morphism of sheaves given by a linear map `f`,
  and `TopCat.locallyConstantModuleCatSheafFunctor X k`, the functor on `ModuleCat k`.

## Main results

* `TopCat.isSheaf_locallyConstantModuleCatPresheaf`: locally constant functions glue.

## Implementation notes

In the `simp` lemmas whose left-hand side applies a morphism to the section
`locallyConstantModuleCatPresheafObjEquiv X k M U f` (or its sheaf version), that section is
marked `no_index`. Its coercion to a function carries the type `LocallyConstant U.unop M`, and at a
section over `op V` simp reduces `(op V).unop` to `V` inside that type before it looks the lemma
up, so a key that indexed the section would never match there. The morphism alone still indexes
the lemma, and the lemma then fires over `U` and over `op V` alike.

The `simp` lemmas whose left-hand side applies the inverse
`(locallyConstantModuleCatPresheafObjEquiv X k M U).symm` (or its sheaf version) to a section meet
the same problem in the coercion itself: its type, and the implicit types of `LinearEquiv.symm`,
contain `LocallyConstant U.unop M`. These lemmas therefore write the coercion as
`DFunLike.coe (F := no_index _) (no_index e.symm)`, so that it is indexed by `DFunLike.coe` and by
the section it is applied to, and fires over `U` and over `op V` alike.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u v w

namespace TopCat

variable (X : TopCat.{v}) (k : Type u) [Ring k] (M : Type w) [AddCommGroup M] [Module k M]

/-- The presheaf of `k`-modules of locally constant `M`-valued functions on `X`: its sections over
an open `U` are `LocallyConstant U M`, and its maps restrict functions. -/
@[expose] def locallyConstantModuleCatPresheaf : X.Presheaf (ModuleCat.{max v w} k) where
  obj U := ModuleCat.of k (LocallyConstant U.unop M)
  map i := ModuleCat.ofHom
    (LocallyConstant.comapₗ k (ContinuousMap.inclusion i.unop.le))

/-- The sections of `locallyConstantModuleCatPresheaf X k M` over `U` are the locally constant
`M`-valued functions on `U`, as a `k`-linear equivalence. -/
def locallyConstantModuleCatPresheafObjEquiv (U : (Opens X)ᵒᵖ) :
    LocallyConstant U.unop M ≃ₗ[k] (locallyConstantModuleCatPresheaf X k M).obj U :=
  LinearEquiv.refl k _

variable {X k M}

/-- Restricting the section given by a locally constant function `f` gives the section of the
restriction of `f`. -/
@[simp]
theorem locallyConstantModuleCatPresheaf_map_objEquiv {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : LocallyConstant U.unop M) :
    (locallyConstantModuleCatPresheaf X k M).map i
        (no_index (locallyConstantModuleCatPresheafObjEquiv X k M U f)) =
      locallyConstantModuleCatPresheafObjEquiv X k M V
        (f.comap (ContinuousMap.inclusion i.unop.le)) :=
  (rfl)

/-- The function of the restriction of a section `t` is the restriction of the function of `t`. -/
@[simp]
theorem locallyConstantModuleCatPresheafObjEquiv_symm_map {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (t : (locallyConstantModuleCatPresheaf X k M).obj U) :
    DFunLike.coe (F := no_index _)
        (no_index (locallyConstantModuleCatPresheafObjEquiv X k M V).symm)
        ((locallyConstantModuleCatPresheaf X k M).map i t) =
      ((locallyConstantModuleCatPresheafObjEquiv X k M U).symm t).comap
        (ContinuousMap.inclusion i.unop.le) :=
  (rfl)

variable (X k M)

/-- Locally constant functions glue: the presheaf of `k`-modules of locally constant `M`-valued
functions is a sheaf. -/
theorem isSheaf_locallyConstantModuleCatPresheaf :
    (locallyConstantModuleCatPresheaf X k M).IsSheaf :=
  have : Limits.HasLimitsOfSize.{v, v} (ModuleCat.{max v w} k) :=
    ModuleCat.hasLimitsOfSize.{v, v, max v w, u}
  -- Local constancy of `M`-valued functions, as a local predicate.
  have hP {U : Opens X} (f : U → M) :
      (isLocallyConstantLocalPredicate (T := fun _ : X ↦ M) fun _ m ↦ m).pred f ↔
        IsLocallyConstant f :=
    isLocallyConstantLocalPredicate_pred (T := fun _ : X ↦ M) (fun _ m ↦ m) f
  (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp (P := locallyConstantModuleCatPresheaf X k M) _
      (forget (ModuleCat.{max v w} k))).mpr <|
    Presheaf.isSheaf_of_iso
      (NatIso.ofComponents
        (F := subpresheafToTypes
          (isLocallyConstantLocalPredicate (T := fun _ : X ↦ M) fun _ m ↦ m).toPrelocalPredicate)
        (G := locallyConstantModuleCatPresheaf X k M ⋙ forget _)
        (fun U ↦ Equiv.toIso
          { toFun f := (⟨f.val, (hP f.val).mp f.property⟩ : LocallyConstant U.unop M)
            invFun (f : LocallyConstant U.unop M) := ⟨⇑f, (hP f).mpr f.isLocallyConstant⟩
            left_inv _ := rfl
            right_inv _ := rfl })
        fun _ ↦ rfl)
      (subpresheafToTypes.isSheaf _)

/-- The sheaf of `k`-modules of locally constant `M`-valued functions on `X`: its sections over an
open `U` are `LocallyConstant U M`, and its maps restrict functions. -/
@[expose] def locallyConstantModuleCatSheaf : X.Sheaf (ModuleCat.{max v w} k) :=
  ⟨locallyConstantModuleCatPresheaf X k M, isSheaf_locallyConstantModuleCatPresheaf X k M⟩

/-- The presheaf underlying the sheaf of locally constant functions. This is not a `simp` lemma: it
would rewrite the types of the sections in the statements about the sheaf. -/
theorem locallyConstantModuleCatSheaf_presheaf :
    (locallyConstantModuleCatSheaf X k M).presheaf = locallyConstantModuleCatPresheaf X k M :=
  rfl

/-- The sections of `locallyConstantModuleCatSheaf X k M` over `U` are the locally constant
`M`-valued functions on `U`, as a `k`-linear equivalence. -/
def locallyConstantModuleCatSheafObjEquiv (U : (Opens X)ᵒᵖ) :
    LocallyConstant U.unop M ≃ₗ[k] (locallyConstantModuleCatSheaf X k M).presheaf.obj U :=
  locallyConstantModuleCatPresheafObjEquiv X k M U

variable {X k M} in
/-- Restricting the section given by a locally constant function `f` gives the section of the
restriction of `f`. -/
@[simp]
theorem locallyConstantModuleCatSheaf_map_objEquiv {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : LocallyConstant U.unop M) :
    (locallyConstantModuleCatSheaf X k M).presheaf.map i
        (no_index (locallyConstantModuleCatSheafObjEquiv X k M U f)) =
      locallyConstantModuleCatSheafObjEquiv X k M V
        (f.comap (ContinuousMap.inclusion i.unop.le)) :=
  (rfl)

variable {X k M} in
/-- The function of the restriction of a section `t` is the restriction of the function of `t`. -/
@[simp]
theorem locallyConstantModuleCatSheafObjEquiv_symm_map {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (t : (locallyConstantModuleCatSheaf X k M).presheaf.obj U) :
    DFunLike.coe (F := no_index _)
        (no_index (locallyConstantModuleCatSheafObjEquiv X k M V).symm)
        ((locallyConstantModuleCatSheaf X k M).presheaf.map i t) =
      ((locallyConstantModuleCatSheafObjEquiv X k M U).symm t).comap
        (ContinuousMap.inclusion i.unop.le) :=
  (rfl)

variable {k M} {N P : Type w} [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]

/-- Composition with a linear map `f : M →ₗ[k] N`, as a morphism from the sheaf of locally
constant `M`-valued functions to the sheaf of locally constant `N`-valued functions. -/
def locallyConstantModuleCatSheafMap (f : M →ₗ[k] N) :
    locallyConstantModuleCatSheaf X k M ⟶ locallyConstantModuleCatSheaf X k N where
  hom :=
    { app _ := ModuleCat.ofHom (LocallyConstant.mapₗ k f)
      naturality _ _ _ := rfl }

/-- The morphism given by `f` sends the section of a locally constant function `g` to the section
of `f ∘ g`. -/
@[simp]
theorem locallyConstantModuleCatSheafMap_hom_app_objEquiv (f : M →ₗ[k] N) (U : (Opens X)ᵒᵖ)
    (g : LocallyConstant U.unop M) :
    (locallyConstantModuleCatSheafMap X f).hom.app U
        (no_index (locallyConstantModuleCatSheafObjEquiv X k M U g)) =
      locallyConstantModuleCatSheafObjEquiv X k N U (g.map f) :=
  (rfl)

/-- The function of the image of a section `t` under the morphism given by `f` is `f` composed
with the function of `t`. -/
@[simp]
theorem locallyConstantModuleCatSheafObjEquiv_symm_hom_app (f : M →ₗ[k] N) (U : (Opens X)ᵒᵖ)
    (t : (locallyConstantModuleCatSheaf X k M).presheaf.obj U) :
    DFunLike.coe (F := no_index _)
        (no_index (locallyConstantModuleCatSheafObjEquiv X k N U).symm)
        ((locallyConstantModuleCatSheafMap X f).hom.app U t) =
      ((locallyConstantModuleCatSheafObjEquiv X k M U).symm t).map f :=
  (rfl)

@[simp]
theorem locallyConstantModuleCatSheafMap_id :
    locallyConstantModuleCatSheafMap X (LinearMap.id : M →ₗ[k] M) = 𝟙 _ :=
  (rfl)

@[simp]
theorem locallyConstantModuleCatSheafMap_comp (f : M →ₗ[k] N) (g : N →ₗ[k] P) :
    locallyConstantModuleCatSheafMap X (g ∘ₗ f) =
      locallyConstantModuleCatSheafMap X f ≫ locallyConstantModuleCatSheafMap X g :=
  (rfl)

variable (k) in
/-- The sheaf of locally constant module-valued functions, as a functor from `k`-modules to sheaves
of `k`-modules on `X`. -/
@[expose] def locallyConstantModuleCatSheafFunctor :
    ModuleCat.{w} k ⥤ X.Sheaf (ModuleCat.{max v w} k) where
  obj M := locallyConstantModuleCatSheaf X k M
  map f := locallyConstantModuleCatSheafMap X f.hom
  map_id _ := locallyConstantModuleCatSheafMap_id X
  map_comp f g := locallyConstantModuleCatSheafMap_comp X f.hom g.hom

@[simp]
theorem locallyConstantModuleCatSheafFunctor_obj (M : ModuleCat.{w} k) :
    (locallyConstantModuleCatSheafFunctor X k).obj M = locallyConstantModuleCatSheaf X k M :=
  (rfl)

-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `F.map f ≫ 𝟙 _ = F.map f` and on `F.map e.hom ≫ F.map e.inv = 𝟙 _`, for
-- `F = locallyConstantModuleCatSheafFunctor X k`,
-- which it proves while this lemma is untagged.
-- Stated in the type of the right side, which is that of the left side only up to unfolding, so
-- that `simp only` with this lemma proves its statement. A goal stated in the type of the left
-- side is left at `b = b` after the rewrite, since `simp` closes that only in the type of `b`;
-- `rw` closes it.
theorem locallyConstantModuleCatSheafFunctor_map {M N : ModuleCat.{w} k} (f : M ⟶ N) :
    Eq (α := locallyConstantModuleCatSheaf X k M ⟶ locallyConstantModuleCatSheaf X k N)
      ((locallyConstantModuleCatSheafFunctor X k).map f)
      (locallyConstantModuleCatSheafMap X f.hom) :=
  rfl

end TopCat

end
