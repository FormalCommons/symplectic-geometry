/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Trivialization
import Mathlib.Topology.Sheaves.LocallySurjective
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# The constant sheaf of a module is the sheaf of locally constant functions

Let `X` be a topological space, `k` a ring and `M` a `k`-module. Mathlib's constant sheaf of
`k`-modules with value `M` on `X` (`CategoryTheory.constantSheaf`) is the sheafification of the
constant presheaf. This file identifies it with the sheaf
`TopCat.locallyConstantModuleCatSheaf X k M` of locally constant `M`-valued functions.

The comparison is induced by the map from the constant presheaf sending `m` to the constant
function `m` (`TopCat.constToLocallyConstantModuleCat`). This map is locally injective, since two
constants that agree at a point are equal, and locally surjective, since a locally constant
function is constant on each of its fibres, which are open and cover its domain. So it induces an
isomorphism out of the sheafification (`TopCat.constantSheafIsoLocallyConstantModuleCat`), by Tau
Ceti's `CategoryTheory.isIso_homMk_sheafifyLift`.

This is the analogue for sheaves of `k`-modules of Tau Ceti's
`TopCat.constantSheafIsoLocallyConstant`, which treats sheaves of abelian groups with value a ring;
the proofs here follow those of that file
(`TauCeti/Topology/Sheaves/LocallyConstant/ConstantSheaf.lean`) step by step.

Composing with the trivialization `TopCat.Sheaf.locallyConstantSMulIso`, a sheaf of `k`-modules
with a global section that freely generates every stalk is isomorphic to the constant sheaf with
value `k` (`TopCat.Sheaf.constantSheafIsoOfBijective`).

The space, the ring and the module live in one universe, which is where Mathlib provides the
sheafification of presheaves of modules on `X`.

## Main definitions

* `TopCat.constToLocallyConstantModuleCat X k M`: the map from the constant presheaf with value
  `M` to the locally constant functions, sending `m` to the constant function `m`.
* `TopCat.constantSheafIsoLocallyConstantModuleCat X k M`: the constant sheaf of `k`-modules with
  value `M` is the sheaf of locally constant `M`-valued functions.
* `TopCat.Sheaf.constantSheafIsoOfBijective hs`: a sheaf of `k`-modules with a global section `s`
  that freely generates every stalk is isomorphic to the constant sheaf with value `k`.

## Main results

* `TopCat.constantSheafIsoLocallyConstantModuleCat_hom_hom_app_toSheafify_app`: over an open `U`,
  the comparison sends the class of `m` to the constant function `m` on `U`.
* `TopCat.constantSheafIsoLocallyConstantModuleCat_inv_hom_app_objEquiv_const`: its inverse sends
  the constant function `m` on `U` to the class of `m`.
* `TopCat.constantSheafIsoLocallyConstantModuleCat_hom_hom_app_constantSheafAdj_unit_app`: on
  global sections, the comparison sends the image of `m` under the unit of `constantSheafAdj` to
  the constant function `m` on `X`.
* `TopCat.constantSheaf_map_comp_constantSheafIsoLocallyConstantModuleCat_hom`: the comparison is
  natural in the module, for the morphisms given by linear maps.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Chapter II, §1 and Exercise 1.1.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TopCat

variable (X : TopCat.{u}) (k : Type u) [Ring k] (M : Type u) [AddCommGroup M] [Module k M]

/-- The map from the constant presheaf of `k`-modules with value `M` to the sheaf of locally
constant `M`-valued functions, sending `m` to the constant function `m` on every open set. -/
def constToLocallyConstantModuleCat :
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k M) ⟶
      (locallyConstantModuleCatSheaf X k M).presheaf where
  app U := ModuleCat.ofHom (LocallyConstant.constₗ k) ≫
    (locallyConstantModuleCatSheafObjEquiv X k M U).toModuleIso.hom
  -- Restricting the constant function `m` gives the constant function `m`.
  naturality _ _ i := by
    ext m
    exact (locallyConstantModuleCatSheaf_map_objEquiv i (LocallyConstant.const _ m)).symm

variable {X k M} in
/-- The component of `constToLocallyConstantModuleCat` over `U` sends `m` to the section given by
the constant function `m` on `U`. This is not a `simp` lemma: `simp` rewrites the type of `m` by
`CategoryTheory.Functor.const_obj_obj`. -/
theorem constToLocallyConstantModuleCat_app_apply (U : (Opens X)ᵒᵖ) (m : M) :
    (constToLocallyConstantModuleCat X k M).app U m =
      locallyConstantModuleCatSheafObjEquiv X k M U (LocallyConstant.const U.unop m) :=
  (rfl)

/-- Constant sections that agree are locally equal: two constants that agree at a point of `U`
are equal. -/
instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
    (constToLocallyConstantModuleCat X k M) where
  equalizerSieve_mem {U} m n h x hx := by
    rw [constToLocallyConstantModuleCat_app_apply, constToLocallyConstantModuleCat_app_apply,
      EmbeddingLike.apply_eq_iff_eq] at h
    obtain rfl : m = n := by simpa using congr($h ⟨x, hx⟩)
    exact ⟨U.unop, 𝟙 _, by simp [Presheaf.equalizerSieve_self_eq_top], hx⟩

/-- Every locally constant function is locally a constant: it is constant on each of its fibres,
which are open and cover its domain. -/
instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    (constToLocallyConstantModuleCat X k M) := by
  refine (Presheaf.isLocallySurjective_iff _).2 fun U t x hx ↦ ?_
  obtain ⟨f, rfl⟩ := (locallyConstantModuleCatSheafObjEquiv X k M (op U)).surjective t
  -- On the fibre of `f` through `x`, an open subset of `U`, `f` is the constant `f ⟨x, hx⟩`.
  refine ⟨f.fiberOpen (f ⟨x, hx⟩), f.fiberOpen_le _, ⟨f ⟨x, hx⟩, ?_⟩, f.mem_fiberOpen hx⟩
  rw [constToLocallyConstantModuleCat_app_apply, Presheaf.restrictOpen, Presheaf.restrict,
    locallyConstantModuleCatSheaf_map_objEquiv]
  congr 1
  ext y
  rw [LocallyConstant.coe_const, Function.const_apply, LocallyConstant.coe_comap_apply]
  exact (f.apply_eq_of_mem_fiberOpen y.property _).symm

/-- The map from the constant sheaf of `k`-modules with value `M`, written as the sheafification
of the constant presheaf, to the sheaf of locally constant `M`-valued functions, induced by
`constToLocallyConstantModuleCat`. -/
def constantSheafToLocallyConstantModuleCat :
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
        ((Functor.const _).obj (ModuleCat.of k M)) ⟶
      locallyConstantModuleCatSheaf X k M :=
  ⟨sheafifyLift _ (constToLocallyConstantModuleCat X k M)
    (locallyConstantModuleCatSheaf X k M).property⟩

/-- The class in the constant sheaf of an element `m` is sent to the constant function `m`. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_constantSheafToLocallyConstantModuleCat_hom :
    toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj (ModuleCat.of k M)) ≫
        (constantSheafToLocallyConstantModuleCat X k M).hom =
      constToLocallyConstantModuleCat X k M :=
  toSheafify_sheafifyLift _ _ _

instance : IsIso (constantSheafToLocallyConstantModuleCat X k M) :=
  isIso_homMk_sheafifyLift _ (constToLocallyConstantModuleCat X k M)

/-- **The constant sheaf of a module is the sheaf of locally constant functions.** The constant
sheaf of `k`-modules with value `M` on `X` is isomorphic to the sheaf `U ↦ LocallyConstant U M`,
by the map induced by sending `m` to the constant function `m`. -/
def constantSheafIsoLocallyConstantModuleCat :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (ModuleCat.of k M) ≅
      locallyConstantModuleCatSheaf X k M :=
  -- `constantSheaf` is by definition the sheafification of the constant presheaf; elaborating
  -- `asIso` without the expected type lets the `IsIso` instance be found in that form.
  (asIso (constantSheafToLocallyConstantModuleCat X k M) :)

/-- The comparison isomorphism is the comparison map. This is not a `simp` lemma: its right-hand
side has source the sheafification of the constant presheaf rather than `constantSheaf`. -/
theorem constantSheafIsoLocallyConstantModuleCat_hom :
    (constantSheafIsoLocallyConstantModuleCat X k M).hom =
      constantSheafToLocallyConstantModuleCat X k M :=
  (rfl)

/-- The comparison isomorphism sends the class of a constant to that constant function. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_constantSheafIsoLocallyConstantModuleCat_hom_hom :
    toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj (ModuleCat.of k M)) ≫
        (constantSheafIsoLocallyConstantModuleCat X k M).hom.hom =
      constToLocallyConstantModuleCat X k M :=
  toSheafify_comp_constantSheafToLocallyConstantModuleCat_hom X k M

/-- The inverse comparison isomorphism sends a constant function back to the class of the
constant. -/
@[reassoc (attr := simp)]
theorem constToLocallyConstantModuleCat_comp_constantSheafIsoLocallyConstantModuleCat_inv_hom :
    constToLocallyConstantModuleCat X k M ≫
        (constantSheafIsoLocallyConstantModuleCat X k M).inv.hom =
      toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj (ModuleCat.of k M)) := by
  rw [← toSheafify_comp_constantSheafIsoLocallyConstantModuleCat_hom_hom, Category.assoc,
    ObjectProperty.isoHom_inv_id_hom]
  exact Category.comp_id _

variable {X k M}

/-- Over an open `U`, the comparison isomorphism sends the class of `m` to the constant function
`m` on `U`. -/
theorem constantSheafIsoLocallyConstantModuleCat_hom_hom_app_toSheafify_app
    (U : (Opens X)ᵒᵖ) (m : M) :
    (constantSheafIsoLocallyConstantModuleCat X k M).hom.hom.app U
        ((toSheafify (Opens.grothendieckTopology X)
          ((Functor.const _).obj (ModuleCat.of k M))).app U m) =
      locallyConstantModuleCatSheafObjEquiv X k M U (LocallyConstant.const U.unop m) := by
  rw [← constToLocallyConstantModuleCat_app_apply, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, toSheafify_comp_constantSheafIsoLocallyConstantModuleCat_hom_hom]

/-- Over an open `U`, the inverse comparison isomorphism sends the constant function `m` on `U` to
the class of `m`. -/
@[simp]
theorem constantSheafIsoLocallyConstantModuleCat_inv_hom_app_objEquiv_const
    (U : (Opens X)ᵒᵖ) (m : M) :
    (constantSheafIsoLocallyConstantModuleCat X k M).inv.hom.app U
        (locallyConstantModuleCatSheafObjEquiv X k M U (LocallyConstant.const U.unop m)) =
      (toSheafify (Opens.grothendieckTopology X)
        ((Functor.const _).obj (ModuleCat.of k M))).app U m := by
  rw [← constToLocallyConstantModuleCat_app_apply, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app,
    constToLocallyConstantModuleCat_comp_constantSheafIsoLocallyConstantModuleCat_inv_hom]

/-- On global sections, the comparison isomorphism sends the image of `m` under the unit of the
adjunction `constantSheafAdj` to the constant function `m` on `X`. -/
theorem constantSheafIsoLocallyConstantModuleCat_hom_hom_app_constantSheafAdj_unit_app
    (m : M) :
    (constantSheafIsoLocallyConstantModuleCat X k M).hom.hom.app (op ⊤)
        ((constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} k)
          isTerminalTop).unit.app (ModuleCat.of k M) m) =
      locallyConstantModuleCatSheafObjEquiv X k M (op ⊤)
        (LocallyConstant.const (⊤ : Opens X) m) := by
  rw [constantSheafAdj_unit_app,
    constantSheafIsoLocallyConstantModuleCat_hom_hom_app_toSheafify_app]

variable {N : Type u} [AddCommGroup N] [Module k N]

/-- The comparison `constantSheafIsoLocallyConstantModuleCat` is natural in the module: it takes
the morphism of constant sheaves given by a linear map `g : M →ₗ[k] N` to composition with `g`
on locally constant functions. -/
@[reassoc]
theorem constantSheaf_map_comp_constantSheafIsoLocallyConstantModuleCat_hom (g : M →ₗ[k] N) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map (ModuleCat.ofHom g) ≫
        (constantSheafIsoLocallyConstantModuleCat X k N).hom =
      (constantSheafIsoLocallyConstantModuleCat X k M).hom ≫
        locallyConstantModuleCatSheafMap X g := by
  -- both sides are determined by their adjuncts under `constantSheafAdj`
  apply ((constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} k)
    isTerminalTop).homEquiv _ _).injective
  ext m
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp,
    (constantSheafAdj _ _ isTerminalTop).unit_naturality_assoc]
  simp only [Functor.flip_obj_map, ObjectProperty.ι_map, ConcreteCategory.comp_apply,
    ConcreteCategory.hom_ofHom]
  rw [constantSheafIsoLocallyConstantModuleCat_hom_hom_app_constantSheafAdj_unit_app,
    constantSheafIsoLocallyConstantModuleCat_hom_hom_app_constantSheafAdj_unit_app,
    locallyConstantModuleCatSheafMap_hom_app_objEquiv]
  exact congrArg _ (LocallyConstant.ext fun _ ↦ by simp [LocallyConstant.map_apply])

namespace Sheaf

variable {F : X.Sheaf (ModuleCat.{u} k)} {s : F.presheaf.obj (op ⊤)}

/-- A sheaf of `k`-modules with a global section `s` that freely generates every stalk, that is
such that `c ↦ c • sₓ` is a bijection from `k` onto `Fₓ` for every `x`, is isomorphic to the
constant sheaf with value `k`. The isomorphism sends the class of `c` over `U` to `c • s|_U`. -/
def constantSheafIsoOfBijective
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (ModuleCat.of k k) ≅ F :=
  constantSheafIsoLocallyConstantModuleCat X k k ≪≫ locallyConstantSMulIso hs

/-- Over an open `U`, the isomorphism `constantSheafIsoOfBijective` sends the class of `c` to
`c • s|_U`. -/
theorem constantSheafIsoOfBijective_hom_hom_app_toSheafify_app
    (hs : ∀ x : X, Function.Bijective fun c : k ↦ c • F.presheaf.germ ⊤ x _root_.trivial s)
    (U : Opens X) (c : k) :
    (constantSheafIsoOfBijective hs).hom.hom.app (op U)
        ((toSheafify (Opens.grothendieckTopology X)
          ((Functor.const _).obj (ModuleCat.of k k))).app (op U) c) =
      c • F.presheaf.map (homOfLE le_top).op s := by
  rw [constantSheafIsoOfBijective, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply,
    constantSheafIsoLocallyConstantModuleCat_hom_hom_app_toSheafify_app, locallyConstantSMulIso_hom,
    locallyConstantSMulHom_hom_app_objEquiv]
  simp

end Sheaf

end TopCat

end
