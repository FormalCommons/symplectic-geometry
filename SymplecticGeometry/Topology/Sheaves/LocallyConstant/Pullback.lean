/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Endomorphism
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Stalks
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# Pullbacks of sheaves of locally constant functions

Let `f : X ⟶ Y` be a continuous map, `k` a ring and `M` a `k`-module. The sheaf pullback along
`f` of the sheaf of `k`-modules of locally constant `M`-valued functions on `Y` is the same sheaf
on `X` (`TopCat.Hom.locallyConstantModuleCatSheafPullbackIso`).

The isomorphism is the morphism that the adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` attaches to composition with `f`,
`TopCat.Hom.locallyConstantModuleCatComap`. Through the unit `F ⟶ f_* f^* F` it sends the section
of a locally constant function `g` on an open `V ⊆ Y` to the section of `g ∘ f` on `f⁻¹(V)`. On
the stalks at `x`, read as `M` on both sides by evaluation at `f x` and at `x`, it is the identity
of `M`: the germ at `f x` of `g` and the germ at `x` of `g ∘ f` have the same value `g (f x)`. A
morphism of sheaves that is an isomorphism on every stalk is an isomorphism, by Mathlib's
`TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`.

For a commutative ring `k`, the file also shows that sheaf pullback along `f` sends
multiplication by a locally constant function `c` on a sheaf of `k`-modules on `Y`
(`TopCat.Sheaf.locallyConstantSMulEnd`) to multiplication by `c ∘ f`. Both are morphisms out of a
pullback, so they are compared after the unit `F ⟶ f_* f^* F`, on germs at points `x` of `X`:
through `TopCat.Sheaf.stalkPullbackIso`, both multiply the germ at `f x` by `c (f x)`.

The spaces, the ring and the module live in one universe, where Mathlib's forgetful functor of
`k`-modules preserves filtered colimits, as the sheaf pullback and its stalks need.

## Main definitions

* `TopCat.Hom.locallyConstantModuleCatSheafPullbackIso k M f`: the pullback along `f` of the sheaf
  of locally constant `M`-valued functions on `Y` is that on `X`.

## Main results

* `TopCat.Hom.homEquiv_locallyConstantModuleCatSheafPullbackIso_hom`: the adjoint of the
  isomorphism is `TopCat.Hom.locallyConstantModuleCatComap`.
* `TopCat.Hom.locallyConstantModuleCatSheafPullbackIso_hom_hom_app_pullbackPushforwardUnit_app`:
  the isomorphism sends the image under the unit of the section of `g` over `V` to the section of
  `g ∘ f` over `f⁻¹(V)`.
* `TopCat.Hom.stalkFunctor_map_locallyConstantModuleCatSheafPullbackIso_hom` and
  `TopCat.Hom.locallyConstantModuleCatSheafPullbackIso_stalk`: on the stalks at `x`, read through
  `TopCat.Sheaf.stalkPullbackIso` and `TopCat.locallyConstantModuleCatSheafStalkEquiv`, the
  isomorphism is the identity of `M`.
* `TopCat.Sheaf.pullback_map_locallyConstantSMulEnd`: the pullback along `f` of multiplication
  by a locally constant function `c` on a sheaf of `k`-modules `F` is multiplication by `c ∘ f` on
  `f^* F`.

## References

* [R. Hartshorne, *Algebraic Geometry*, Chapter II, §1, Exercise 1.18][Hartshorne1977]
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat

variable (k : Type u) [Ring k] (M : Type u) [AddCommGroup M] [Module k M] {X Y : TopCat.{u}}
  (f : X ⟶ Y)

/-- The adjoint of `f.locallyConstantModuleCatComap k M` is an isomorphism, since it is one on
every stalk. -/
private theorem isIso_homEquiv_symm_locallyConstantModuleCatComap :
    IsIso (((Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f).homEquiv _ _).symm
      (f.locallyConstantModuleCatComap k M)) := by
  have (x : X) : IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
      (((Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f).homEquiv _ _).symm
        (f.locallyConstantModuleCatComap k M)).hom) := by
    rw [Sheaf.stalkFunctor_map_homEquiv_symm_eq_stalkPushforward,
      Hom.stalkFunctor_map_locallyConstantModuleCatComap_comp_stalkPushforward]
    infer_instance
  exact Presheaf.isIso_of_stalkFunctor_map_iso _

/-- **The pullback of the sheaf of locally constant functions.** For a continuous map
`f : X ⟶ Y`, the sheaf pullback along `f` of the sheaf of `k`-modules of locally constant
`M`-valued functions on `Y` is the sheaf of locally constant `M`-valued functions on `X`. It is
the adjoint of composition with `f`, `f.locallyConstantModuleCatComap k M`. -/
def Hom.locallyConstantModuleCatSheafPullbackIso :
    (Sheaf.pullback (ModuleCat.{u} k) f).obj (locallyConstantModuleCatSheaf Y k M) ≅
      locallyConstantModuleCatSheaf X k M :=
  have := isIso_homEquiv_symm_locallyConstantModuleCatComap k M f
  asIso (((Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f).homEquiv _ _).symm
    (f.locallyConstantModuleCatComap k M))

/-- The isomorphism `f.locallyConstantModuleCatSheafPullbackIso k M` is the adjoint of composition
with `f`. -/
theorem Hom.locallyConstantModuleCatSheafPullbackIso_hom :
    (f.locallyConstantModuleCatSheafPullbackIso k M).hom =
      ((Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f).homEquiv _ _).symm
        (f.locallyConstantModuleCatComap k M) :=
  (rfl)

/-- Under the adjunction between sheaf pullback and pushforward along `f`, the isomorphism
`f.locallyConstantModuleCatSheafPullbackIso k M` corresponds to composition with `f`,
`f.locallyConstantModuleCatComap k M`. -/
@[simp]
theorem Hom.homEquiv_locallyConstantModuleCatSheafPullbackIso_hom :
    (Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f).homEquiv _ _
        (f.locallyConstantModuleCatSheafPullbackIso k M).hom =
      f.locallyConstantModuleCatComap k M := by
  rw [locallyConstantModuleCatSheafPullbackIso_hom, Equiv.apply_symm_apply]

/-- The isomorphism `f.locallyConstantModuleCatSheafPullbackIso k M` sends the image under the unit
`F ⟶ f_* f^* F` of the section of a locally constant function `g` on an open `V ⊆ Y` to the section
of `g ∘ f` on `f⁻¹(V)`. -/
theorem Hom.locallyConstantModuleCatSheafPullbackIso_hom_hom_app_pullbackPushforwardUnit_app
    (V : Opens Y) (g : LocallyConstant V M) :
    (f.locallyConstantModuleCatSheafPullbackIso k M).hom.hom.app (op ((Opens.map f).obj V))
        ((Sheaf.pullbackPushforwardUnit f (locallyConstantModuleCatSheaf Y k M)).app (op V)
          (locallyConstantModuleCatSheafObjEquiv Y k M (op V) g)) =
      locallyConstantModuleCatSheafObjEquiv X k M (op ((Opens.map f).obj V))
        (g.comap (f.hom.restrictPreimage V)) := by
  rw [locallyConstantModuleCatSheafPullbackIso_hom,
    Sheaf.pullbackPushforwardUnit_app_comp_homEquiv_symm_app_apply]
  exact locallyConstantModuleCatComap_hom_app_objEquiv k M f (op V) g

/-- On the stalks at `x`, the isomorphism `f.locallyConstantModuleCatSheafPullbackIso k M` is
`TopCat.Sheaf.stalkPullbackIso`, followed by evaluation at `f x` and the inverse of evaluation at
`x`. -/
theorem Hom.stalkFunctor_map_locallyConstantModuleCatSheafPullbackIso_hom (x : X) :
    (Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
        (f.locallyConstantModuleCatSheafPullbackIso k M).hom.hom =
      (Sheaf.stalkPullbackIso _ f (locallyConstantModuleCatSheaf Y k M) x).inv ≫
        (locallyConstantModuleCatSheafStalkEquiv Y k M (f x)).toModuleIso.hom ≫
          (locallyConstantModuleCatSheafStalkEquiv X k M x).toModuleIso.inv := by
  rw [locallyConstantModuleCatSheafPullbackIso_hom,
    Sheaf.stalkFunctor_map_homEquiv_symm_eq_stalkPushforward,
    stalkFunctor_map_locallyConstantModuleCatComap_comp_stalkPushforward]

/-- On the stalks at `x`, read as `M` through `TopCat.Sheaf.stalkPullbackIso` and evaluation at
`f x` on the source and through evaluation at `x` on the target, the isomorphism
`f.locallyConstantModuleCatSheafPullbackIso k M` is the identity of `M`. -/
theorem Hom.locallyConstantModuleCatSheafPullbackIso_stalk (x : X) (m : M) :
    locallyConstantModuleCatSheafStalkEquiv X k M x
        ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
          (f.locallyConstantModuleCatSheafPullbackIso k M).hom.hom
          ((Sheaf.stalkPullbackIso _ f (locallyConstantModuleCatSheaf Y k M) x).hom
            ((locallyConstantModuleCatSheafStalkEquiv Y k M (f x)).symm m))) = m := by
  have h := congr(ModuleCat.Hom.hom $(stalkFunctor_map_locallyConstantModuleCatSheafPullbackIso_hom
    k M f x) ((Sheaf.stalkPullbackIso _ f (locallyConstantModuleCatSheaf Y k M) x).hom
      ((locallyConstantModuleCatSheafStalkEquiv Y k M (f x)).symm m)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.hom_inv_id_apply] at h
  refine (congrArg (locallyConstantModuleCatSheafStalkEquiv X k M x) h).trans ?_
  simp

section SMulEnd

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}}

/-- Multiplication by a locally constant function commutes with inverse images: for a continuous
map `f : X ⟶ Y`, the pullback along `f` of multiplication by `c` on a sheaf `F` of `k`-modules on
`Y` is multiplication by `c ∘ f` on `f^* F`. -/
@[simp]
theorem Sheaf.pullback_map_locallyConstantSMulEnd (f : X ⟶ Y) (F : Y.Sheaf (ModuleCat.{u} k))
    (c : LocallyConstant Y k) :
    (Sheaf.pullback (ModuleCat.{u} k) f).map (F.locallyConstantSMulEnd c) =
      locallyConstantSMulEnd ((Sheaf.pullback (ModuleCat.{u} k) f).obj F) (c.comap f.hom) := by
  refine Sheaf.pullback_hom_ext' ?_
  rw [← Sheaf.pullbackPushforwardUnit_naturality]
  ext ⟨V⟩ s
  refine Presheaf.section_ext _ _ _ _ fun x hx ↦ ?_
  simp only [NatTrans.comp_app, Presheaf.pushforward_map_app, ConcreteCategory.comp_apply]
  have hfx : f x ∈ V := Opens.mem_map.1 hx
  -- both sides are read at the germ at `f x`, through Tau Ceti's `stalkPullbackIso`
  rw [germ_locallyConstantSMulEnd_hom_app_apply,
    ← Sheaf.germ_stalkPullbackIso_hom_apply f F x V hfx,
    ← Sheaf.germ_stalkPullbackIso_hom_apply f F x V hfx, germ_locallyConstantSMulEnd_hom_app_apply,
    map_smul, LocallyConstant.coe_comap_apply]

end SMulEnd

end TopCat

end
