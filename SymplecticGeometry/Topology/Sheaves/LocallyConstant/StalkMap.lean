/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Module
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.ConstantSheaf
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module.Stalks
import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks
import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Stalk maps of morphisms of locally constant sheaves

Let `X` be a topological space, `k` a ring and `φ : F ⟶ G` a morphism of sheaves of `k`-modules
on `X` that are locally constant of finite type. By Tau Ceti's
`CategoryTheory.Sheaf.IsLocallyConstantIn.locallyConstantMapSieve_mem`, every point has an open
neighbourhood `V` on which `φ`, up to isomorphisms of its source and target, is the morphism of
constant sheaves given by a linear map `g : M ⟶ N`. The stalk map of that constant morphism at
any point is `g`, read through the identification of each stalk of a constant sheaf with its
value (`TopCat.isIso_stalkFunctor_map_constantSheaf_map_iff`). So the stalk maps of `φ` at the
points of `V` are isomorphisms all together or not at all
(`TopologicalSpace.Opens.isIso_stalkFunctor_map_iff_of_arrowIso`).

Hence if the stalk maps of `φ` are isomorphisms at the points of a set `D`, they are
isomorphisms at the points of its closure; if `D` is dense, `φ` is an isomorphism, by Mathlib's
`TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`. No connectedness is assumed: the stalks of a
constant sheaf at all points of an open set, connected or not, are its value.

The space, the ring and the modules live in one universe, where the library identifies constant
sheaves with sheaves of locally constant functions
(`TopCat.constantSheafIsoLocallyConstantModuleCat`).

## Main results

* `TopCat.isIso_stalkFunctor_map_constantSheaf_map_iff`: the stalk map at any point of the
  morphism of constant sheaves given by `g` is an isomorphism if and only if `g` is.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.isIso_stalkFunctor_map_of_mem_closure`: a morphism
  of locally constant sheaves of finite type whose stalk maps are isomorphisms at the points of
  `D` has an isomorphism as its stalk map at each point of the closure of `D`.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.isIso_of_dense`: such a morphism whose stalk maps are
  isomorphisms at the points of a dense set is an isomorphism.
* `ModuleCat.isoClosure_singleton_le_isFG`: the modules isomorphic to a finitely generated module
  are finitely generated, so that sheaves locally constant with value `k` are locally constant of
  finite type.
-/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace TopCat

variable {X : TopCat.{u}} {k : Type u} [Ring k]

/-- **Stalk maps of constant morphisms.** At any point `x`, the stalk map of the morphism of
constant sheaves of `k`-modules given by `g : M ⟶ N` is an isomorphism if and only if `g` is. -/
theorem isIso_stalkFunctor_map_constantSheaf_map_iff {M N : ModuleCat.{u} k} (g : M ⟶ N)
    (x : X) :
    IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map g).hom) ↔
      IsIso g := by
  have w := constantSheaf_map_comp_constantSheafIsoLocallyConstantModuleCat_hom (X := X) g.hom
  rw [ModuleCat.ofHom_hom] at w
  -- through the comparison with locally constant functions, the stalk map is that of `g.hom`
  have e₀ : Arrow.mk ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map g) ≅
      Arrow.mk (locallyConstantModuleCatSheafMap X g.hom) :=
    Arrow.isoMk _ _ w.symm
  have e : Arrow.mk ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map g).hom) ≅
      Arrow.mk ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
        (locallyConstantModuleCatSheafMap X g.hom).hom) :=
    (Sheaf.forget _ X ⋙ Presheaf.stalkFunctor _ x).mapArrow.mapIso e₀
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).trans
    ((isIso_stalkFunctor_map_locallyConstantModuleCatSheafMap_iff x g.hom).trans
      (ConcreteCategory.isIso_iff_bijective g).symm)

end TopCat

namespace ModuleCat

/-- The modules isomorphic to a finitely generated `k`-module `M` are finitely generated. With
`M = k`, this lets `CategoryTheory.Sheaf.IsLocallyConstantIn.isIso_of_dense` apply to sheaves that
are locally constant with value `k`. -/
theorem isoClosure_singleton_le_isFG {k : Type*} [Ring k] (M : ModuleCat k) [Module.Finite k M] :
    (ObjectProperty.singleton M).isoClosure ≤ isFG k :=
  (ObjectProperty.isoClosure_le_iff _ _).2
    (ObjectProperty.singleton_le_iff.2 ((isFG_iff M).2 inferInstance))

end ModuleCat

namespace CategoryTheory.Sheaf.IsLocallyConstantIn

variable {X : TopCat.{u}} {k : Type u} [Ring k] {F G : X.Sheaf (ModuleCat.{u} k)}

/-- **Stalk maps of locally constant sheaves on a closure.** Let `φ : F ⟶ G` be a morphism of
sheaves of `k`-modules on `X` that are locally constant of finite type. If the stalk map of `φ`
is an isomorphism at every point of a set `D`, then it is an isomorphism at every point of the
closure of `D`. -/
theorem isIso_stalkFunctor_map_of_mem_closure
    (hF : F.IsLocallyConstantIn (Opens.grothendieckTopology X) (ModuleCat.isFG.{u} k))
    (hG : G.IsLocallyConstantIn (Opens.grothendieckTopology X) (ModuleCat.isFG.{u} k))
    (φ : F ⟶ G) {D : Set X} (hD : ∀ y ∈ D, IsIso ((TopCat.Presheaf.stalkFunctor _ y).map φ.hom))
    {x : X} (hx : x ∈ closure D) :
    IsIso ((TopCat.Presheaf.stalkFunctor _ x).map φ.hom) := by
  -- Tau Ceti's `locallyConstantMapSieve_mem` spells out `Module.Finite` in place of `isFG`
  obtain ⟨V, f, hf, hxV⟩ := (Opens.mem_grothendieckTopology X).1
    ((hF.mono fun M ↦ (ModuleCat.isFG_iff M).1).locallyConstantMapSieve_mem
      (hG.mono fun M ↦ (ModuleCat.isFG_iff M).1) φ ⊤) x (Opens.mem_top x)
  obtain ⟨M, N, -, -, g, eF, eG, w⟩ := (locallyConstantMapSieve_apply φ f).1 hf
  -- on `V`, `φ` is the constant morphism given by `g`, up to isomorphisms
  have e : Arrow.mk (((Opens.grothendieckTopology X).overPullback _ V).map φ) ≅
      Arrow.mk (((Opens.grothendieckTopology X).overPullback _ V).map
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map g)) :=
    Arrow.isoMk eF eG w.symm
  obtain ⟨y, hyV, hyD⟩ := mem_closure_iff.1 hx V V.isOpen hxV
  rw [V.isIso_stalkFunctor_map_iff_of_arrowIso _ _ e x hxV,
    TopCat.isIso_stalkFunctor_map_constantSheaf_map_iff,
    ← TopCat.isIso_stalkFunctor_map_constantSheaf_map_iff g y,
    ← V.isIso_stalkFunctor_map_iff_of_arrowIso _ _ e y hyV]
  exact hD y hyD

/-- **Morphisms of locally constant sheaves that are isomorphisms on stalks on a dense set.** A
morphism of sheaves of `k`-modules on `X` that are locally constant of finite type is an
isomorphism if its stalk maps are isomorphisms at the points of a dense set. -/
theorem isIso_of_dense
    (hF : F.IsLocallyConstantIn (Opens.grothendieckTopology X) (ModuleCat.isFG.{u} k))
    (hG : G.IsLocallyConstantIn (Opens.grothendieckTopology X) (ModuleCat.isFG.{u} k))
    (φ : F ⟶ G) {D : Set X} (hD : Dense D)
    (hφ : ∀ y ∈ D, IsIso ((TopCat.Presheaf.stalkFunctor _ y).map φ.hom)) :
    IsIso φ :=
  have (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor _ x).map φ.hom) :=
    hF.isIso_stalkFunctor_map_of_mem_closure hG φ hφ (hD.closure_eq ▸ Set.mem_univ x)
  TopCat.Presheaf.isIso_of_stalkFunctor_map_iso φ

end CategoryTheory.Sheaf.IsLocallyConstantIn

end
