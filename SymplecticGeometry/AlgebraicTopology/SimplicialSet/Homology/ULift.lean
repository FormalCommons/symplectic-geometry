/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients
public import SymplecticGeometry.Algebra.Category.ModuleCat.ULift
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Simplicial homology across universes

A simplicial set `X : SSet.{v}` and a module `M : ModuleCat.{v} k` can be moved to a larger
universe by Tau Ceti's `SSet.uliftFunctor` and by `ModuleCat.uliftFunctor`. This file shows that
simplicial chains and homology commute with this change of universe.

* The chains of `X` with coefficients in an object `M` of a preadditive category are the chains of
  the lifted simplicial set, whose simplices are those of `X` (`SSet.chainComplexUliftIso`).
* The universe lift of modules preserves coproducts and is exact, so it commutes with homology
  (`SSet.homologyMapCoefficientsIso`); followed by the map on homology of
  `SSet.chainComplexUliftIso`, this gives the comparison of homology `SSet.uliftHomologyIso`,
  natural in the simplicial set (`SSet.map_homologyMap_comp_uliftHomologyIso_hom`), and sending
  the class of a vertex to the class of its lift (`SSet.map_ιHomology₀_comp_uliftHomologyIso_hom`).

The universe lift of simplicial sets also preserves monomorphisms (`SSet.mono_uliftFunctor_map`),
so that it lifts pairs of simplicial sets, and colimits of shapes in `Type`, such as pushouts
(`SSet.preservesSmallestColimits_uliftFunctor`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace SSet

/-- The universe lift of simplicial sets preserves monomorphisms. -/
instance mono_uliftFunctor_map {X Y : SSet.{v}} (f : X ⟶ Y) [Mono f] :
    Mono (uliftFunctor.{u}.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y h
  have := (NatTrans.mono_iff_mono_app f).1 inferInstance n
  rw [mono_iff_injective] at this
  exact ULift.ext (this (by simpa using congrArg ULift.down h))

/-- The universe lift of simplicial sets preserves colimits of shapes in `Type`, such as pushouts.
Tau Ceti gives this for shapes in the source universe
(`SSet.preservesColimitsOfSize_uliftFunctor`). -/
instance preservesSmallestColimits_uliftFunctor :
    PreservesColimitsOfSize.{0, 0} uliftFunctor.{u, v} :=
  preservesSmallestColimits_of_preservesColimits _

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{v} C]
  [HasCoproducts.{max v u} C]

/-- The chains of a simplicial set `X` with coefficients in `M` are the chains of its universe
lift: the `n`-simplex `x` of `X` corresponds to the `n`-simplex `ULift.up x` of the lift. -/
def chainComplexUliftIso (X : SSet.{v}) (M : C) :
    X.chainComplex M ≅ (uliftFunctor.{u}.obj X).chainComplex M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := X.chainComplexXDesc
          fun x ↦ (uliftFunctor.{u}.obj X).ιChainComplex (X.uliftFunctorObjEquiv _ x)
        inv := (uliftFunctor.{u}.obj X).chainComplexXDesc
          fun x ↦ X.ιChainComplex ((X.uliftFunctorObjEquiv _).symm x)
        hom_inv_id := by ext x; simp
        inv_hom_id := by ext x; simp })
    (by
      rintro _ n rfl
      ext x
      simp only [ιChainComplex_chainComplexXDesc_assoc, ιChainComplex_d, ιChainComplex_d_assoc,
        Preadditive.sum_comp, Preadditive.zsmul_comp, ιChainComplex_chainComplexXDesc]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [SimplicialObject.δ, SimplicialObject.δ, uliftFunctor_obj_map_uliftFunctorObjEquiv])

/-- On the summand of an `n`-simplex `x` of `X`, the comparison `SSet.chainComplexUliftIso` is the
inclusion of the summand of `ULift.up x`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_chainComplexUliftIso_hom_f (X : SSet.{v}) (M : C) {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (X.chainComplexUliftIso.{v, u} M).hom.f n =
      (uliftFunctor.{u}.obj X).ιChainComplex (X.uliftFunctorObjEquiv _ x) :=
  ιChainComplex_chainComplexXDesc ..

/-- The comparison `SSet.chainComplexUliftIso` is natural in the simplicial set. -/
@[reassoc]
lemma chainComplexMap_comp_chainComplexUliftIso_hom {X Y : SSet.{v}} (f : X ⟶ Y) (M : C) :
    chainComplexMap f M ≫ (Y.chainComplexUliftIso.{v, u} M).hom =
      (X.chainComplexUliftIso M).hom ≫ chainComplexMap (uliftFunctor.{u}.map f) M := by
  ext n x
  simp

section Module

variable {k : Type w} [Ring k]

/-- The universe lift of the homology of `X : SSet.{v}` with coefficients in `M` is the homology
of the universe lift of `X` with coefficients in the universe lift of `M`. -/
def uliftHomologyIso (X : SSet.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj (X.homology M n) ≅
      (uliftFunctor.{u}.obj X).homology ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  homologyMapCoefficientsIso (ModuleCat.uliftFunctor.{u} k) M X n ≪≫
    HomologicalComplex.homologyMapIso (X.chainComplexUliftIso.{v, u} _) n

/-- The comparison `SSet.uliftHomologyIso` is the comparison `SSet.homologyMapCoefficientsIso` for
the universe lift of modules, followed by the map on homology of `SSet.chainComplexUliftIso`. -/
lemma uliftHomologyIso_hom (X : SSet.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (X.uliftHomologyIso M n).hom =
      (homologyMapCoefficientsIso (ModuleCat.uliftFunctor.{u} k) M X n).hom ≫
        HomologicalComplex.homologyMap (X.chainComplexUliftIso.{v, u} _).hom n :=
  (rfl)

/-- The comparison `SSet.uliftHomologyIso` is natural in the simplicial set. -/
@[reassoc]
lemma map_homologyMap_comp_uliftHomologyIso_hom {X Y : SSet.{v}} (f : X ⟶ Y)
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (SSet.homologyMap f M n) ≫ (Y.uliftHomologyIso M n).hom =
      (X.uliftHomologyIso M n).hom ≫ SSet.homologyMap (uliftFunctor.{u}.map f) _ n := by
  rw [uliftHomologyIso_hom, uliftHomologyIso_hom, homologyMapCoefficientsIso_hom_naturality_assoc,
    Category.assoc, SSet.homologyMap, SSet.homologyMap, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, chainComplexMap_comp_chainComplexUliftIso_hom]

/-- The comparison `SSet.uliftHomologyIso` sends the universe lift of the class of a vertex `x` to
the class of the vertex `ULift.up x` of the lifted simplicial set. -/
@[reassoc (attr := simp)]
lemma map_ιHomology₀_comp_uliftHomologyIso_hom (X : SSet.{v}) (M : ModuleCat.{v} k)
    (x : X _⦋0⦌) :
    (ModuleCat.uliftFunctor.{u} k).map (ιHomology₀ M x) ≫ (X.uliftHomologyIso M 0).hom =
      ιHomology₀ ((ModuleCat.uliftFunctor.{u} k).obj M) (X.uliftFunctorObjEquiv _ x) := by
  rw [uliftHomologyIso_hom, map_ιHomology₀_comp_homologyMapCoefficientsIso_hom_assoc,
    ιHomology₀_def, ιHomology₀_def, Category.assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc, ιChainComplex_chainComplexUliftIso_hom_f]

end Module

end SSet

end
