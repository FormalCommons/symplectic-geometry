/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.Additive
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RelativeClass
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.MapCoefficients
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic

/-!
# Change of coefficients on relative simplicial chains along restriction of scalars

Let `f : R →+* S` be a ring homomorphism, `M` an `R`-module, `N` an `S`-module and
`g : M ⟶ f^* N` an `R`-linear map. For a pair `P` of simplicial sets, the change of coefficients
`SSet.restrictScalarsChainMap f g` on the chains of the ambient simplicial set descends to the
relative chains (`SSetPair.chainComplexπ_restrictScalarsChainMap`), a map of complexes of
`R`-modules `C(P; M) ⟶ f^* C(P; N)`. Its case along the cast of integers into a ring `k` casts
integral relative chains to `k`; integral chains have coefficients `ModuleCat.of ℤ (ULift ℤ)`.
The rings `R` and `S` may live in universes other than that of the modules and of the simplicial
sets.

## Main declarations

* `SSetPair.restrictScalarsChainMap f g P : C(P; M) ⟶ f^* C(P; N)`: the change of coefficients
  on relative chains: the map induced by `g` on relative chains, followed by the inverse of the
  identification `SSetPair.mapChainComplexIso` for the restriction of scalars, as
  `SSet.restrictScalarsChainMap` is built from Mathlib's `SSet.chainComplexFunctorObjCompMapIso`.
* `SSetPair.chainComplexπ_restrictScalarsChainMap`: it is characterized by its composite with
  the quotient map from ambient chains.
* `SSetPair.chainComplexMap_f_restrictScalarsChainMap`: it commutes with the chain maps of maps
  of pairs.
* `SSetPair.restrictScalarsCyclesMap f g P n : Zₙ(P; M) ⟶ f^* Zₙ(P; N)`: the induced map on
  relative cycles, `HomologicalComplex.cyclesMapInto` for the relative chain map, which
  `SSetPair.restrictScalarsCyclesMap_iCycles` relates to the map on relative
  chains.
* `SSetPair.restrictScalarsHomologyMap f g P n : Hₙ(P; M) ⟶ f^* Hₙ(P; N)`: the induced map on
  relative homology. `SSetPair.homologyπ_restrictScalarsHomologyMap` gives it on the class of a
  relative cycle, `SSetPair.relClass_restrictScalarsHomologyMap` on the relative class
  `SSetPair.relClass` of a simplex whose faces lie in the subcomplex, and
  `SSetPair.restrictScalarsHomologyMap_naturality` says that it commutes with maps of pairs, and
  `SSetPair.restrictScalarsHomologyMap_comp_map_homologyδ` that it commutes with the connecting
  morphism, through `SSet.restrictScalarsHomologyMap` on the subcomplex. It is the map induced
  by `g` on relative homology, followed by the inverse of the comparison
  `SSetPair.homologyMapCoefficientsIso` for the restriction of scalars
  (`SSetPair.restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv`).
  `SSetPair.restrictScalarsHomologyMap_comp_map_eq_of_naturality`: maps `Hₙ(P; -) ⟶ -` to the
  coefficients, at `M`, `N` and `f^* N`, that commute with the map induced by `g` and with
  `SSetPair.homologyMapCoefficientsIso` also commute with the change of coefficients along `g`.
* `SSetPair.restrictScalarsChainIso f e P : C(P; M) ≅ f^* C(P; N)`: for an isomorphism
  `e : M ≅ f^* N`, the isomorphism whose forward map is `SSetPair.restrictScalarsChainMap f e.hom P`
  (`SSetPair.restrictScalarsChainIso_hom`). Hence the change of coefficients along an
  isomorphism `g` is an isomorphism on relative chains, cycles and homology (the instances
  `SSetPair.isIso_restrictScalarsChainMap`, `SSetPair.isIso_restrictScalarsCyclesMap` and
  `SSetPair.isIso_restrictScalarsHomologyMap`).
* `SSetPair.intCastChainMap k P : C(P; ℤ) ⟶ F (C(P; k))`: for `F` the restriction of scalars
  along `ℤ → k`, the chain map casting the coefficients of integral relative chains to `k`, the
  change of coefficients along
  `ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)`, with the same three lemmas.
  Casting to the ring `ULift ℤ` and then changing coefficients along a ring homomorphism
  `f : ULift ℤ →+* k` is casting to `k` (`SSetPair.restrictScalarsChainMap_f_intCastChainMap_f`,
  from `SSetPair.intCastChainMap_f_comp_restrictScalarsComp'App_hom`), and every relative cycle
  over `ULift ℤ` is the cast of an integral one (`SSetPair.exists_intCastChainMap_f_iCycles_eq`).
* `SSetPair.intCastCyclesMap k P n : Zₙ(P; ℤ) ⟶ F (Zₙ(P; k))`: the induced map on relative
  cycles, which `SSetPair.intCastCyclesMap_iCycles` relates to `SSetPair.intCastChainMap`.
* `SSetPair.intCastHomologyMap k P n : Hₙ(P; ℤ) ⟶ F (Hₙ(P; k))`: the induced map on relative
  homology, with `SSetPair.homologyπ_intCastHomologyMap` on classes of relative cycles (and
  `SSetPair.intCastHomologyMap_homologyπ_of_intCastChainMap_f_iCycles_eq` for a cycle over `k`
  whose chain is the cast of an integral one),
  `SSetPair.relClass_intCastHomologyMap` on relative classes of simplices and
  `SSetPair.intCastHomologyMap_naturality` for maps of pairs.
  `SSetPair.apply_intCastHomologyMap_eq_intCast` reads it through maps `Hₙ(P; ℤ) ⟶ ULift ℤ`
  and `Hₙ(P; k) ⟶ k` that commute with it: the class cast to `k` goes to the integer cast to
  `k`.

The maps on homology follow Tau Ceti's `TopCat.restrictScalarsHomologyMap`,
`TopCat.homologyπ_restrictScalarsHomologyMap` and `TopCat.restrictScalarsHomologyMap_naturality`,
with the relative chain map in place of
`TopCat.restrictScalarsChainMap`.
-/

public section

noncomputable section

universe u v w

open CategoryTheory Limits Simplicial

namespace SSetPair

section RestrictScalars

variable {R : Type v} {S : Type w} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{u} R}
  {N : ModuleCat.{u} S} (g : M ⟶ (ModuleCat.restrictScalars f).obj N)

/-- The change of coefficients on the relative chains of a pair `P` of simplicial sets along
`g : M ⟶ f^* N`: the map of complexes of `R`-modules `C(P; M) ⟶ f^* C(P; N)` induced by `g` on
relative chains, followed by the inverse of the identification `SSetPair.mapChainComplexIso` of
the relative chains with coefficients `f^* N` with the restriction of scalars of the relative
chains with coefficients `N`. -/
def restrictScalarsChainMap (P : SSetPair.{u}) :
    P.chainComplex M ⟶
      ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj (P.chainComplex N) :=
  ((chainComplexFunctor _).map g).app P ≫ (P.mapChainComplexIso (ModuleCat.restrictScalars f) N).inv

/-- The change of coefficients on relative chains is the map induced by `g` on relative chains,
followed by the inverse of `SSetPair.mapChainComplexIso` for the restriction of scalars. -/
theorem restrictScalarsChainMap_def (P : SSetPair.{u}) :
    restrictScalarsChainMap f g P =
      ((chainComplexFunctor _).map g).app P ≫
        (P.mapChainComplexIso (ModuleCat.restrictScalars f) N).inv :=
  (rfl)

/-- Changing the coefficients of relative chains after the quotient map from ambient chains is
changing the coefficients of the ambient chains, followed by the quotient map. -/
@[reassoc (attr := simp)]
theorem chainComplexπ_restrictScalarsChainMap (P : SSetPair.{u}) :
    P.chainComplexπ M ≫ restrictScalarsChainMap f g P =
      SSet.restrictScalarsChainMap f g P.right ≫
        ((ModuleCat.restrictScalars f).mapHomologicalComplex _).map (P.chainComplexπ N) := by
  have h : P.chainComplexπ M ≫ ((chainComplexFunctor _).map g).app P =
      ((SSet.chainComplexFunctor _).map g).app P.right ≫
        P.chainComplexπ ((ModuleCat.restrictScalars f).obj N) := by
    simpa using (chainComplexShortComplexCoefficientMap g P).comm₂₃.symm
  rw [restrictScalarsChainMap_def, reassoc_of% h, SSet.restrictScalarsChainMap_def,
    Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, map_chainComplexπ_comp_mapChainComplexIso_hom,
    Iso.inv_hom_id_app_assoc]

/-- `SSetPair.chainComplexπ_restrictScalarsChainMap` in degree `n`. -/
@[reassoc (attr := simp), elementwise nosimp]
theorem chainComplexπ_f_restrictScalarsChainMap_f (P : SSetPair.{u}) (n : ℕ) :
    (P.chainComplexπ M).f n ≫ (restrictScalarsChainMap f g P).f n =
      (SSet.restrictScalarsChainMap f g P.right).f n ≫
        (ModuleCat.restrictScalars f).map ((P.chainComplexπ N).f n) := by
  rw [← HomologicalComplex.comp_f, chainComplexπ_restrictScalarsChainMap,
    HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]

/-- The change of coefficients on relative chains commutes with the chain maps induced by maps
of pairs of simplicial sets. -/
@[reassoc, elementwise]
theorem chainComplexMap_f_restrictScalarsChainMap {P Q : SSetPair.{u}} (h : P ⟶ Q) (n : ℕ) :
    (SSetPair.chainComplexMap h M).f n ≫ (restrictScalarsChainMap f g Q).f n =
      (restrictScalarsChainMap f g P).f n ≫
        (ModuleCat.restrictScalars f).map ((SSetPair.chainComplexMap h N).f n) := by
  refine (cancel_epi ((P.chainComplexπ M).f n)).1 ?_
  rw [← HomologicalComplex.comp_f_assoc, ← SSetPair.chainComplexπ_naturality,
    HomologicalComplex.comp_f_assoc, chainComplexπ_f_restrictScalarsChainMap_f,
    chainComplexπ_f_restrictScalarsChainMap_f_assoc,
    SSet.chainComplexMap_f_restrictScalarsChainMap_assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
    SSetPair.chainComplexπ_naturality]

/-- The change of coefficients on the relative cycles of a pair `P` of simplicial sets along
`g : M ⟶ f^* N`: a relative cycle with coefficients in `M` goes to the relative cycle with
coefficients in `N`, with scalars restricted along `f`, obtained by changing its coefficients
by `g`. -/
def restrictScalarsCyclesMap (P : SSetPair.{u}) (n : ℕ) :
    (P.chainComplex M).cycles n ⟶
      (ModuleCat.restrictScalars f).obj ((P.chainComplex N).cycles n) :=
  HomologicalComplex.cyclesMapInto (ModuleCat.restrictScalars f)
    (restrictScalarsChainMap f g P) n

/-- The change of coefficients on relative cycles is the map on cycles of the change of
coefficients on relative chains, followed by the identification of the cycles of the restricted
complex with the restriction of the cycles. -/
theorem restrictScalarsCyclesMap_def (P : SSetPair.{u}) (n : ℕ) :
    restrictScalarsCyclesMap f g P n =
      HomologicalComplex.cyclesMapInto (ModuleCat.restrictScalars f)
        (restrictScalarsChainMap f g P) n :=
  (rfl)

/-- The underlying relative chain of the change of coefficients of a relative cycle is the change
of coefficients of its underlying relative chain. -/
@[reassoc (attr := simp), elementwise nosimp]
theorem restrictScalarsCyclesMap_iCycles (P : SSetPair.{u}) (n : ℕ) :
    restrictScalarsCyclesMap f g P n ≫
        (ModuleCat.restrictScalars f).map ((P.chainComplex N).iCycles n) =
      (P.chainComplex M).iCycles n ≫ (restrictScalarsChainMap f g P).f n := by
  rw [restrictScalarsCyclesMap_def, HomologicalComplex.cyclesMapInto_iCycles]

/-- The change of coefficients on the relative homology of a pair `P` of simplicial sets along
`g : M ⟶ f^* N`: the map `Hₙ(P; M) ⟶ f^* Hₙ(P; N)` induced by `SSetPair.restrictScalarsChainMap`,
followed by the identification of the homology of the restricted complex with the restriction of
the homology. -/
def restrictScalarsHomologyMap (P : SSetPair.{u}) (n : ℕ) :
    P.homology M n ⟶ (ModuleCat.restrictScalars f).obj (P.homology N n) :=
  HomologicalComplex.homologyMap (restrictScalarsChainMap f g P) n ≫
    ((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
      (P.chainComplex N)

/-- The change of coefficients on relative homology is the map induced on homology by the change
of coefficients on relative chains, followed by the identification of the homology of the
restricted complex with the restriction of the homology. -/
theorem restrictScalarsHomologyMap_def (P : SSetPair.{u}) (n : ℕ) :
    restrictScalarsHomologyMap f g P n =
      HomologicalComplex.homologyMap (restrictScalarsChainMap f g P) n ≫
        ((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
          (P.chainComplex N) :=
  (rfl)

/-- The change of coefficients on relative homology along `g : M ⟶ f^* N` is the map induced on
homology by `g` on relative chains, `Hₙ(P; M) ⟶ Hₙ(P; f^* N)`, followed by the inverse of the
identification `SSetPair.homologyMapCoefficientsIso` of `f^* Hₙ(P; N)` with `Hₙ(P; f^* N)`. -/
theorem restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv
    (P : SSetPair.{u}) (n : ℕ) :
    restrictScalarsHomologyMap f g P n =
      HomologicalComplex.homologyMap (((chainComplexFunctor _).map g).app P) n ≫
        (P.homologyMapCoefficientsIso (ModuleCat.restrictScalars f) N n).inv := by
  rw [restrictScalarsHomologyMap_def, restrictScalarsChainMap_def, homologyMapCoefficientsIso_inv,
    HomologicalComplex.homologyMap_comp, Category.assoc]

open HomologicalComplex in
/-- The change of coefficients on relative homology sends the class of a relative cycle `z` to
the restriction of the class of the relative cycle obtained by changing the coefficients of `z`. -/
@[reassoc]
theorem homologyπ_restrictScalarsHomologyMap (P : SSetPair.{u}) (n : ℕ) :
    (P.chainComplex M).homologyπ n ≫ restrictScalarsHomologyMap f g P n =
      restrictScalarsCyclesMap f g P n ≫
        (ModuleCat.restrictScalars f).map ((P.chainComplex N).homologyπ n) := by
  rw [restrictScalarsHomologyMap_def,
    homologyπ_comp_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app,
    restrictScalarsCyclesMap_def]

/-- The change of coefficients on relative homology sends the relative class of an
`(n + 1)`-simplex `s` whose faces lie in the subcomplex, with coefficients in `M`, to the relative
class of `s` with coefficients in `N`, through `g` on coefficients. -/
@[reassoc]
theorem relClass_restrictScalarsHomologyMap {P : SSetPair.{u}} {n : ℕ} (s : P.right _⦋n + 1⦌)
    (t : Fin (n + 2) → P.left _⦋n⦌) (ht : ∀ i, P.right.δ i s = P.hom.app _ (t i)) :
    SSetPair.relClass M s t ht ≫ restrictScalarsHomologyMap f g P (n + 1) =
      g ≫ (ModuleCat.restrictScalars f).map (SSetPair.relClass N s t ht) := by
  rw [SSetPair.relClass_def, SSetPair.relClass_def, Category.assoc,
    homologyπ_restrictScalarsHomologyMap, Functor.map_comp, ← Category.assoc,
    ← Category.assoc]
  congr 1
  -- Both sides are maps into the restricted cycles, which `F.map iCycles` detects.
  rw [← cancel_mono ((ModuleCat.restrictScalars f).map ((P.chainComplex N).iCycles (n + 1))),
    Category.assoc, restrictScalarsCyclesMap_iCycles,
    HomologicalComplex.liftCycles_i_assoc, Category.assoc,
    chainComplexπ_f_restrictScalarsChainMap_f, SSet.ιChainComplex_restrictScalarsChainMap_f_assoc,
    Category.assoc g, ← Functor.map_comp, ← Functor.map_comp, HomologicalComplex.liftCycles_i]

/-- The change of coefficients on relative homology commutes with the maps induced on relative
homology by maps of pairs of simplicial sets. -/
@[reassoc, elementwise]
theorem restrictScalarsHomologyMap_naturality {P Q : SSetPair.{u}} (h : P ⟶ Q) (n : ℕ) :
    SSetPair.homologyMap h M n ≫ restrictScalarsHomologyMap f g Q n =
      restrictScalarsHomologyMap f g P n ≫
        (ModuleCat.restrictScalars f).map (SSetPair.homologyMap h N n) := by
  rw [restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    Category.assoc, SSetPair.homologyMap_coefficient_naturality_assoc,
    homologyMapCoefficientsIso_inv_naturality]

/-- **A change of rings from the two naturalities of a map to the coefficients.** Let
`eM : Hₙ(P; M) ⟶ M`, `eN : Hₙ(P; N) ⟶ N` and `e' : Hₙ(P; f^* N) ⟶ f^* N` be maps such that
`e'` composed after `SSetPair.homologyMapCoefficientsIso` for the restriction of scalars along `f`
is the restriction of scalars of `eN`, and such that the map `Hₙ(P; M) ⟶ Hₙ(P; f^* N)` induced by
`g` followed by `e'` is `eM` followed by `g`. Then the change of coefficients
`Hₙ(P; M) ⟶ f^* Hₙ(P; N)` along `g`, followed by the restriction of scalars of `eN`, is `eM`
followed by `g`. -/
theorem restrictScalarsHomologyMap_comp_map_eq_of_naturality {P : SSetPair.{u}} {n : ℕ}
    {eM : P.homology M n ⟶ M} {eN : P.homology N n ⟶ N}
    {e' : P.homology ((ModuleCat.restrictScalars f).obj N) n ⟶
      (ModuleCat.restrictScalars f).obj N}
    (hF : (P.homologyMapCoefficientsIso (ModuleCat.restrictScalars f) N n).hom ≫ e' =
      (ModuleCat.restrictScalars f).map eN)
    (hg : HomologicalComplex.homologyMap (((chainComplexFunctor _).map g).app P) n ≫ e' =
      eM ≫ g) :
    restrictScalarsHomologyMap f g P n ≫ (ModuleCat.restrictScalars f).map eN = eM ≫ g := by
  rw [restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    Category.assoc, ← hF, Iso.inv_hom_id_assoc, hg]

/-- **The connecting morphism of a pair of simplicial sets commutes with a change of rings.** The
change of coefficients `Hₙ(P; M) ⟶ f^* Hₙ(P; N)` along `g : M ⟶ f^* N`, followed by the
restriction of scalars of the connecting morphism `Hₙ(P; N) ⟶ Hₘ(A; N)` to the homology of the
subcomplex `A`, is the connecting morphism with coefficients `M` followed by the change of
coefficients `SSet.restrictScalarsHomologyMap` on the homology of `A`. -/
@[reassoc]
theorem restrictScalarsHomologyMap_comp_map_homologyδ (P : SSetPair.{u}) (n m : ℕ)
    (h : m + 1 = n) :
    restrictScalarsHomologyMap f g P n ≫ (ModuleCat.restrictScalars f).map (P.homologyδ N n m h) =
      P.homologyδ M n m h ≫ SSet.restrictScalarsHomologyMap f g P.left m := by
  rw [restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    SSet.restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    ← cancel_mono (SSet.homologyMapCoefficientsIso (ModuleCat.restrictScalars f) N P.left m).hom,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, map_homologyδ_comp_homologyMapCoefficientsIso_hom, Iso.inv_hom_id_assoc,
    homologyδ_coefficient_naturality]

section Iso

variable (e : M ≅ (ModuleCat.restrictScalars f).obj N)

/-- The change of coefficients on the relative chains of a pair `P` of simplicial sets along an
isomorphism `e : M ≅ f^* N`: an isomorphism of complexes of `R`-modules `C(P; M) ≅ f^* C(P; N)`,
whose forward map is `SSetPair.restrictScalarsChainMap f e.hom P`
(`SSetPair.restrictScalarsChainIso_hom`). -/
def restrictScalarsChainIso (P : SSetPair.{u}) :
    P.chainComplex M ≅
      ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj (P.chainComplex N) :=
  ((chainComplexFunctor _).mapIso e).app P ≪≫
    (P.mapChainComplexIso (ModuleCat.restrictScalars f) N).symm

/-- The forward map of the change of coefficients on relative chains along `e` is the change of
coefficients along `e.hom`. -/
theorem restrictScalarsChainIso_hom (P : SSetPair.{u}) :
    (restrictScalarsChainIso f e P).hom = restrictScalarsChainMap f e.hom P :=
  (rfl)

end Iso

/-- The change of coefficients on relative chains along an isomorphism `g : M ⟶ f^* N` is an
isomorphism. -/
instance isIso_restrictScalarsChainMap [IsIso g] (P : SSetPair.{u}) :
    IsIso (restrictScalarsChainMap f g P) := by
  rw [← asIso_hom g, ← restrictScalarsChainIso_hom]
  infer_instance

/-- The change of coefficients on relative cycles along an isomorphism `g : M ⟶ f^* N` is an
isomorphism. -/
instance isIso_restrictScalarsCyclesMap [IsIso g] (P : SSetPair.{u}) (n : ℕ) :
    IsIso (restrictScalarsCyclesMap f g P n) := by
  rw [restrictScalarsCyclesMap_def]
  infer_instance

/-- The change of coefficients on relative homology along an isomorphism `g : M ⟶ f^* N` is an
isomorphism. -/
instance isIso_restrictScalarsHomologyMap [IsIso g] (P : SSetPair.{u}) (n : ℕ) :
    IsIso (restrictScalarsHomologyMap f g P n) := by
  rw [restrictScalarsHomologyMap_def]
  infer_instance

end RestrictScalars

section IntCast

variable (k : Type w) [Ring k]

/-- The chain map `C(P; ℤ) ⟶ F (C(P; k))` that casts the coefficients of the integral relative
chains of a pair `P` of simplicial sets to `k`, the target read as a complex of abelian groups
through the restriction of scalars `F` along `ℤ → k`: the change of coefficients
`SSetPair.restrictScalarsChainMap` along the cast `ULift ℤ → k` of integers into the restricted
`k`-module `k`. -/
def intCastChainMap (P : SSetPair.{w}) :
    P.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ)) ⟶
      ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).obj
        (P.chainComplex (ModuleCat.of k k)) :=
  restrictScalarsChainMap (algebraMap ℤ k) (N := ModuleCat.of k k)
    (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) P

variable {k}

/-- The chain map casting integral relative chains to `k` is the change of coefficients
`SSetPair.restrictScalarsChainMap` along
`ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)`,
the cast of integers into the restricted `k`-module `k`. -/
theorem intCastChainMap_def (P : SSetPair.{w}) :
    intCastChainMap k P =
      restrictScalarsChainMap (algebraMap ℤ k) (N := ModuleCat.of k k)
        (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) P :=
  (rfl)

/-- Casting the coefficients of relative chains to `k` after the quotient map from ambient
chains is casting the coefficients of the ambient chains, followed by the quotient map. -/
@[reassoc (attr := simp)]
theorem chainComplexπ_intCastChainMap (P : SSetPair.{w}) :
    P.chainComplexπ (ModuleCat.of ℤ (ULift.{w} ℤ)) ≫ intCastChainMap k P =
      SSet.intCastChainMap k P.right ≫
        ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).map
          (P.chainComplexπ (ModuleCat.of k k)) := by
  rw [intCastChainMap_def, chainComplexπ_restrictScalarsChainMap, SSet.intCastChainMap_def]

/-- `SSetPair.chainComplexπ_intCastChainMap` in degree `n`. -/
@[reassoc (attr := simp), elementwise nosimp]
theorem chainComplexπ_f_intCastChainMap_f (P : SSetPair.{w}) (n : ℕ) :
    (P.chainComplexπ (ModuleCat.of ℤ (ULift.{w} ℤ))).f n ≫ (intCastChainMap k P).f n =
      (SSet.intCastChainMap k P.right).f n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          ((P.chainComplexπ (ModuleCat.of k k)).f n) := by
  rw [intCastChainMap_def, chainComplexπ_f_restrictScalarsChainMap_f, SSet.intCastChainMap_def]

/-- Casting the coefficients of relative chains to `k` commutes with the chain maps induced by
maps of pairs of simplicial sets. -/
@[reassoc, elementwise]
theorem chainComplexMap_f_intCastChainMap {P Q : SSetPair.{w}} (h : P ⟶ Q) (n : ℕ) :
    (SSetPair.chainComplexMap h (ModuleCat.of ℤ (ULift.{w} ℤ))).f n ≫
        (intCastChainMap k Q).f n =
      (intCastChainMap k P).f n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          ((SSetPair.chainComplexMap h (ModuleCat.of k k)).f n) := by
  rw [intCastChainMap_def, intCastChainMap_def, chainComplexMap_f_restrictScalarsChainMap]

/-- **Casting integral relative chains through `ULift ℤ`.** Casting the coefficients of integral
relative chains to the ring `ULift ℤ` and then changing them along a ring homomorphism
`f : ULift ℤ →+* k` is casting them to `k`, once the two restrictions of scalars, along `ℤ → k`
and along `ℤ → ULift ℤ` followed by `f`, are identified (Mathlib's
`ModuleCat.restrictScalarsComp'App`). -/
theorem intCastChainMap_f_comp_restrictScalarsComp'App_hom (f : ULift.{w} ℤ →+* k)
    (P : SSetPair.{w}) (n : ℕ) :
    (intCastChainMap k P).f n ≫
        (ModuleCat.restrictScalarsComp'App (algebraMap ℤ (ULift.{w} ℤ)) f (algebraMap ℤ k)
          (RingHom.ext_int _ _) ((P.chainComplex (ModuleCat.of k k)).X n)).hom =
      (intCastChainMap (ULift.{w} ℤ) P).f n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ (ULift.{w} ℤ))).map
          ((restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f) P).f n) := by
  refine (cancel_epi ((P.chainComplexπ (ModuleCat.of ℤ (ULift.{w} ℤ))).f n)).1 ?_
  rw [chainComplexπ_f_intCastChainMap_f_assoc, chainComplexπ_f_intCastChainMap_f_assoc,
    ModuleCat.restrictScalarsComp'App_hom_naturality, ← Category.assoc,
    SSet.intCastChainMap_f_comp_restrictScalarsComp'App_hom, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, chainComplexπ_f_restrictScalarsChainMap_f]

/-- Casting the coefficients of an integral relative chain `c` to the ring `ULift ℤ` and then
changing them along a ring homomorphism `f : ULift ℤ →+* k` gives `c` with its coefficients cast
to `k`. -/
theorem restrictScalarsChainMap_f_intCastChainMap_f (f : ULift.{w} ℤ →+* k) (P : SSetPair.{w})
    {n : ℕ} (c : (P.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).X n) :
    (restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f) P).f n
        ((intCastChainMap (ULift.{w} ℤ) P).f n c) = (intCastChainMap k P).f n c :=
  (ConcreteCategory.congr_hom (intCastChainMap_f_comp_restrictScalarsComp'App_hom f P n) c).symm

variable (k) in
/-- The map `Z_n(P; ℤ) ⟶ F (Z_n(P; k))` that casts the coefficients of the integral relative
`n`-cycles of a pair `P` of simplicial sets to `k`, the target read as an abelian group through
the restriction of scalars `F` along `ℤ → k`: the change of coefficients
`SSetPair.restrictScalarsCyclesMap` along the cast `ULift ℤ → k` of integers into the restricted
`k`-module `k`. -/
def intCastCyclesMap (P : SSetPair.{w}) (n : ℕ) :
    (P.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).cycles n ⟶
      (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).obj
        ((P.chainComplex (ModuleCat.of k k)).cycles n) :=
  restrictScalarsCyclesMap (algebraMap ℤ k) (N := ModuleCat.of k k)
    (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) P n

/-- The map casting integral relative cycles to `k` is the change of coefficients
`SSetPair.restrictScalarsCyclesMap` along
`ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)`. -/
theorem intCastCyclesMap_def (P : SSetPair.{w}) (n : ℕ) :
    intCastCyclesMap k P n =
      restrictScalarsCyclesMap (algebraMap ℤ k) (N := ModuleCat.of k k)
        (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) P n :=
  (rfl)

/-- The underlying relative chain of an integral relative cycle cast to `k` is the underlying
relative chain cast to `k`. -/
@[reassoc, elementwise nosimp]
theorem intCastCyclesMap_iCycles (P : SSetPair.{w}) (n : ℕ) :
    intCastCyclesMap k P n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          ((P.chainComplex (ModuleCat.of k k)).iCycles n) =
      (P.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).iCycles n ≫
        (intCastChainMap k P).f n := by
  rw [intCastCyclesMap_def, restrictScalarsCyclesMap_iCycles, intCastChainMap_def]

/-- **Every relative cycle over `ULift ℤ` is integral.** Every relative `n`-cycle `z` of a pair
`P` with coefficients in the ring `ULift ℤ` is, as a chain, the cast of an integral relative
`n`-cycle, since the cast of integers into `ULift ℤ` is bijective. -/
theorem exists_intCastChainMap_f_iCycles_eq (P : SSetPair.{w}) (n : ℕ)
    (z : (P.chainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).cycles n) :
    ∃ z' : (P.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).cycles n,
      (intCastChainMap (ULift.{w} ℤ) P).f n
          ((P.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).iCycles n z') =
        (P.chainComplex (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))).iCycles n z := by
  -- The cast of integral relative cycles to `ULift ℤ` is an isomorphism, so it is bijective,
  -- read in the restriction of scalars of the cycles over `ULift ℤ`.
  have : IsIso (intCastCyclesMap (ULift.{w} ℤ) P n) := by
    rw [intCastCyclesMap_def]
    infer_instance
  obtain ⟨z', hz'⟩ :=
    (ConcreteCategory.bijective_of_isIso (intCastCyclesMap (ULift.{w} ℤ) P n)).2 z
  refine ⟨z', ?_⟩
  rw [← intCastCyclesMap_iCycles_apply, hz']
  -- The restriction of scalars of `iCycles` is `iCycles` on elements; its evaluation lemma is
  -- stated for the carrier of the restriction, which `rw` does not match here.
  exact ModuleCat.restrictScalars.map_apply ..

variable (k) in
/-- The map `Hₙ(P; ℤ) ⟶ F (Hₙ(P; k))` that casts integral relative homology classes of a pair `P`
of simplicial sets to `k`, the target read as an abelian group through the restriction of scalars
`F` along `ℤ → k`: the change of coefficients `SSetPair.restrictScalarsHomologyMap` along the
cast `ULift ℤ → k` of integers into the restricted `k`-module `k`. -/
def intCastHomologyMap (P : SSetPair.{w}) (n : ℕ) :
    P.homology (ModuleCat.of ℤ (ULift.{w} ℤ)) n ⟶
      (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).obj (P.homology (ModuleCat.of k k) n) :=
  restrictScalarsHomologyMap (algebraMap ℤ k) (N := ModuleCat.of k k)
    (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) P n

/-- The map casting integral relative homology to `k` is the change of coefficients
`SSetPair.restrictScalarsHomologyMap` along
`ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)`. -/
theorem intCastHomologyMap_def (P : SSetPair.{w}) (n : ℕ) :
    intCastHomologyMap k P n =
      restrictScalarsHomologyMap (algebraMap ℤ k) (N := ModuleCat.of k k)
        (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) P n :=
  (rfl)

/-- The map casting integral relative homology to `k` sends the class of an integral relative
cycle `z` to the restriction of the class of `z` with its coefficients cast to `k`. -/
@[reassoc, elementwise nosimp]
theorem homologyπ_intCastHomologyMap (P : SSetPair.{w}) (n : ℕ) :
    (P.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).homologyπ n ≫ intCastHomologyMap k P n =
      intCastCyclesMap k P n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          ((P.chainComplex (ModuleCat.of k k)).homologyπ n) := by
  rw [intCastHomologyMap_def, homologyπ_restrictScalarsHomologyMap, intCastCyclesMap_def]

/-- If the cast to `k` of the underlying chain of an integral relative cycle `z` is the underlying
chain of a relative cycle `c` over `k`, then the map casting integral relative homology to `k`
sends the class of `z` to the class of `c`. -/
theorem intCastHomologyMap_homologyπ_of_intCastChainMap_f_iCycles_eq {P : SSetPair.{w}} {n : ℕ}
    {z : (P.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).cycles n}
    {c : (P.chainComplex (ModuleCat.of k k)).cycles n}
    (h : (intCastChainMap k P).f n ((P.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).iCycles n z) =
      (P.chainComplex (ModuleCat.of k k)).iCycles n c) :
    intCastHomologyMap k P n ((P.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).homologyπ n z) =
      (P.chainComplex (ModuleCat.of k k)).homologyπ n c := by
  refine (homologyπ_intCastHomologyMap_apply P n z).trans
    ((ModuleCat.restrictScalars.map_apply _ _ _).trans (congrArg _ ?_))
  refine HomologicalComplex.moduleCat_iCycles_injective (P.chainComplex (ModuleCat.of k k)) n ?_
  rw [← h]
  exact (ModuleCat.restrictScalars.map_apply _ _ _).symm.trans
    (intCastCyclesMap_iCycles_apply (k := k) P n z)

/-- The map casting integral relative homology to `k` sends the integral relative class of an
`(n + 1)`-simplex `s` whose faces lie in the subcomplex to the relative class of `s` over `k`,
through the cast of integers to `k` on coefficients. -/
@[reassoc]
theorem relClass_intCastHomologyMap {P : SSetPair.{w}} {n : ℕ} (s : P.right _⦋n + 1⦌)
    (t : Fin (n + 2) → P.left _⦋n⦌) (ht : ∀ i, P.right.δ i s = P.hom.app _ (t i)) :
    SSetPair.relClass (ModuleCat.of ℤ (ULift.{w} ℤ)) s t ht ≫ intCastHomologyMap k P (n + 1) =
      ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k) ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          (SSetPair.relClass (ModuleCat.of k k) s t ht) := by
  rw [intCastHomologyMap_def, relClass_restrictScalarsHomologyMap]

/-- Casting integral relative homology to `k` commutes with the maps induced on relative homology
by maps of pairs of simplicial sets. -/
@[reassoc, elementwise]
theorem intCastHomologyMap_naturality {P Q : SSetPair.{w}} (h : P ⟶ Q) (n : ℕ) :
    SSetPair.homologyMap h (ModuleCat.of ℤ (ULift.{w} ℤ)) n ≫ intCastHomologyMap k Q n =
      intCastHomologyMap k P n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          (SSetPair.homologyMap h (ModuleCat.of k k) n) := by
  rw [intCastHomologyMap_def, intCastHomologyMap_def, restrictScalarsHomologyMap_naturality]

/-- **Casting a relative class to `k`, read through maps to the coefficients.** Let
`eℤ : Hₙ(P; ℤ) ⟶ ULift ℤ` and `ek : Hₙ(P; k) ⟶ k` be maps whose square with the change of
coefficients along the cast of integers `ULift ℤ → k` commutes. Then `ek` sends a class `z`
cast to `k` (`SSetPair.intCastHomologyMap`) to the integer `eℤ z` cast to `k`. -/
theorem apply_intCastHomologyMap_eq_intCast {P : SSetPair.{w}} {n : ℕ}
    {eℤ : P.homology (ModuleCat.of ℤ (ULift.{w} ℤ)) n ⟶ ModuleCat.of ℤ (ULift.{w} ℤ)}
    {ek : P.homology (ModuleCat.of k k) n ⟶ ModuleCat.of k k}
    (h : restrictScalarsHomologyMap (algebraMap ℤ k) (N := ModuleCat.of k k)
        (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) P n ≫
          (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map ek =
        eℤ ≫ ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k))
    (z : (P.homology (ModuleCat.of ℤ (ULift.{w} ℤ)) n : ModuleCat.{w} ℤ)) :
    ek (intCastHomologyMap k P n z) = ((eℤ z).down : k) := by
  have h' := ConcreteCategory.congr_hom h z
  rw [← intCastHomologyMap_def] at h'
  refine ((ConcreteCategory.comp_apply _ _ _).symm.trans h').trans
    ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  -- The goal is an equation in the carrier of the restriction of scalars, which has no `Ring`
  -- instance: elaborate the two lemmas without the goal as expected type, so that the cast in
  -- `eq_intCast` is the one of `k`.
  exact ((ModuleCat.uliftUnitToRestrictScalarsMax_apply _ _).trans
    (eq_intCast (algebraMap ℤ k) _) :)

end IntCast

end SSetPair

end
