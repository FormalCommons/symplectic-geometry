/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import SymplecticGeometry.Algebra.Category.ModuleCat.RestrictScalars
public import SymplecticGeometry.Algebra.Homology.Additive
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Change of coefficients on simplicial chains along restriction of scalars

Let `f : R →+* S` be a ring homomorphism, `M` an `R`-module, `N` an `S`-module and
`g : M ⟶ f^* N` an `R`-linear map into `N` with scalars restricted along `f`. For a simplicial set
`X`, the map `g` on coefficients induces a map of complexes of `R`-modules
`C(X; M) ⟶ f^* C(X; N)`, `∑ mᵢ xᵢ ↦ ∑ g(mᵢ) xᵢ`. The typical case is `ℤ → ℝ`, which turns an
integral chain into a real one. The rings `R` and `S` may live in universes other than that of the
modules and of the simplicial sets.

## Main declarations

* `SSet.restrictScalarsChainMap f g X`: the chain map `C(X; M) ⟶ f^* C(X; N)` induced by `g`.
* `SSet.ιChainComplex_restrictScalarsChainMap_f`, `SSet.restrictScalarsChainMap_f_ιChainComplex`:
  it sends the simplex `x` with coefficient `m` to `x` with coefficient `g m`.
* `SSet.chainComplexMap_f_restrictScalarsChainMap`: it commutes with the chain maps induced by
  maps of simplicial sets.
* `SSet.restrictScalarsCyclesMap f g X n`: the induced map on cycles,
  `HomologicalComplex.cyclesMapInto` for the chain map above, which
  `SSet.restrictScalarsCyclesMap_iCycles` relates to the map on chains.
* `SSet.restrictScalarsHomologyMap f g X n`: the induced map `Hₙ(X; M) ⟶ f^* Hₙ(X; N)` on
  homology, with `SSet.homologyπ_restrictScalarsHomologyMap` on classes of cycles, and
  `SSet.restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv`, which
  writes it as the coefficient map of `g` followed by `SSet.homologyMapCoefficientsIso`.
  `SSet.restrictScalarsHomologyMap_naturality` says that it commutes with the maps induced on
  homology by maps of simplicial sets.
  `SSet.restrictScalarsHomologyMap_comp_map_eq_of_naturality`: maps `Hₙ(X; -) ⟶ -` to the
  coefficients, at `M`, `N` and `f^* N`, that commute with the map induced by `g` and with
  `SSet.homologyMapCoefficientsIso` also commute with the change of coefficients along `g`.
* `SSet.restrictScalarsChainIso f e X`: for an isomorphism `e : M ≅ f^* N`, the isomorphism
  `C(X; M) ≅ f^* C(X; N)` whose forward map is `SSet.restrictScalarsChainMap f e.hom X`, with
  `SSet.ιChainComplex_restrictScalarsChainIso_hom_f` and
  `SSet.map_ιChainComplex_restrictScalarsChainIso_inv_f` on simplices. Hence the change of
  coefficients along a map `g` that is an isomorphism is an isomorphism of complexes (the instance
  `SSet.isIso_restrictScalarsChainMap`), and so is its map on cycles (the instance
  `SSet.isIso_restrictScalarsCyclesMap`).
* `SSet.intCastChainMap k S : C(S; ℤ) ⟶ F (C(S; k))`: for a ring `k` and `F` the
  restriction of scalars along `ℤ → k`, the chain map that casts the coefficients of the
  integral chains of `S` to `k`, the change of coefficients along the cast of integers
  `ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)`. Integral chains have coefficients
  `ModuleCat.of ℤ (ULift.{w} ℤ)`, where `S : SSet.{w}` and `k : Type w` live in one
  universe `w`, which may be any universe. On simplices it is
  `SSet.ιChainComplex_intCastChainMap_f`, on an element `SSet.intCastChainMap_f_ιChainComplex`,
  and followed by a cochain `SSet.intCastChainMap_f_comp_apply`.
  `SSet.intCastChainMap_f_comp_restrictScalarsComp'App_hom` says that casting to `ULift ℤ` and then
  changing coefficients along a ring homomorphism `f : ULift ℤ →+* k` is casting to `k`.
* `SSet.intCastCyclesMap k S n : Z_n(S; ℤ) ⟶ F (Z_n(S; k))`: the induced map on cycles, which
  `SSet.intCastCyclesMap_iCycles` relates to `SSet.intCastChainMap`.
* `SSet.intCastHomologyMap k S n : Hₙ(S; ℤ) ⟶ F (Hₙ(S; k))`: the induced map on homology, with
  `SSet.homologyπ_intCastHomologyMap` on classes of cycles and
  `SSet.intCastHomologyMap_naturality` for maps of simplicial sets.
  `SSet.apply_intCastHomologyMap_eq_intCast` reads it through maps `Hₙ(S; ℤ) ⟶ ULift ℤ` and
  `Hₙ(S; k) ⟶ k` that commute with it: the class cast to `k` goes to the integer cast to `k`.

## Implementation notes

The chain map is the map induced by `g` on chain complexes, followed by the inverse of Mathlib's
`SSet.chainComplexFunctorObjCompMapIso`, which identifies the chains with coefficients `f^* N`
with the restriction of scalars of the chains with coefficients `N`.

These maps adapt Tau Ceti's maps for singular chains of a space to simplicial sets:
`SSet.restrictScalarsChainMap` follows `TopCat.restrictScalarsChainMap`, and
`SSet.restrictScalarsHomologyMap`,
`SSet.restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv`,
`SSet.homologyπ_restrictScalarsHomologyMap` and `SSet.restrictScalarsHomologyMap_naturality`
follow `TopCat.restrictScalarsHomologyMap`, `TopCat.restrictScalarsHomologyMap_eq`,
`TopCat.homologyπ_restrictScalarsHomologyMap` and `TopCat.restrictScalarsHomologyMap_naturality`,
with
`SSet.restrictScalarsChainMap` in place of `TopCat.restrictScalarsChainMap`. Tau Ceti defines the
map on homology as the coefficient map followed by the inverse comparison and proves the form
through `homologyMap` of the chain map; here the definition and the lemma are the other way round.
-/

public section

noncomputable section

universe u v w

open CategoryTheory AlgebraicTopology
open scoped Simplicial

namespace SSet

variable {R : Type v} {S : Type w} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{u} R}
  {N : ModuleCat.{u} S} (g : M ⟶ (ModuleCat.restrictScalars f).obj N)

/-- The change of coefficients on simplicial chains along `g : M ⟶ f^* N`,
`∑ mᵢ xᵢ ↦ ∑ g(mᵢ) xᵢ`: a map of complexes of `R`-modules from the chains of `X` with
coefficients in `M` to the chains of `X` with coefficients in `N`, with scalars restricted
along `f`. -/
def restrictScalarsChainMap (X : SSet.{u}) :
    X.chainComplex M ⟶
      ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj (X.chainComplex N) :=
  ((chainComplexFunctor _).map g).app X ≫
    (chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars f) N).inv.app X

/-- The change of coefficients along `g` is the map induced by `g` on chain complexes, followed
by the inverse of the identification of the chains with coefficients `f^* N` with the
restriction of scalars of the chains with coefficients `N`. -/
theorem restrictScalarsChainMap_def (X : SSet.{u}) :
    restrictScalarsChainMap f g X =
      ((chainComplexFunctor _).map g).app X ≫
        (chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars f) N).inv.app X :=
  (rfl)

/-- The change of coefficients along `g` sends the summand of a simplex `x` to the summand
of `x`, through `g` on coefficients. -/
@[reassoc (attr := simp)]
theorem ιChainComplex_restrictScalarsChainMap_f (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (restrictScalarsChainMap f g X).f n =
      g ≫ (ModuleCat.restrictScalars f).map (X.ιChainComplex x) := by
  rw [restrictScalarsChainMap_def, HomologicalComplex.comp_f,
    ιChainComplex_chainComplexFunctor_map_app_f_assoc,
    ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f]

/-- The change of coefficients along `g` sends the simplex `x` with coefficient `m` to `x` with
coefficient `g m`. -/
theorem restrictScalarsChainMap_f_ιChainComplex (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) (m : M) :
    ((restrictScalarsChainMap f g X).f n).hom ((X.ιChainComplex (R := M) x).hom m) =
      (X.ιChainComplex (R := N) x).hom (g.hom m) := by
  rw [← ModuleCat.comp_apply, ιChainComplex_restrictScalarsChainMap_f, ModuleCat.comp_apply,
    ModuleCat.restrictScalars.map_apply]

/-- The change of coefficients along `g` commutes with the chain maps induced by maps of
simplicial sets. -/
@[reassoc, elementwise]
theorem chainComplexMap_f_restrictScalarsChainMap {X Y : SSet.{u}} (h : X ⟶ Y) (n : ℕ) :
    (chainComplexMap h M).f n ≫ (restrictScalarsChainMap f g Y).f n =
      (restrictScalarsChainMap f g X).f n ≫
        (ModuleCat.restrictScalars f).map ((chainComplexMap h N).f n) := by
  refine chainComplex_hom_ext fun x ↦ ?_
  rw [ι_chainComplexMap_f_assoc, ιChainComplex_restrictScalarsChainMap_f,
    ιChainComplex_restrictScalarsChainMap_f_assoc, ← Functor.map_comp, ι_chainComplexMap_f]

/-- The change of coefficients along `g` on cycles: a cycle of `X` with coefficients in `M` goes
to the cycle of `X` with coefficients in `N`, with scalars restricted along `f`, that has the same
simplices and the coefficients changed by `g`. -/
def restrictScalarsCyclesMap (X : SSet.{u}) (n : ℕ) :
    (X.chainComplex M).cycles n ⟶
      (ModuleCat.restrictScalars f).obj ((X.chainComplex N).cycles n) :=
  HomologicalComplex.cyclesMapInto (ModuleCat.restrictScalars f)
    (restrictScalarsChainMap f g X) n

/-- The change of coefficients along `g` on cycles is the map on cycles of the change of
coefficients on chains, followed by the identification of the cycles of the restricted complex
with the restriction of the cycles. -/
theorem restrictScalarsCyclesMap_def (X : SSet.{u}) (n : ℕ) :
    restrictScalarsCyclesMap f g X n =
      HomologicalComplex.cyclesMapInto (ModuleCat.restrictScalars f)
        (restrictScalarsChainMap f g X) n :=
  (rfl)

/-- The underlying chain of the change of coefficients of a cycle is the change of coefficients
of its underlying chain. -/
@[reassoc (attr := simp), elementwise nosimp]
theorem restrictScalarsCyclesMap_iCycles (X : SSet.{u}) (n : ℕ) :
    restrictScalarsCyclesMap f g X n ≫
        (ModuleCat.restrictScalars f).map ((X.chainComplex N).iCycles n) =
      (X.chainComplex M).iCycles n ≫ (restrictScalarsChainMap f g X).f n := by
  rw [restrictScalarsCyclesMap_def, HomologicalComplex.cyclesMapInto_iCycles]

open HomologicalComplex in
/-- The change of coefficients on the homology of a simplicial set `X` along `g : M ⟶ f^* N`:
the map `Hₙ(X; M) ⟶ f^* Hₙ(X; N)` induced by `SSet.restrictScalarsChainMap`, followed by the
identification of the homology of the restricted complex with the restriction of the homology. -/
def restrictScalarsHomologyMap (X : SSet.{u}) (n : ℕ) :
    X.homology M n ⟶ (ModuleCat.restrictScalars f).obj (X.homology N n) :=
  homologyMap (restrictScalarsChainMap f g X) n ≫
    ((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
      (X.chainComplex N)

open HomologicalComplex in
/-- The change of coefficients on homology is the map induced on homology by the change of
coefficients on chains, followed by the identification of the homology of the restricted complex
with the restriction of the homology. -/
theorem restrictScalarsHomologyMap_def (X : SSet.{u}) (n : ℕ) :
    restrictScalarsHomologyMap f g X n =
      homologyMap (restrictScalarsChainMap f g X) n ≫
        ((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
          (X.chainComplex N) :=
  (rfl)

/-- The change of coefficients on homology along `g : M ⟶ f^* N` is the map induced on homology
by `g` on chains, `Hₙ(X; M) ⟶ Hₙ(X; f^* N)`, followed by the inverse of the identification
`SSet.homologyMapCoefficientsIso` of `f^* Hₙ(X; N)` with `Hₙ(X; f^* N)`. -/
theorem restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv
    (X : SSet.{u}) (n : ℕ) :
    restrictScalarsHomologyMap f g X n =
      HomologicalComplex.homologyMap (((chainComplexFunctor _).map g).app X) n ≫
        (homologyMapCoefficientsIso (ModuleCat.restrictScalars f) N X n).inv := by
  rw [restrictScalarsHomologyMap_def, restrictScalarsChainMap_def, homologyMapCoefficientsIso_inv,
    HomologicalComplex.homologyMap_comp, Category.assoc]

open HomologicalComplex in
/-- The change of coefficients on homology sends the class of a cycle `z` to the restriction of
the class of the cycle obtained by changing the coefficients of `z`. -/
@[reassoc]
theorem homologyπ_restrictScalarsHomologyMap (X : SSet.{u}) (n : ℕ) :
    (X.chainComplex M).homologyπ n ≫ restrictScalarsHomologyMap f g X n =
      restrictScalarsCyclesMap f g X n ≫
        (ModuleCat.restrictScalars f).map ((X.chainComplex N).homologyπ n) := by
  rw [restrictScalarsHomologyMap_def,
    homologyπ_comp_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app,
    restrictScalarsCyclesMap_def]

/-- The change of coefficients on homology commutes with the maps induced on homology by maps of
simplicial sets. -/
@[reassoc, elementwise]
theorem restrictScalarsHomologyMap_naturality {X Y : SSet.{u}} (h : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap h M n ≫ restrictScalarsHomologyMap f g Y n =
      restrictScalarsHomologyMap f g X n ≫
        (ModuleCat.restrictScalars f).map (SSet.homologyMap h N n) := by
  rw [restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    Category.assoc, homologyMap_coefficient_naturality_assoc,
    homologyMapCoefficientsIso_inv_naturality]

/-- **A change of rings from the two naturalities of a map to the coefficients.** Let
`eM : Hₙ(X; M) ⟶ M`, `eN : Hₙ(X; N) ⟶ N` and `e' : Hₙ(X; f^* N) ⟶ f^* N` be maps such that
`e'` composed after `SSet.homologyMapCoefficientsIso` for the restriction of scalars along `f` is
the restriction of scalars of `eN`, and such that the map `Hₙ(X; M) ⟶ Hₙ(X; f^* N)` induced by
`g` followed by `e'` is `eM` followed by `g`. Then the change of coefficients
`Hₙ(X; M) ⟶ f^* Hₙ(X; N)` along `g`, followed by the restriction of scalars of `eN`, is `eM`
followed by `g`. -/
theorem restrictScalarsHomologyMap_comp_map_eq_of_naturality {X : SSet.{u}} {n : ℕ}
    {eM : X.homology M n ⟶ M} {eN : X.homology N n ⟶ N}
    {e' : X.homology ((ModuleCat.restrictScalars f).obj N) n ⟶
      (ModuleCat.restrictScalars f).obj N}
    (hF : (homologyMapCoefficientsIso (ModuleCat.restrictScalars f) N X n).hom ≫ e' =
      (ModuleCat.restrictScalars f).map eN)
    (hg : HomologicalComplex.homologyMap (((chainComplexFunctor _).map g).app X) n ≫ e' =
      eM ≫ g) :
    restrictScalarsHomologyMap f g X n ≫ (ModuleCat.restrictScalars f).map eN = eM ≫ g := by
  rw [restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    Category.assoc, ← hF, Iso.inv_hom_id_assoc, hg]

section Iso

variable (e : M ≅ (ModuleCat.restrictScalars f).obj N)

/-- The change of coefficients along an isomorphism `e : M ≅ f^* N`: an isomorphism of
complexes of `R`-modules from the chains of `X` with coefficients in `M` to the chains of `X`
with coefficients in `N`, with scalars restricted along `f`. -/
def restrictScalarsChainIso (X : SSet.{u}) :
    X.chainComplex M ≅
      ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj (X.chainComplex N) :=
  ((chainComplexFunctor _).mapIso e).app X ≪≫
    (chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars f) N).symm.app X

/-- The change of coefficients along `e` is the isomorphism induced by `e` on chain complexes,
followed by the inverse of the identification of the chains with coefficients `f^* N` with the
restriction of scalars of the chains with coefficients `N`. -/
theorem restrictScalarsChainIso_def (X : SSet.{u}) :
    restrictScalarsChainIso f e X =
      ((chainComplexFunctor _).mapIso e).app X ≪≫
        (chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars f) N).symm.app X :=
  (rfl)

/-- The forward map of the change of coefficients along `e` is the change of coefficients
along `e.hom`. -/
theorem restrictScalarsChainIso_hom (X : SSet.{u}) :
    (restrictScalarsChainIso f e X).hom = restrictScalarsChainMap f e.hom X :=
  (rfl)

/-- The change of coefficients along `e` sends the summand of a simplex `x` to the summand
of `x`, through `e` on coefficients. -/
@[reassoc (attr := simp)]
theorem ιChainComplex_restrictScalarsChainIso_hom_f (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (restrictScalarsChainIso f e X).hom.f n =
      e.hom ≫ (ModuleCat.restrictScalars f).map (X.ιChainComplex x) := by
  rw [restrictScalarsChainIso_hom, ιChainComplex_restrictScalarsChainMap_f]

/-- The inverse of the change of coefficients along `e` sends the restricted summand of a
simplex `x` to the summand of `x`, through `e⁻¹` on coefficients. -/
@[reassoc (attr := simp), elementwise]
theorem map_ιChainComplex_restrictScalarsChainIso_inv_f (X : SSet.{u}) {n : ℕ}
    (x : X _⦋n⦌) :
    (ModuleCat.restrictScalars f).map (X.ιChainComplex x) ≫
        (restrictScalarsChainIso f e X).inv.f n =
      e.inv ≫ X.ιChainComplex x := by
  rw [← cancel_epi e.hom, ← ιChainComplex_restrictScalarsChainIso_hom_f_assoc,
    ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f, Category.comp_id,
    e.hom_inv_id_assoc]

/-- The change of coefficients along `e` sends the simplex `x` with coefficient `m` to `x`
with coefficient `e m`. -/
theorem restrictScalarsChainIso_hom_f_ιChainComplex (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌)
    (m : M) :
    ((restrictScalarsChainIso f e X).hom.f n).hom ((X.ιChainComplex (R := M) x).hom m) =
      (X.ιChainComplex (R := N) x).hom (e.hom.hom m) := by
  rw [restrictScalarsChainIso_hom, restrictScalarsChainMap_f_ιChainComplex]

/-- The inverse of the change of coefficients along `e` sends the simplex `x` with
coefficient `m` to `x` with coefficient `e⁻¹ m`. -/
theorem restrictScalarsChainIso_inv_f_ιChainComplex (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌)
    (m : N) :
    ((restrictScalarsChainIso f e X).inv.f n).hom ((X.ιChainComplex (R := N) x).hom m) =
      (X.ιChainComplex (R := M) x).hom (e.inv.hom m) :=
  -- The coefficient `m` is read in `f^* N`, whose carrier is that of `N`.
  map_ιChainComplex_restrictScalarsChainIso_inv_f_apply f e X x m

/-- The change of coefficients on simplicial chains along an isomorphism `g : M ⟶ f^* N` is an
isomorphism of complexes. -/
instance isIso_restrictScalarsChainMap [IsIso g] (X : SSet.{u}) :
    IsIso (restrictScalarsChainMap f g X) := by
  rw [← asIso_hom g, ← restrictScalarsChainIso_hom]
  infer_instance

/-- The change of coefficients on cycles along an isomorphism `g : M ⟶ f^* N` is an
isomorphism. -/
instance isIso_restrictScalarsCyclesMap [IsIso g] (X : SSet.{u}) (n : ℕ) :
    IsIso (restrictScalarsCyclesMap f g X n) := by
  rw [restrictScalarsCyclesMap_def]
  infer_instance

end Iso

section IntCast

variable (k : Type w) [Ring k]

/-- The chain map `C(S; ℤ) ⟶ F (C(S; k))` that casts the coefficients of the integral chains of
a simplicial set `S` to `k`, the target read as a complex of abelian groups through the
restriction of scalars `F` along `ℤ → k`: the change of coefficients
`SSet.restrictScalarsChainMap` along the cast `ULift ℤ → k` of integers into the restricted
`k`-module `k`. -/
def intCastChainMap (S : SSet.{w}) :
    S.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ)) ⟶
      ((ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).mapHomologicalComplex _).obj
        (S.chainComplex (ModuleCat.of k k)) :=
  SSet.restrictScalarsChainMap (algebraMap ℤ k) (N := ModuleCat.of k k)
    (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) S

variable {k} in
/-- The chain map casting integral chains to `k` is the change of coefficients
`SSet.restrictScalarsChainMap` along
`ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)`,
the cast of integers into the restricted `k`-module `k`. -/
theorem intCastChainMap_def (S : SSet.{w}) :
    intCastChainMap k S =
      SSet.restrictScalarsChainMap (algebraMap ℤ k) (N := ModuleCat.of k k)
        (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) S :=
  (rfl)

variable {k} in
/-- The chain map casting integral chains to `k` keeps each simplex and casts its coefficient
to `k`. -/
@[reassoc (attr := simp)]
theorem ιChainComplex_intCastChainMap_f (S : SSet.{w}) {n : ℕ} (σ : S _⦋n⦌) :
    S.ιChainComplex σ ≫ (intCastChainMap k S).f n =
      ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k) ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          (S.ιChainComplex (R := ModuleCat.of k k) σ) := by
  rw [intCastChainMap_def, SSet.ιChainComplex_restrictScalarsChainMap_f]

variable {k} in
/-- The chain map casting integral chains to `k` sends the simplex `σ` with integral coefficient
`a` to `σ` with coefficient `a` cast to `k`. -/
theorem intCastChainMap_f_ιChainComplex (S : SSet.{w}) {n : ℕ} (σ : S _⦋n⦌)
    (a : ULift.{w} ℤ) :
    (intCastChainMap k S).f n (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{w} ℤ)) σ a) =
      S.ιChainComplex (R := ModuleCat.of k k) σ (a.down : k) := by
  rw [intCastChainMap_def, SSet.restrictScalarsChainMap_f_ιChainComplex,
    ModuleCat.uliftUnitToRestrictScalarsMax_apply, eq_intCast]

variable {k} in
/-- Casting coefficients to `k` commutes with the chain maps induced by maps of simplicial sets. -/
@[reassoc, elementwise]
theorem chainComplexMap_f_intCastChainMap {S T : SSet.{w}} (j : S ⟶ T) (n : ℕ) :
    (SSet.chainComplexMap j (ModuleCat.of ℤ (ULift.{w} ℤ))).f n ≫
        (intCastChainMap k T).f n =
      (intCastChainMap k S).f n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          ((SSet.chainComplexMap j (ModuleCat.of k k)).f n) := by
  rw [intCastChainMap_def, intCastChainMap_def, SSet.chainComplexMap_f_restrictScalarsChainMap]

variable {k} in
/-- **Casting integral chains through `ULift ℤ`.** Casting the coefficients of integral chains to
the ring `ULift ℤ` and then changing them along a ring homomorphism `f : ULift ℤ →+* k` is
casting them to `k`, once the two restrictions of scalars, along `ℤ → k` and along
`ℤ → ULift ℤ` followed by `f`, are identified (Mathlib's `ModuleCat.restrictScalarsComp'App`).
Both sides send `σ` with coefficient `a` to `σ` with coefficient `(a.down : k)`. -/
theorem intCastChainMap_f_comp_restrictScalarsComp'App_hom (f : ULift.{w} ℤ →+* k)
    (S : SSet.{w}) (n : ℕ) :
    (intCastChainMap k S).f n ≫
        (ModuleCat.restrictScalarsComp'App (algebraMap ℤ (ULift.{w} ℤ)) f (algebraMap ℤ k)
          (RingHom.ext_int _ _) ((S.chainComplex (ModuleCat.of k k)).X n)).hom =
      (intCastChainMap (ULift.{w} ℤ) S).f n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ (ULift.{w} ℤ))).map
          ((restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f) S).f n) := by
  refine chainComplex_hom_ext fun σ ↦ ?_
  rw [ιChainComplex_intCastChainMap_f_assoc, ιChainComplex_intCastChainMap_f_assoc,
    ModuleCat.restrictScalarsComp'App_hom_naturality, ← Functor.map_comp,
    ιChainComplex_restrictScalarsChainMap_f, Functor.map_comp, ← Category.assoc,
    ← Category.assoc]
  congr 1
  ext a
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  -- The evaluation lemmas of these maps are stated for the underlying types, which `rw` does not
  -- identify with the carriers of the restrictions of scalars here.
  erw [ModuleCat.restrictScalarsComp'App_hom_apply,
    ModuleCat.restrictScalars.map_apply (algebraMap ℤ (ULift.{w} ℤ)),
    ModuleCat.uliftUnitToRestrictScalarsMax_apply (algebraMap ℤ k),
    ModuleCat.uliftUnitToRestrictScalarsMax_apply (algebraMap ℤ (ULift.{w} ℤ)),
    ModuleCat.unitToRestrictScalars_apply]
  rw [eq_intCast, eq_intCast, map_intCast]

variable {k} in
/-- Casting the coefficients of an integral chain to `k` and then applying a `k`-linear map `φ`
on chains with coefficients in `k`, read as abelian groups: the simplex `σ` with coefficient `a`
goes to `a φ(σ)`. -/
theorem intCastChainMap_f_comp_apply (S : SSet.{w}) {n : ℕ}
    (σ : S _⦋n⦌) (φ : (S.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k k)
    (a : ULift.{w} ℤ) :
    ((intCastChainMap k S).f n ≫ (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map φ ≫
        (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).hom)
        (S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{w} ℤ)) σ a) =
      (a.down : k) * φ (S.ιChainComplex (R := ModuleCat.of k k) σ 1) := by
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, intCastChainMap_f_ιChainComplex]
  -- The identification of `k` with the restricted `k`-module `k`, and the restriction of scalars
  -- of `φ`, are the identity on elements, but their evaluation lemmas are stated for the
  -- underlying types, which `rw` does not identify with the carriers here.
  erw [ModuleCat.restrictScalarsAlgebraMapIso_hom_apply, ModuleCat.restrictScalars.map_apply]
  rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]

/-- The map `Z_n(S; ℤ) ⟶ F (Z_n(S; k))` that casts the coefficients of the integral `n`-cycles
of a simplicial set `S` to `k`, the target read as an abelian group through the restriction of
scalars `F` along `ℤ → k`: the change of coefficients `SSet.restrictScalarsCyclesMap` along
the cast `ULift ℤ → k` of integers into the restricted `k`-module `k`. -/
def intCastCyclesMap (S : SSet.{w}) (n : ℕ) :
    (S.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).cycles n ⟶
      (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).obj
        ((S.chainComplex (ModuleCat.of k k)).cycles n) :=
  SSet.restrictScalarsCyclesMap (algebraMap ℤ k) (N := ModuleCat.of k k)
    (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) S n

variable {k} in
/-- The map casting integral cycles to `k` is the change of coefficients
`SSet.restrictScalarsCyclesMap` along
`ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)`,
the cast of integers into the restricted `k`-module `k`. -/
theorem intCastCyclesMap_def (S : SSet.{w}) (n : ℕ) :
    intCastCyclesMap k S n =
      SSet.restrictScalarsCyclesMap (algebraMap ℤ k) (N := ModuleCat.of k k)
        (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k))
        S n :=
  (rfl)

variable {k} in
/-- The underlying chain of an integral cycle cast to `k` is the underlying chain cast to `k`. -/
@[reassoc, elementwise nosimp]
theorem intCastCyclesMap_iCycles (S : SSet.{w}) (n : ℕ) :
    intCastCyclesMap k S n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          ((S.chainComplex (ModuleCat.of k k)).iCycles n) =
      (S.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).iCycles n ≫
        (intCastChainMap k S).f n := by
  rw [intCastCyclesMap_def, SSet.restrictScalarsCyclesMap_iCycles, intCastChainMap_def]

/-- The map `Hₙ(S; ℤ) ⟶ F (Hₙ(S; k))` that casts integral homology classes of a simplicial set `S`
to `k`, the target read as an abelian group through the restriction of scalars `F` along
`ℤ → k`: the change of coefficients `SSet.restrictScalarsHomologyMap` along the cast
`ULift ℤ → k` of integers into the restricted `k`-module `k`. -/
def intCastHomologyMap (S : SSet.{w}) (n : ℕ) :
    S.homology (ModuleCat.of ℤ (ULift.{w} ℤ)) n ⟶
      (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).obj (S.homology (ModuleCat.of k k) n) :=
  restrictScalarsHomologyMap (algebraMap ℤ k) (N := ModuleCat.of k k)
    (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) S n

variable {k} in
/-- The map casting integral homology to `k` is the change of coefficients
`SSet.restrictScalarsHomologyMap` along
`ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)`. -/
theorem intCastHomologyMap_def (S : SSet.{w}) (n : ℕ) :
    intCastHomologyMap k S n =
      restrictScalarsHomologyMap (algebraMap ℤ k) (N := ModuleCat.of k k)
        (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) S n :=
  (rfl)

variable {k} in
/-- The map casting integral homology to `k` sends the class of an integral cycle `z` to the
restriction of the class of `z` with its coefficients cast to `k`. -/
@[reassoc]
theorem homologyπ_intCastHomologyMap (S : SSet.{w}) (n : ℕ) :
    (S.chainComplex (ModuleCat.of ℤ (ULift.{w} ℤ))).homologyπ n ≫ intCastHomologyMap k S n =
      intCastCyclesMap k S n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          ((S.chainComplex (ModuleCat.of k k)).homologyπ n) := by
  rw [intCastHomologyMap_def, homologyπ_restrictScalarsHomologyMap, intCastCyclesMap_def]

variable {k} in
/-- Casting integral homology to `k` commutes with the maps induced on homology by maps of
simplicial sets. -/
@[reassoc, elementwise]
theorem intCastHomologyMap_naturality {S T : SSet.{w}} (j : S ⟶ T) (n : ℕ) :
    SSet.homologyMap j (ModuleCat.of ℤ (ULift.{w} ℤ)) n ≫ intCastHomologyMap k T n =
      intCastHomologyMap k S n ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map
          (SSet.homologyMap j (ModuleCat.of k k) n) := by
  rw [intCastHomologyMap_def, intCastHomologyMap_def, restrictScalarsHomologyMap_naturality]

variable {k} in
/-- **Casting a class to `k`, read through maps to the coefficients.** Let
`eℤ : Hₙ(S; ℤ) ⟶ ULift ℤ` and `ek : Hₙ(S; k) ⟶ k` be maps whose square with the change of
coefficients along the cast of integers `ULift ℤ → k` commutes. Then `ek` sends a class `z`
cast to `k` (`SSet.intCastHomologyMap`) to the integer `eℤ z` cast to `k`. -/
theorem apply_intCastHomologyMap_eq_intCast {S : SSet.{w}} {n : ℕ}
    {eℤ : S.homology (ModuleCat.of ℤ (ULift.{w} ℤ)) n ⟶ ModuleCat.of ℤ (ULift.{w} ℤ)}
    {ek : S.homology (ModuleCat.of k k) n ⟶ ModuleCat.of k k}
    (h : restrictScalarsHomologyMap (algebraMap ℤ k) (N := ModuleCat.of k k)
        (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k)) S n ≫
          (ModuleCat.restrictScalars.{w} (algebraMap ℤ k)).map ek =
        eℤ ≫ ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ k))
    (z : (S.homology (ModuleCat.of ℤ (ULift.{w} ℤ)) n : ModuleCat.{w} ℤ)) :
    ek (intCastHomologyMap k S n z) = ((eℤ z).down : k) := by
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

end SSet
