/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import SymplecticGeometry.Algebra.Homology.HomologySequence

/-!
# Relative simplicial homology along an exact functor of coefficients

Let `F : C ⥤ D` be an additive functor between abelian categories with coproducts that preserves
coproducts and homology, and let `R : C`. For a pair `P` of simplicial sets, the relative chains
`C(P; R)` are the cokernel of the map from the chains of the subcomplex to those of the ambient
simplicial set. Since `F` preserves cokernels, `F (C(P; R))` is the cokernel of the image of that
map, which Mathlib's `SSet.chainComplexFunctorObjCompMapIso` identifies with the map whose cokernel
is `C(P; F R)`. This gives `F (C(P; R)) ≅ C(P; F R)` and, on homology, `F (Hₙ(P; R)) ≅ Hₙ(P; F R)`.

## Main declarations

* `SSetPair.chainComplexMapCoefficientsIso F R P : F (C(P; R)) ≅ C(P; F R)`, characterized by its
  composite with the quotient map from ambient chains
  (`SSetPair.map_chainComplexπ_comp_chainComplexMapCoefficientsIso_hom`).
* `SSetPair.chainComplexShortComplexMapIso F R P`: the short exact sequence of chains of `P`,
  mapped along `F`, is the one with coefficients `F R`.
* `SSetPair.homologyMapCoefficientsIso F R P n : F (Hₙ(P; R)) ≅ Hₙ(P; F R)`, natural in the pair
  (`SSetPair.homologyMapCoefficientsIso_hom_naturality`), and `SSetPair.homologyFunctorCompIso`,
  the same as an isomorphism of functors on pairs of simplicial sets.
* `SSetPair.map_homologyπ_comp_homologyMapCoefficientsIso_hom`: it is compatible with the
  quotient map from the homology of the ambient simplicial set, through
  `SSet.homologyMapCoefficientsIso`.
* `SSetPair.map_homologyδ_comp_homologyMapCoefficientsIso_hom`: it is compatible with the
  connecting morphism to the homology of the subcomplex.

The chain-level identification is built as the library's `SSetPair.restrictScalarsChainIso` is
for restriction of scalars, from a cokernel presentation of the image of the relative chains; Tau
Ceti's `CategoryTheory.Functor.mapPairTwistedChainComplexIso` is its analogue for twisted chains.
The compatibility with the quotient map follows the proof of Tau Ceti's
`SSetPair.homologyπ_coefficient_naturality`. The compatibility with the connecting morphism
follows Tau Ceti's `SSetPair.homologyδ_coefficient_naturality`, which applies
`HomologicalComplex.HomologySequence.δ_naturality` to a map of short complexes, combined with
`HomologicalComplex.HomologySequence.δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app`
as in the proof of `SSet.mayerVietorisδ_functor_naturality`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v v' u u'

namespace SSetPair

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] (R : C)
  (P : SSetPair.{w})

/-- The relative chains `F (C(P; R))`, mapped along `F`, are the cokernel of the image under `F`
of the map from the chains of the subcomplex to those of the ambient simplicial set. -/
def isColimitCokernelCoforkMapHomologicalComplexChainComplex :
    IsColimit (CokernelCofork.ofπ ((F.mapHomologicalComplex _).map (P.chainComplexπ R))
      (by rw [← Functor.map_comp, P.chainComplex_condition, Functor.map_zero]) :
        CokernelCofork ((F.mapHomologicalComplex _).map (SSet.chainComplexMap P.hom R))) :=
  have := F.preservesFiniteColimits_of_preservesHomology
  isColimitCoforkMapOfIsColimit' _ (P.chainComplex_condition R)
    (P.isColimitCokernelCoforkChainComplex R)

/-- **Relative chains commute with an exact coproduct-preserving functor of coefficients**:
`F (C(P; R)) ≅ C(P; F R)`, the map of cokernels induced by `SSet.chainComplexFunctorObjCompMapIso`
on the chains of the subcomplex and of the ambient simplicial set. -/
def chainComplexMapCoefficientsIso :
    (F.mapHomologicalComplex _).obj (P.chainComplex R) ≅ P.chainComplex (F.obj R) :=
  CokernelCofork.mapIsoOfIsColimit (isColimitCokernelCoforkMapHomologicalComplexChainComplex F R P)
    (P.isColimitCokernelCoforkChainComplex (F.obj R))
    (Arrow.isoMk ((SSet.chainComplexFunctorObjCompMapIso F R).app P.left)
      ((SSet.chainComplexFunctorObjCompMapIso F R).app P.right)
      ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality P.hom).symm)

/-- The identification `F (C(P; R)) ≅ C(P; F R)` sends `F` applied to the quotient map from
ambient chains to the quotient map for `F R`, after `F (C(Y; R)) ≅ C(Y; F R)` on the ambient
simplicial set `Y`. -/
@[reassoc (attr := simp)]
lemma map_chainComplexπ_comp_chainComplexMapCoefficientsIso_hom :
    (F.mapHomologicalComplex _).map (P.chainComplexπ R) ≫
        (chainComplexMapCoefficientsIso F R P).hom =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.right ≫ P.chainComplexπ (F.obj R) :=
  CokernelCofork.π_mapOfIsColimit _
    (isColimitCokernelCoforkMapHomologicalComplexChainComplex F R P) _

/-- The identification `F (C(P; R)) ≅ C(P; F R)` commutes with the chain maps induced by a map of
pairs. -/
@[reassoc]
lemma chainComplexMapCoefficientsIso_hom_naturality {Q : SSetPair.{w}} (f : P ⟶ Q) :
    (F.mapHomologicalComplex _).map (chainComplexMap f R) ≫
        (chainComplexMapCoefficientsIso F R Q).hom =
      (chainComplexMapCoefficientsIso F R P).hom ≫ chainComplexMap f (F.obj R) := by
  have : Epi ((F.mapHomologicalComplex _).map (P.chainComplexπ R)) :=
    Cofork.IsColimit.epi (isColimitCokernelCoforkMapHomologicalComplexChainComplex F R P)
  refine (cancel_epi ((F.mapHomologicalComplex _).map (P.chainComplexπ R))).1 ?_
  rw [← Functor.map_comp_assoc, ← SSetPair.chainComplexπ_naturality, Functor.map_comp_assoc,
    map_chainComplexπ_comp_chainComplexMapCoefficientsIso_hom,
    map_chainComplexπ_comp_chainComplexMapCoefficientsIso_hom_assoc,
    ← SSetPair.chainComplexπ_naturality]
  exact (SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality_assoc f.right _

/-- The short exact sequence `C(A; R) ⟶ C(Y; R) ⟶ C(P; R)` of a pair `P`, mapped along `F`, is
the one with coefficients `F R`: `SSet.chainComplexFunctorObjCompMapIso` on the chains of the
subcomplex and of the ambient simplicial set, and `SSetPair.chainComplexMapCoefficientsIso` on
the relative chains. -/
def chainComplexShortComplexMapIso :
    (P.chainComplexShortComplex R).map (F.mapHomologicalComplex _) ≅
      P.chainComplexShortComplex (F.obj R) :=
  ShortComplex.isoMk ((SSet.chainComplexFunctorObjCompMapIso F R).app P.left)
    ((SSet.chainComplexFunctorObjCompMapIso F R).app P.right)
    (chainComplexMapCoefficientsIso F R P)
    ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality P.hom).symm
    (map_chainComplexπ_comp_chainComplexMapCoefficientsIso_hom F R P).symm

@[simp]
lemma chainComplexShortComplexMapIso_hom_τ₁ :
    (chainComplexShortComplexMapIso F R P).hom.τ₁ =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.left :=
  (rfl)

@[simp]
lemma chainComplexShortComplexMapIso_hom_τ₂ :
    (chainComplexShortComplexMapIso F R P).hom.τ₂ =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.right :=
  (rfl)

@[simp]
lemma chainComplexShortComplexMapIso_hom_τ₃ :
    (chainComplexShortComplexMapIso F R P).hom.τ₃ = (chainComplexMapCoefficientsIso F R P).hom :=
  (rfl)

/-- **Relative simplicial homology commutes with an exact coproduct-preserving functor of
coefficients**: `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` for a pair `P` of simplicial sets. It is the
comparison of `F` applied to the homology of `C(P; R)` with the homology of `F (C(P; R))`,
followed by the map induced by `SSetPair.chainComplexMapCoefficientsIso`. -/
def homologyMapCoefficientsIso (n : ℕ) : F.obj (P.homology R n) ≅ P.homology (F.obj R) n :=
  ((F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).app (P.chainComplex R)).symm ≪≫
    HomologicalComplex.homologyMapIso (chainComplexMapCoefficientsIso F R P) n

lemma homologyMapCoefficientsIso_hom (n : ℕ) :
    (homologyMapCoefficientsIso F R P n).hom =
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app (P.chainComplex R) ≫
        HomologicalComplex.homologyMap (chainComplexMapCoefficientsIso F R P).hom n :=
  (rfl)

lemma homologyMapCoefficientsIso_inv (n : ℕ) :
    (homologyMapCoefficientsIso F R P n).inv =
      HomologicalComplex.homologyMap (chainComplexMapCoefficientsIso F R P).inv n ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app (P.chainComplex R) :=
  (rfl)

variable {P} in
/-- The identification `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` is natural in the pair `P`. -/
@[reassoc]
lemma homologyMapCoefficientsIso_hom_naturality {Q : SSetPair.{w}} (f : P ⟶ Q) (n : ℕ) :
    F.map (SSetPair.homologyMap f R n) ≫ (homologyMapCoefficientsIso F R Q n).hom =
      (homologyMapCoefficientsIso F R P n).hom ≫ SSetPair.homologyMap f (F.obj R) n := by
  rw [homologyMapCoefficientsIso_hom, homologyMapCoefficientsIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← chainComplexMapCoefficientsIso_hom_naturality,
    HomologicalComplex.homologyMap_comp]
  exact (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.naturality_assoc
    (chainComplexMap f R) _

/-- The identification `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` as an isomorphism of functors on pairs of
simplicial sets. -/
def homologyFunctorCompIso (n : ℕ) :
    homologyFunctor R n ⋙ F ≅ homologyFunctor (F.obj R) n :=
  NatIso.ofComponents (homologyMapCoefficientsIso F R · n)
    (homologyMapCoefficientsIso_hom_naturality F R · n)

@[simp]
lemma homologyFunctorCompIso_hom_app (n : ℕ) :
    (homologyFunctorCompIso F R n).hom.app P = (homologyMapCoefficientsIso F R P n).hom :=
  (rfl)

@[simp]
lemma homologyFunctorCompIso_inv_app (n : ℕ) :
    (homologyFunctorCompIso F R n).inv.app P = (homologyMapCoefficientsIso F R P n).inv :=
  (rfl)

/-- The identification `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` is compatible with the quotient maps from the
homology of the ambient simplicial set `Y`, through `F (Hₙ(Y; R)) ≅ Hₙ(Y; F R)`. -/
@[reassoc]
lemma map_homologyπ_comp_homologyMapCoefficientsIso_hom (n : ℕ) :
    F.map (P.homologyπ R n) ≫ (homologyMapCoefficientsIso F R P n).hom =
      (SSet.homologyMapCoefficientsIso F R P.right n).hom ≫ P.homologyπ (F.obj R) n := by
  rw [homologyMapCoefficientsIso_hom, SSet.homologyMapCoefficientsIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp,
    ← map_chainComplexπ_comp_chainComplexMapCoefficientsIso_hom,
    HomologicalComplex.homologyMap_comp]
  exact (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.naturality_assoc
    (P.chainComplexπ R) _

/-- **The connecting morphism of a pair commutes with an exact functor of coefficients**: `F`
applied to the connecting morphism `Hₙ(P; R) ⟶ Hₘ(A; R)` to the homology of the subcomplex `A`,
followed by `F (Hₘ(A; R)) ≅ Hₘ(A; F R)`, is `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` followed by the connecting
morphism with coefficients `F R`. -/
@[reassoc]
theorem map_homologyδ_comp_homologyMapCoefficientsIso_hom (n m : ℕ) (h : m + 1 = n) :
    F.map (P.homologyδ R n m h) ≫ (SSet.homologyMapCoefficientsIso F R P.left m).hom =
      (homologyMapCoefficientsIso F R P n).hom ≫ P.homologyδ (F.obj R) n m h := by
  rw [homologyMapCoefficientsIso_hom, SSet.homologyMapCoefficientsIso_hom, Category.assoc]
  have hT := P.shortExact_chainComplexShortComplex (F.obj R)
  have hS' := ShortComplex.shortExact_of_iso (chainComplexShortComplexMapIso F R P).symm hT
  have h₁ :=
    HomologicalComplex.HomologySequence.δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
      F (P.shortExact_chainComplexShortComplex R) hS' n m (by simpa)
  have h₂ := HomologicalComplex.HomologySequence.δ_naturality
    (chainComplexShortComplexMapIso F R P).hom hS' hT n m (by simpa)
  rw [chainComplexShortComplexMapIso_hom_τ₁, chainComplexShortComplexMapIso_hom_τ₃] at h₂
  rw [← cancel_epi ((F.mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
      (P.chainComplex R)), Iso.hom_inv_id_app_assoc, homologyδ, homologyδ]
  rw [← reassoc_of% h₁, Iso.hom_inv_id_app_assoc]
  exact h₂

end SSetPair
