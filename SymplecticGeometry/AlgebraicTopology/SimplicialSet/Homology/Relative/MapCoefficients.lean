/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import SymplecticGeometry.Algebra.Homology.HomologySequence
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.Pairing
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic

/-!
# Relative simplicial homology along a functor of coefficients

Let `F : C ⥤ D` be an additive functor between abelian categories with coproducts that preserves
coproducts, and let `R : C`. This file extends `SSet.homologyMapCoefficientsIso` to pairs of
simplicial sets.

* If `F` preserves finite colimits, such as cokernels, then Mathlib's identification
  `SSet.chainComplexFunctorObjCompMapIso` of `F (C(X; R))` with `C(X; F R)` descends to relative
  chains: `SSetPair.mapChainComplexIso` identifies `F (C(P; R))` with `C(P; F R)`, compatibly
  with the quotient maps (`SSetPair.map_chainComplexπ_comp_mapChainComplexIso_hom`) and naturally
  in the pair (`SSetPair.map_chainComplexMap_comp_mapChainComplexIso_hom`). Together with the
  absolute comparisons it maps the short exact sequence `0 → C(A) → C(X) → C(P) → 0` along `F`
  onto the one for `F R` (`SSetPair.chainComplexShortComplexMapIso`).
* If `F` also preserves homology, commuting it with homology gives
  `SSetPair.homologyMapCoefficientsIso`, `F (Hₙ(P; R)) ≅ Hₙ(P; F R)`, natural in the pair
  (`SSetPair.homologyMapCoefficientsIso_hom_naturality`), also as an isomorphism of functors
  `SSetPair.homologyFunctorCompIso`. It is compatible with the maps of the long exact sequence of
  the pair: with the map from the homology of the ambient simplicial set
  (`SSetPair.map_homologyπ_comp_homologyMapCoefficientsIso_hom`) and with the connecting morphism
  (`SSetPair.map_homologyδ_comp_homologyMapCoefficientsIso_hom`).
* Both identifications are natural in the functor: for a natural transformation `τ : F ⟶ G`, the
  component of `τ` corresponds to the map induced by the coefficient morphism `τ R : F R ⟶ G R`
  (`SSetPair.app_chainComplex_comp_mapChainComplexIso_hom`,
  `SSetPair.app_homology_comp_homologyMapCoefficientsIso_hom`). For the identity functor both
  identifications are the canonical ones (`SSetPair.mapChainComplexIso_id_hom`,
  `SSetPair.homologyMapCoefficientsIso_id_hom`, and their inverse forms).

The last statement applies
`HomologySequence.map_δ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_comp_homologyMap`
to the short exact sequence of a pair and `SSetPair.chainComplexShortComplexMapIso`.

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
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (R : C)

section Chains

variable [PreservesFiniteColimits F]

/-- **Relative chains commute with a right exact coproduct-preserving functor of coefficients**:
for a pair `P` of simplicial sets, `F (C(P; R)) ≅ C(P; F R)`. Both sides are cokernels of the map
from the chains of the smaller simplicial set to those of the larger one, and the comparison is the
map of cokernels induced by Mathlib's `SSet.chainComplexFunctorObjCompMapIso` on these chains. -/
def mapChainComplexIso (P : SSetPair.{w}) :
    (F.mapHomologicalComplex _).obj (P.chainComplex R) ≅ P.chainComplex (F.obj R) :=
  IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves (F.mapHomologicalComplex _) (P.isColimitCokernelCoforkChainComplex R))
    (P.isColimitCokernelCoforkChainComplex (F.obj R))
    (parallelPair.ext ((SSet.chainComplexFunctorObjCompMapIso F R).app P.left)
      ((SSet.chainComplexFunctorObjCompMapIso F R).app P.right)
      ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality P.hom) (by simp))

/-- The comparison `SSetPair.mapChainComplexIso` is compatible with the quotient maps from the
chains of the larger simplicial set. -/
@[reassoc]
lemma map_chainComplexπ_comp_mapChainComplexIso_hom (P : SSetPair.{w}) :
    (F.mapHomologicalComplex _).map (P.chainComplexπ R) ≫ (P.mapChainComplexIso F R).hom =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.right ≫
        P.chainComplexπ (F.obj R) :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom
    (isColimitOfPreserves (F.mapHomologicalComplex _) (P.isColimitCokernelCoforkChainComplex R))
    (P.isColimitCokernelCoforkChainComplex (F.obj R))
    (parallelPair.ext ((SSet.chainComplexFunctorObjCompMapIso F R).app P.left)
      ((SSet.chainComplexFunctorObjCompMapIso F R).app P.right)
      ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality P.hom) (by simp))
    WalkingParallelPair.one

/-- The comparison `SSetPair.mapChainComplexIso` is natural in the pair. -/
@[reassoc]
lemma map_chainComplexMap_comp_mapChainComplexIso_hom {P Q : SSetPair.{w}} (f : P ⟶ Q) :
    (F.mapHomologicalComplex _).map (chainComplexMap f R) ≫ (Q.mapChainComplexIso F R).hom =
      (P.mapChainComplexIso F R).hom ≫ chainComplexMap f (F.obj R) := by
  have : Epi ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (P.chainComplexπ R)) :=
    HomologicalComplex.epi_of_epi_f _ fun n ↦ by
      rw [Functor.mapHomologicalComplex_map_f]
      infer_instance
  rw [← cancel_epi ((F.mapHomologicalComplex _).map (P.chainComplexπ R)),
    ← Functor.map_comp_assoc, ← chainComplexπ_naturality, Functor.map_comp_assoc,
    map_chainComplexπ_comp_mapChainComplexIso_hom,
    map_chainComplexπ_comp_mapChainComplexIso_hom_assoc, ← chainComplexπ_naturality]
  exact (SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality_assoc f.right _

variable {F} in
/-- The identification `F (C(P; R)) ≅ C(P; F R)` is natural in the functor: for a natural
transformation `τ : F ⟶ G`, applying `τ` termwise and then identifying with `C(P; G R)` is the
same as identifying with `C(P; F R)` and then applying the chain map induced by the coefficient
morphism `τ R : F R ⟶ G R`. -/
@[reassoc]
lemma app_chainComplex_comp_mapChainComplexIso_hom {G : C ⥤ D} [G.Additive]
    [∀ T : Type w, PreservesColimitsOfShape (Discrete T) G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (P : SSetPair.{w}) :
    (NatTrans.mapHomologicalComplex τ _).app (P.chainComplex R) ≫ (P.mapChainComplexIso G R).hom =
      (P.mapChainComplexIso F R).hom ≫ ((chainComplexFunctor D).map (τ.app R)).app P := by
  have : Epi ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (P.chainComplexπ R)) :=
    HomologicalComplex.epi_of_epi_f _ fun n ↦ by
      rw [Functor.mapHomologicalComplex_map_f]
      infer_instance
  rw [← cancel_epi ((F.mapHomologicalComplex _).map (P.chainComplexπ R)),
    NatTrans.naturality_assoc, map_chainComplexπ_comp_mapChainComplexIso_hom,
    map_chainComplexπ_comp_mapChainComplexIso_hom_assoc,
    SSet.app_chainComplex_comp_chainComplexFunctorObjCompMapIso_hom_app_assoc,
    chainComplexπ_coefficient_naturality]

/-- The short exact sequence `0 → C(A; R) → C(X; R) → C(P; R) → 0` of a pair `P`, mapped along
`F`, is the one with coefficients `F R`: Mathlib's `SSet.chainComplexFunctorObjCompMapIso` on the
first two terms and `SSetPair.mapChainComplexIso` on the last. -/
def chainComplexShortComplexMapIso (P : SSetPair.{w}) :
    (P.chainComplexShortComplex R).map (F.mapHomologicalComplex _) ≅
      P.chainComplexShortComplex (F.obj R) :=
  ShortComplex.isoMk ((SSet.chainComplexFunctorObjCompMapIso F R).app P.left)
    ((SSet.chainComplexFunctorObjCompMapIso F R).app P.right) (P.mapChainComplexIso F R)
    ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality P.hom).symm
    (map_chainComplexπ_comp_mapChainComplexIso_hom F R P).symm

@[simp]
lemma chainComplexShortComplexMapIso_hom_τ₁ (P : SSetPair.{w}) :
    (P.chainComplexShortComplexMapIso F R).hom.τ₁ =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.left :=
  (rfl)

@[simp]
lemma chainComplexShortComplexMapIso_hom_τ₂ (P : SSetPair.{w}) :
    (P.chainComplexShortComplexMapIso F R).hom.τ₂ =
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.app P.right :=
  (rfl)

@[simp]
lemma chainComplexShortComplexMapIso_hom_τ₃ (P : SSetPair.{w}) :
    (P.chainComplexShortComplexMapIso F R).hom.τ₃ = (P.mapChainComplexIso F R).hom :=
  (rfl)

/-- For the identity functor, the identification `𝟭 (C(P; R)) ≅ C(P; R)` is the canonical one,
`CategoryTheory.Functor.mapHomologicalComplexIdIso`. -/
lemma mapChainComplexIso_id_hom (P : SSetPair.{w}) :
    (P.mapChainComplexIso (𝟭 C) R).hom =
      (Functor.mapHomologicalComplexIdIso C _).hom.app (P.chainComplex R) := by
  have : Epi (((𝟭 C).mapHomologicalComplex (ComplexShape.down ℕ)).map (P.chainComplexπ R)) :=
    HomologicalComplex.epi_of_epi_f _ fun n ↦ by
      rw [Functor.mapHomologicalComplex_map_f]
      infer_instance
  rw [← cancel_epi (((𝟭 C).mapHomologicalComplex _).map (P.chainComplexπ R)),
    map_chainComplexπ_comp_mapChainComplexIso_hom,
    SSet.chainComplexFunctorObjCompMapIso_id_hom_app]
  exact ((Functor.mapHomologicalComplexIdIso C _).hom.naturality (P.chainComplexπ R)).symm

/-- For the identity functor, the inverse identification `C(P; R) ≅ 𝟭 (C(P; R))` is the canonical
one, `CategoryTheory.Functor.mapHomologicalComplexIdIso`. -/
lemma mapChainComplexIso_id_inv (P : SSetPair.{w}) :
    (P.mapChainComplexIso (𝟭 C) R).inv =
      (Functor.mapHomologicalComplexIdIso C _).inv.app (P.chainComplex R) := by
  rw [← Iso.app_inv, Iso.inv_eq_inv, Iso.app_hom, mapChainComplexIso_id_hom]

end Chains

section Homology

variable [F.PreservesHomology]

/- `attribute [local instance] Functor.preservesFiniteColimits_of_preservesHomology` is not seen
when the statements of the lemmas below are elaborated, so the instance is declared here. -/
local instance : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology

/-- **Relative simplicial homology commutes with an exact coproduct-preserving functor of
coefficients**: for a pair `P` of simplicial sets, `F (Hₙ(P; R)) ≅ Hₙ(P; F R)`. It is the
comparison of `F` applied to the homology of `C(P; R)` with the homology of `F (C(P; R))`,
followed by the map induced by `SSetPair.mapChainComplexIso`. It is natural in the pair
(`SSetPair.homologyMapCoefficientsIso_hom_naturality`) and commutes with the connecting morphisms
(`SSetPair.map_homologyδ_comp_homologyMapCoefficientsIso_hom`). -/
def homologyMapCoefficientsIso (P : SSetPair.{w}) (n : ℕ) :
    F.obj (P.homology R n) ≅ P.homology (F.obj R) n :=
  ((F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).app (P.chainComplex R)).symm ≪≫
    HomologicalComplex.homologyMapIso (P.mapChainComplexIso F R) n

lemma homologyMapCoefficientsIso_hom (P : SSetPair.{w}) (n : ℕ) :
    (P.homologyMapCoefficientsIso F R n).hom =
      (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app (P.chainComplex R) ≫
        HomologicalComplex.homologyMap (P.mapChainComplexIso F R).hom n :=
  (rfl)

lemma homologyMapCoefficientsIso_inv (P : SSetPair.{w}) (n : ℕ) :
    (P.homologyMapCoefficientsIso F R n).inv =
      HomologicalComplex.homologyMap (P.mapChainComplexIso F R).inv n ≫
        (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).hom.app (P.chainComplex R) :=
  (rfl)

/-- The identification `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` is natural in the pair `P`. -/
@[reassoc]
lemma homologyMapCoefficientsIso_hom_naturality {P Q : SSetPair.{w}} (f : P ⟶ Q) (n : ℕ) :
    F.map (SSetPair.homologyMap f R n) ≫ (Q.homologyMapCoefficientsIso F R n).hom =
      (P.homologyMapCoefficientsIso F R n).hom ≫ SSetPair.homologyMap f (F.obj R) n := by
  rw [homologyMapCoefficientsIso_hom, homologyMapCoefficientsIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← map_chainComplexMap_comp_mapChainComplexIso_hom,
    HomologicalComplex.homologyMap_comp]
  exact (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.naturality_assoc
    (chainComplexMap f R) _

variable {F} in
/-- The identification `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` is natural in the functor: for a natural
transformation `τ : F ⟶ G`, the component of `τ` at `Hₙ(P; R)` followed by the identification
with `Hₙ(P; G R)` is the identification with `Hₙ(P; F R)` followed by the map induced by the
coefficient morphism `τ R : F R ⟶ G R`. -/
@[reassoc]
lemma app_homology_comp_homologyMapCoefficientsIso_hom {G : C ⥤ D} [G.Additive]
    [∀ T : Type w, PreservesColimitsOfShape (Discrete T) G] [G.PreservesHomology] (τ : F ⟶ G)
    (P : SSetPair.{w}) (n : ℕ) :
    τ.app (P.homology R n) ≫ (P.homologyMapCoefficientsIso G R n).hom =
      (P.homologyMapCoefficientsIso F R n).hom ≫
        HomologicalComplex.homologyMap (((chainComplexFunctor D).map (τ.app R)).app P) n := by
  have := G.preservesFiniteColimits_of_preservesHomology
  rw [homologyMapCoefficientsIso_hom, homologyMapCoefficientsIso_hom,
    NatTrans.app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc,
    Category.assoc, ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    app_chainComplex_comp_mapChainComplexIso_hom]

/-- For the identity functor, the identification `𝟭 (Hₙ(P; R)) ≅ Hₙ(P; R)` is the identity. -/
@[simp]
lemma homologyMapCoefficientsIso_id_hom (P : SSetPair.{w}) (n : ℕ) :
    (P.homologyMapCoefficientsIso (𝟭 C) R n).hom = 𝟙 _ := by
  rw [homologyMapCoefficientsIso_hom, mapChainComplexIso_id_hom,
    Functor.mapHomologicalComplexCompHomologyFunctorIso_id_inv_app,
    ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id_app, HomologicalComplex.homologyMap_id]
  -- the two sides differ only by `Functor.id_obj` in the objects
  rfl

/-- For the identity functor, the inverse identification `Hₙ(P; R) ≅ 𝟭 (Hₙ(P; R))` is the
identity. -/
@[simp]
lemma homologyMapCoefficientsIso_id_inv (P : SSetPair.{w}) (n : ℕ) :
    (P.homologyMapCoefficientsIso (𝟭 C) R n).inv = 𝟙 _ :=
  Iso.inv_ext (by simp)

/-- The identification `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` as an isomorphism of functors on pairs of
simplicial sets. -/
def homologyFunctorCompIso (n : ℕ) :
    homologyFunctor R n ⋙ F ≅ homologyFunctor (F.obj R) n :=
  NatIso.ofComponents (homologyMapCoefficientsIso F R · n)
    (homologyMapCoefficientsIso_hom_naturality F R · n)

@[simp]
lemma homologyFunctorCompIso_hom_app (P : SSetPair.{w}) (n : ℕ) :
    (homologyFunctorCompIso F R n).hom.app P = (P.homologyMapCoefficientsIso F R n).hom :=
  (rfl)

@[simp]
lemma homologyFunctorCompIso_inv_app (P : SSetPair.{w}) (n : ℕ) :
    (homologyFunctorCompIso F R n).inv.app P = (P.homologyMapCoefficientsIso F R n).inv :=
  (rfl)

/-- The identifications `F (Hₙ(X; R)) ≅ Hₙ(X; F R)` and `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` commute with
the maps from the homology of the larger simplicial set `X` of the pair to relative homology. -/
@[reassoc]
lemma map_homologyπ_comp_homologyMapCoefficientsIso_hom (P : SSetPair.{w}) (n : ℕ) :
    F.map (P.homologyπ R n) ≫ (P.homologyMapCoefficientsIso F R n).hom =
      (SSet.homologyMapCoefficientsIso F R P.right n).hom ≫ P.homologyπ (F.obj R) n := by
  rw [homologyMapCoefficientsIso_hom, SSet.homologyMapCoefficientsIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← map_chainComplexπ_comp_mapChainComplexIso_hom,
    HomologicalComplex.homologyMap_comp]
  exact (F.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.naturality_assoc
    (P.chainComplexπ R) _

/-- **The connecting morphism of a pair commutes with an exact functor of coefficients.** `F`
applied to the connecting morphism `Hₙ(P; R) ⟶ Hₘ(A; R)` of a pair `P` with smaller simplicial
set `A`, followed by the identification `SSet.homologyMapCoefficientsIso` of `F (Hₘ(A; R))` with
`Hₘ(A; F R)`, is the identification `SSetPair.homologyMapCoefficientsIso` of `F (Hₙ(P; R))` with
`Hₙ(P; F R)` followed by the connecting morphism with coefficients `F R`. -/
@[reassoc]
theorem map_homologyδ_comp_homologyMapCoefficientsIso_hom (P : SSetPair.{w}) (n m : ℕ)
    (h : m + 1 = n) :
    F.map (P.homologyδ R n m h) ≫ (SSet.homologyMapCoefficientsIso F R P.left m).hom =
      (P.homologyMapCoefficientsIso F R n).hom ≫ P.homologyδ (F.obj R) n m h := by
  rw [homologyMapCoefficientsIso_hom, SSet.homologyMapCoefficientsIso_hom, Category.assoc,
    homologyδ, homologyδ]
  open HomologicalComplex.HomologySequence in
  exact map_δ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_comp_homologyMap F
    (P.shortExact_chainComplexShortComplex R) n m (by simpa using h)
    (P.shortExact_chainComplexShortComplex (F.obj R)) (P.chainComplexShortComplexMapIso F R).hom

end Homology

end SSetPair

end
