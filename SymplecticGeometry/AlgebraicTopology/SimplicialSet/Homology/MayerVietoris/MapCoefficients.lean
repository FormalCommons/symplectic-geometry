/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients
import SymplecticGeometry.Algebra.Homology.HomologySequence

/-!
# The Mayer–Vietoris connecting morphism and exact functors of coefficients

Let `F : C ⥤ D` be an additive functor between abelian categories with coproducts that preserves
coproducts and homology, and let `R : C`. The identification `SSet.homologyMapCoefficientsIso` of
`F (Hₙ(X; R))` with `Hₙ(X; F R)`, built from Mathlib's `SSet.chainComplexFunctorObjCompMapIso`
and the comparison `Functor.mapHomologicalComplexCompHomologyFunctorIso`, carries `F` applied to
Tau Ceti's Mayer–Vietoris connecting morphism `SSet.mayerVietorisδ` with coefficients `R` to the
one with coefficients `F R` (`SSet.mayerVietorisδ_functor_naturality`).

The proof maps the Mayer–Vietoris short exact sequence of chain complexes along `F`, identifies
the result with the Mayer–Vietoris sequence for `F R` (`SSet.mayerVietorisShortComplexMapIso`),
and combines Mathlib's naturality of the connecting morphism
`HomologicalComplex.HomologySequence.δ_naturality` with
`HomologicalComplex.HomologySequence.δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app`.
The proof follows that of Tau Ceti's `SSet.mayerVietorisδ_coefficient_naturality`, which compares
the sequences for two coefficient objects of one category by a map of short complexes.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2, the Mayer–Vietoris sequences.
-/

public section

noncomputable section

open CategoryTheory Limits

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

universe w v v' u u'

namespace SSet

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (R : C)
  {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
  (sq : IsPushout t l r b)

/-- The Mayer–Vietoris short complex of chain complexes with coefficients `R`, mapped along `F`,
is the one with coefficients `F R`: Mathlib's `SSet.chainComplexFunctorObjCompMapIso` on the
outer terms, and on the middle one after the biproduct comparison of `F`. Up to these
identifications this is Tau Ceti's `CategoryTheory.CommSq.shortComplexMapIso`; it is not used
here because that iso is not exposed and Tau Ceti gives no projection lemmas for it, while the
lemmas below need its components. -/
def mayerVietorisShortComplexMapIso :
    (sq.map ((chainComplexFunctor C).obj R)).shortComplex.map (F.mapHomologicalComplex _) ≅
      (sq.map ((chainComplexFunctor D).obj (F.obj R))).shortComplex :=
  ShortComplex.isoMk ((chainComplexFunctorObjCompMapIso F R).app X₁)
    ((F.mapHomologicalComplex _).mapBiprod _ _ ≪≫
      biprod.mapIso ((chainComplexFunctorObjCompMapIso F R).app X₂)
        ((chainComplexFunctorObjCompMapIso F R).app X₃))
    ((chainComplexFunctorObjCompMapIso F R).app X₄)
    (by
      apply biprod.hom_ext <;>
        simp [CommSq.shortComplex, ← (chainComplexFunctorObjCompMapIso F R).hom.naturality,
          ← Functor.map_comp_assoc])
    (by
      dsimp [CommSq.shortComplex]
      rw [Category.assoc, ← Iso.eq_inv_comp]
      apply biprod.hom_ext' <;>
        simp [← (chainComplexFunctorObjCompMapIso F R).hom.naturality, ← Functor.map_comp_assoc])

@[simp]
lemma mayerVietorisShortComplexMapIso_hom_τ₁ :
    (mayerVietorisShortComplexMapIso F R sq).hom.τ₁ =
      (chainComplexFunctorObjCompMapIso F R).hom.app X₁ :=
  (rfl)

@[simp]
lemma mayerVietorisShortComplexMapIso_hom_τ₂ :
    (mayerVietorisShortComplexMapIso F R sq).hom.τ₂ =
      ((F.mapHomologicalComplex _).mapBiprod _ _).hom ≫
        biprod.map ((chainComplexFunctorObjCompMapIso F R).hom.app X₂)
          ((chainComplexFunctorObjCompMapIso F R).hom.app X₃) :=
  (rfl)

@[simp]
lemma mayerVietorisShortComplexMapIso_hom_τ₃ :
    (mayerVietorisShortComplexMapIso F R sq).hom.τ₃ =
      (chainComplexFunctorObjCompMapIso F R).hom.app X₄ :=
  (rfl)

variable [F.PreservesHomology] [Mono t]

/-- **The Mayer–Vietoris connecting morphism commutes with an exact functor of coefficients.**
For an additive functor `F` between abelian categories with coproducts that preserves coproducts
and homology, `F` applied to the connecting morphism `Hₙ(X₄; R) ⟶ Hₘ(X₁; R)`, followed by the
identification `SSet.homologyMapCoefficientsIso` of `F (Hₘ(X₁; R))` with `Hₘ(X₁; F R)`, is the
identification of `F (Hₙ(X₄; R))` with `Hₙ(X₄; F R)` followed by the connecting morphism with
coefficients `F R`. -/
@[reassoc]
theorem mayerVietorisδ_functor_naturality (n m : ℕ) (h : m + 1 = n) :
    F.map (mayerVietorisδ R sq n m h) ≫ (homologyMapCoefficientsIso F R X₁ m).hom =
      (homologyMapCoefficientsIso F R X₄ n).hom ≫ mayerVietorisδ (F.obj R) sq n m h := by
  rw [homologyMapCoefficientsIso_hom, homologyMapCoefficientsIso_hom, Category.assoc]
  have hT := shortExact_mayerVietorisShortComplex (F.obj R) sq
  have hS' := ShortComplex.shortExact_of_iso (mayerVietorisShortComplexMapIso F R sq).symm hT
  have h₁ :=
    HomologicalComplex.HomologySequence.δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
      F (shortExact_mayerVietorisShortComplex R sq) hS' n m h
  rw [← mayerVietorisδ_def R sq n m h] at h₁
  dsimp only [CommSq.shortComplex_X₁, CommSq.shortComplex_X₃] at h₁
  have h₂ := HomologicalComplex.HomologySequence.δ_naturality
    (mayerVietorisShortComplexMapIso F R sq).hom hS' hT n m h
  rw [mayerVietorisShortComplexMapIso_hom_τ₁, mayerVietorisShortComplexMapIso_hom_τ₃] at h₂
  rw [← cancel_epi ((F.mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
      (X₄.chainComplex R)), ← reassoc_of% h₁, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
    mayerVietorisδ_def (F.obj R) sq n m h]
  exact h₂

end SSet
