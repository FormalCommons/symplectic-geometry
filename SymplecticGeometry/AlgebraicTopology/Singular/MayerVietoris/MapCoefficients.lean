/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import SymplecticGeometry.AlgebraicTopology.Singular.ReducedMapCoefficients
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris.MapCoefficients

/-!
# The Mayer–Vietoris connecting morphisms along an exact functor of coefficients

Let `F : C ⥤ D` be an additive functor between abelian categories with coproducts that preserves
coproducts and homology, and let `R : C`. Tau Ceti's
`CategoryTheory.Functor.singularHomologyFunctorObjCompIso` identifies `F (Hₙ(X; R))` with
`Hₙ(X; F R)`, and `CategoryTheory.Functor.reducedSingularHomologyFunctorCompIso` does the same for
reduced homology. For an open cover `U ∪ V = X`, this file shows that these identifications carry
`F` applied to the Mayer–Vietoris connecting morphism with coefficients `R` to the one with
coefficients `F R`:

* `TopCat.mayerVietorisδ_functor_naturality`: for Tau Ceti's `TopCat.mayerVietorisδ`,
  `Hₙ(X) ⟶ Hₘ(U ∩ V)` with `m + 1 = n`;
* `TopCat.reducedMayerVietorisδ_functor_naturality`: for Tau Ceti's
  `TopCat.reducedMayerVietorisδ`, `Hₖ₊₁(X) ⟶ H̃ₖ(U ∩ V)`, in every degree `k`, zero included.

The first is the simplicial statement `SSet.mayerVietorisδ_functor_naturality` for the pushout
square `TopCat.isPushout_toSSet_inter_smallSingularSubcomplex`, after cancelling the small-chain
isomorphism `TauCeti.smallSingularHomologyIso`, with which the simplicial identification
`SSet.homologyMapCoefficientsIso` commutes by `SSet.homologyMapCoefficientsIso_hom_naturality`.
The second follows from the first after cancelling the monomorphism
`TauCeti.reducedSingularHomologyι`. The two proofs follow those of Tau Ceti's
`TopCat.mayerVietorisδ_coefficient_naturality` and
`TopCat.reducedMayerVietorisδ_coefficient_naturality`, which compare the connecting morphisms for
two coefficient objects of one category.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, the Mayer–Vietoris
  sequences.
-/

public section

open CategoryTheory Limits AlgebraicTopology TauCeti

universe w v v' u u'

namespace TopCat

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] (R : C)
  {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- `TopCat.mayerVietorisδ_functor_naturality` with the identifications written as
`SSet.homologyMapCoefficientsIso` at the singular simplicial sets, the form in which Tau Ceti
states the connecting morphism. -/
private lemma mayerVietorisδ_functor_naturality_aux (n m : ℕ) (h : m + 1 = n) :
    F.map (mayerVietorisδ R hU hV hUV n m h) ≫
        (SSet.homologyMapCoefficientsIso F R (toSSet.obj (of ↥(U ∩ V))) m).hom =
      (SSet.homologyMapCoefficientsIso F R (toSSet.obj X) n).hom ≫
        mayerVietorisδ (F.obj R) hU hV hUV n m h := by
  -- Both sides are determined on the homology of the singular simplices lying in `U` or in `V`.
  rw [← cancel_epi (F.map (smallSingularHomologyIso R ![U, V] (hU.vecCons hV)
    ((U.iUnion_vecCons_pair V).trans hUV) n).hom), smallSingularHomologyIso_hom,
    ← F.map_comp_assoc, homologyMap_ι_comp_mayerVietorisδ R hU hV hUV n m h,
    SSet.homologyMapCoefficientsIso_hom_naturality_assoc,
    homologyMap_ι_comp_mayerVietorisδ (F.obj R) hU hV hUV n m h]
  exact SSet.mayerVietorisδ_functor_naturality F R _ n m h

/-- **The Mayer–Vietoris connecting morphism of an open cover commutes with an exact functor of
coefficients.** For an additive functor `F` between abelian categories with coproducts that
preserves coproducts and homology, `F` applied to the connecting morphism `Hₙ(X; R) ⟶ Hₘ(U ∩ V; R)`
followed by the identification `F (Hₘ(U ∩ V; R)) ≅ Hₘ(U ∩ V; F R)` is the identification
`F (Hₙ(X; R)) ≅ Hₙ(X; F R)` followed by the connecting morphism with coefficients `F R`. -/
theorem mayerVietorisδ_functor_naturality (n m : ℕ) (h : m + 1 = n) :
    F.map (mayerVietorisδ R hU hV hUV n m h) ≫
        (F.singularHomologyFunctorObjCompIso R m).hom.app (of ↥(U ∩ V)) =
      (F.singularHomologyFunctorObjCompIso R n).hom.app X ≫
        mayerVietorisδ (F.obj R) hU hV hUV n m h := by
  rw [F.singularHomologyFunctorObjCompIso_hom_app_eq_homologyMapCoefficientsIso_hom,
    F.singularHomologyFunctorObjCompIso_hom_app_eq_homologyMapCoefficientsIso_hom]
  -- The composites of the rewritten goal still pass through objects stated with
  -- `singularHomologyFunctor`, so further rewrites give motives that are not type-correct; the
  -- remaining steps are done in the simplicial form of the statement.
  exact mayerVietorisδ_functor_naturality_aux F R hU hV hUV n m h

/-- `TopCat.mayerVietorisδ_functor_naturality` followed by a further morphism `h'`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h'`.
theorem mayerVietorisδ_functor_naturality_assoc (n m : ℕ) (h : m + 1 = n) {Z : D}
    (h' : _ ⟶ Z) :
    F.map (mayerVietorisδ R hU hV hUV n m h) ≫
        (F.singularHomologyFunctorObjCompIso R m).hom.app (of ↥(U ∩ V)) ≫ h' =
      (F.singularHomologyFunctorObjCompIso R n).hom.app X ≫
        mayerVietorisδ (F.obj R) hU hV hUV n m h ≫ h' :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (mayerVietorisδ_functor_naturality
      F R hU hV hUV n m h) h').trans (Category.assoc _ _ _)

/-- **The reduced Mayer–Vietoris connecting morphism of an open cover commutes with an exact
functor of coefficients.** For an additive functor `F` between abelian categories with coproducts
that preserves coproducts and homology, `F` applied to the connecting morphism
`Hₖ₊₁(X; R) ⟶ H̃ₖ(U ∩ V; R)` followed by the identification
`F (H̃ₖ(U ∩ V; R)) ≅ H̃ₖ(U ∩ V; F R)` is the identification `F (Hₖ₊₁(X; R)) ≅ Hₖ₊₁(X; F R)`
followed by the connecting morphism with coefficients `F R`, in every degree `k`. -/
theorem reducedMayerVietorisδ_functor_naturality (k : ℕ) :
    F.map (reducedMayerVietorisδ R hU hV hUV k) ≫
        (F.reducedSingularHomologyFunctorCompIso R k).hom.app (of ↥(U ∩ V)) =
      (F.singularHomologyFunctorObjCompIso R (k + 1)).hom.app X ≫
        reducedMayerVietorisδ (F.obj R) hU hV hUV k := by
  refine (cancel_mono ((reducedSingularHomologyι (F.obj R) k).app (of ↥(U ∩ V)))).1 ?_
  simp only [Category.assoc, Functor.reducedSingularHomologyFunctorCompIso_hom_app_ι,
    ← F.map_comp_assoc, reducedMayerVietorisδ_comp_ι]
  -- `rw` cannot reassociate the right side, whose composite is not type-correct at
  -- reducible transparency.
  exact (mayerVietorisδ_functor_naturality F R hU hV hUV (k + 1) k rfl).trans
    ((congrArg (_ ≫ ·) (reducedMayerVietorisδ_comp_ι (F.obj R) hU hV hUV k).symm).trans
      (Category.assoc _ _ _).symm)

/-- `reducedMayerVietorisδ_functor_naturality` followed by a further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
theorem reducedMayerVietorisδ_functor_naturality_assoc (k : ℕ) {Z : _} (g' : _ ⟶ Z) :
    F.map (reducedMayerVietorisδ R hU hV hUV k) ≫
        (F.reducedSingularHomologyFunctorCompIso R k).hom.app (of ↥(U ∩ V)) ≫ g' =
      (F.singularHomologyFunctorObjCompIso R (k + 1)).hom.app X ≫
        reducedMayerVietorisδ (F.obj R) hU hV hUV k ≫ g' :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (reducedMayerVietorisδ_functor_naturality ..) g').trans (Category.assoc _ _ _)

end TopCat

end
