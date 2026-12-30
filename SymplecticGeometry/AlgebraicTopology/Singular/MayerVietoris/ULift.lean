/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import SymplecticGeometry.AlgebraicTopology.Singular.ULift
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris.ULift

/-!
# The singular Mayer–Vietoris connecting morphism across universes

Let `X : TopCat.{v}` be covered by open sets `U` and `V`. The universe lift
`TopCat.uliftFunctor.{u}.obj X` is covered by the preimages `U'` and `V'` of `U` and `V` under the
inverse of the homeomorphism `X.uliftFunctorObjHomeo : X ≃ₜ TopCat.uliftFunctor.obj X`, and the
lift of a subspace `S` of `X` maps to each subspace of the lift containing the image of `S`
(`TopCat.uliftFunctorObjSubtypeHom`, from `SymplecticGeometry.AlgebraicTopology.Singular.ULift`).
This file shows that the comparison of singular homology across universes
`TopCat.uliftSingularHomologyIso` commutes with Tau Ceti's Mayer–Vietoris connecting morphism
`TopCat.mayerVietorisδ`
(`TopCat.map_mayerVietorisδ_comp_uliftSingularHomologyIso_hom`), and with the reduced one
`TopCat.reducedMayerVietorisδ` followed by the inclusion `TauCeti.reducedSingularHomologyι` of
reduced into ordinary homology
(`TopCat.map_reducedMayerVietorisδ_ι_comp_uliftSingularHomologyIso_hom`).

The connecting morphism is that of the pushout square
`TopCat.isPushout_toSSet_inter_smallSingularSubcomplex` of singular simplicial sets, read through
the small-chain isomorphism. The universe lift of that square maps to the square of the lifted
cover; on the corner of small simplices this map is given by the universal property of the lifted
pushout (`TopCat.uliftSmallSingularSubcomplexHom`), and it is compatible with the inclusions into
the singular simplicial sets (`TopCat.uliftSmallSingularSubcomplexHom_ι`). The result then follows
from the library's simplicial statement `SSet.map_mayerVietorisδ_comp_uliftHomologyIso_hom` and
Tau Ceti's naturality of the connecting morphism in maps of squares,
`SSet.mayerVietorisδ_naturality`. The proof adapts two of Tau Ceti's proofs, in which everything
lies in one universe: from `TopCat.mayerVietorisδ_coefficient_naturality` it takes its structure,
which cancels the isomorphism on the homology of small chains, rewrites both sides with
`TopCat.homologyMap_ι_comp_mayerVietorisδ` and ends with a simplicial naturality statement; from
`TopCat.mayerVietorisδ_naturality` it takes the application of `SSet.mayerVietorisδ_naturality`
to a map of pushout squares.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, the
  Mayer–Vietoris sequences.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TopCat
variable {X : TopCat.{v}}

variable (U V : Set X)

/-- The universe lift of the subcomplex of singular simplices of `X` lying in `U` or in `V` maps to
the subcomplex of singular simplices of the lift lying in the preimage of `U` or in that of `V`
under the inverse of `X.uliftFunctorObjHomeo`. It is defined by the universal property of the
lifted pushout square `TopCat.isPushout_toSSet_inter_smallSingularSubcomplex`, and it is compatible
with the inclusions into the singular simplicial sets by
`TopCat.uliftSmallSingularSubcomplexHom_ι`. -/
def uliftSmallSingularSubcomplexHom :
    SSet.uliftFunctor.{u}.obj (X.smallSingularSubcomplex ![U, V] : SSet) ⟶
      ((uliftFunctor.{u}.obj X).smallSingularSubcomplex
        ![X.uliftFunctorObjHomeo.{u}.symm ⁻¹' U, X.uliftFunctorObjHomeo.symm ⁻¹' V] : SSet) :=
  ((isPushout_toSSet_inter_smallSingularSubcomplex U V).map SSet.uliftFunctor.{u}).desc
    (uliftToSSetSubtypeHom (mapsTo_uliftFunctorObjHomeo_preimage_symm U) ≫
      toSmallSingularSubcomplex _ (Matrix.cons_val_zero _ _).superset)
    (uliftToSSetSubtypeHom (mapsTo_uliftFunctorObjHomeo_preimage_symm V) ≫
      toSmallSingularSubcomplex _
        ((Matrix.cons_val_one _ _).trans (Matrix.cons_val_zero _ _)).superset) (by
      have hUV := (mapsTo_uliftFunctorObjHomeo_preimage_symm.{v, u} U).inter_inter
        (mapsTo_uliftFunctorObjHomeo_preimage_symm V)
      rw [uliftFunctor_map_toSSet_map_inclusion_comp_uliftToSSetSubtypeHom_assoc _
          Set.inter_subset_left hUV,
        uliftFunctor_map_toSSet_map_inclusion_comp_uliftToSSetSubtypeHom_assoc _
          Set.inter_subset_right hUV]
      exact congrArg (_ ≫ ·) (isPushout_toSSet_inter_smallSingularSubcomplex _ _).w)

/-- On the lift of the singular simplicial set of `U`, the map
`TopCat.uliftSmallSingularSubcomplexHom` is `TopCat.uliftToSSetSubtypeHom` followed by the inclusion
into the small subcomplex of the lift. -/
@[reassoc]
lemma map_toSmallSingularSubcomplex_left_comp_uliftSmallSingularSubcomplexHom :
    SSet.uliftFunctor.{u}.map
        (toSmallSingularSubcomplex ![U, V] (Matrix.cons_val_zero U ![V]).superset) ≫
      uliftSmallSingularSubcomplexHom U V =
    uliftToSSetSubtypeHom (mapsTo_uliftFunctorObjHomeo_preimage_symm U) ≫
      toSmallSingularSubcomplex _ (Matrix.cons_val_zero _ _).superset :=
  IsPushout.inl_desc ..

/-- On the lift of the singular simplicial set of `V`, the map
`TopCat.uliftSmallSingularSubcomplexHom` is `TopCat.uliftToSSetSubtypeHom` followed by the inclusion
into the small subcomplex of the lift. -/
@[reassoc]
lemma map_toSmallSingularSubcomplex_right_comp_uliftSmallSingularSubcomplexHom :
    SSet.uliftFunctor.{u}.map (toSmallSingularSubcomplex ![U, V]
        ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset) ≫
      uliftSmallSingularSubcomplexHom U V =
    uliftToSSetSubtypeHom (mapsTo_uliftFunctorObjHomeo_preimage_symm V) ≫
      toSmallSingularSubcomplex _
        ((Matrix.cons_val_one _ _).trans (Matrix.cons_val_zero _ _)).superset :=
  IsPushout.inr_desc ..

/-- The map `TopCat.uliftSmallSingularSubcomplexHom` followed by the inclusion of the small
subcomplex of the lift is the universe lift of the inclusion of the small subcomplex of `X`,
followed by the inverse of `TopCat.toSSetUliftIso`. -/
@[reassoc (attr := simp)]
lemma uliftSmallSingularSubcomplexHom_ι :
    uliftSmallSingularSubcomplexHom U V ≫ (smallSingularSubcomplex _ _).ι =
      SSet.uliftFunctor.{u}.map (X.smallSingularSubcomplex ![U, V]).ι ≫
        (toSSetUliftIso X).inv := by
  refine ((isPushout_toSSet_inter_smallSingularSubcomplex U V).map
    SSet.uliftFunctor.{u}).hom_ext ?_ ?_
  · rw [map_toSmallSingularSubcomplex_left_comp_uliftSmallSingularSubcomplexHom_assoc,
      toSmallSingularSubcomplex_ι, ← Functor.map_comp_assoc, toSmallSingularSubcomplex_ι,
      uliftFunctor_map_toSSet_map_comp_toSSetUliftIso_inv,
      uliftToSSetSubtypeHom_comp_toSSet_map_subtypeVal]
  · rw [map_toSmallSingularSubcomplex_right_comp_uliftSmallSingularSubcomplexHom_assoc,
      toSmallSingularSubcomplex_ι, ← Functor.map_comp_assoc, toSmallSingularSubcomplex_ι,
      uliftFunctor_map_toSSet_map_comp_toSSetUliftIso_inv,
      uliftToSSetSubtypeHom_comp_toSSet_map_subtypeVal]

variable {k : Type w} [Ring k] {U V} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- **The comparison of singular homology across universes commutes with the Mayer–Vietoris
connecting morphism.** Let `X : TopCat.{v}` be covered by open sets `U` and `V`, and let
`M : ModuleCat.{v} k`. The universe lift of the connecting morphism `Hₙ(X; M) ⟶ Hₘ(U ∩ V; M)`,
followed by the comparison `TopCat.uliftSingularHomologyIso` for `U ∩ V` and by the map induced by
`TopCat.uliftFunctorObjSubtypeHom` from the lift of `U ∩ V` to `U' ∩ V'`, is the comparison for `X`
followed by the connecting morphism of the cover of the lift of `X` by `U'` and `V'`, with
coefficients in the lift of `M`. Here `U'` and `V'` are the preimages of `U` and `V` under the
inverse of the homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X`. -/
@[reassoc]
theorem map_mayerVietorisδ_comp_uliftSingularHomologyIso_hom (M : ModuleCat.{v} k) (n m : ℕ)
    (h : m + 1 = n) :
    (ModuleCat.uliftFunctor.{u} k).map (mayerVietorisδ M hU hV hUV n m h) ≫
        ((of ↥(U ∩ V)).uliftSingularHomologyIso M m).hom ≫
          SSet.homologyMap (toSSet.map (uliftFunctorObjSubtypeHom
            ((mapsTo_uliftFunctorObjHomeo_preimage_symm.{v, u} U).inter_inter
              (mapsTo_uliftFunctorObjHomeo_preimage_symm V)))) _ m =
      (X.uliftSingularHomologyIso M n).hom ≫
        mayerVietorisδ ((ModuleCat.uliftFunctor.{u} k).obj M)
          (hU.preimage X.uliftFunctorObjHomeo.{u}.symm.continuous)
          (hV.preimage X.uliftFunctorObjHomeo.{u}.symm.continuous)
          (by rw [← Set.preimage_union, hUV, Set.preimage_univ]) n m h := by
  have : IsIso (SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι M n) := by
    rw [SSet.homologyMap, ← TauCeti.smallSingularHomologyIso_hom M ![U, V] (hU.vecCons hV)
      ((U.iUnion_vecCons_pair V).trans hUV)]
    infer_instance
  -- The map from small-chain homology is an isomorphism, so it suffices to compare after it.
  rw [← cancel_epi ((ModuleCat.uliftFunctor.{u} k).map
      (SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι M n)),
    ← Functor.map_comp_assoc, homologyMap_ι_comp_mayerVietorisδ M hU hV hUV n m h,
    uliftSingularHomologyIso_hom,
    Category.assoc, SSet.map_mayerVietorisδ_comp_uliftHomologyIso_hom_assoc,
    ← SSet.homologyMap_comp, ← uliftToSSetSubtypeHom_def, uliftSingularHomologyIso_hom,
    Category.assoc, SSet.map_homologyMap_comp_uliftHomologyIso_hom_assoc,
    ← SSet.homologyMap_comp_assoc, ← uliftSmallSingularSubcomplexHom_ι,
    SSet.homologyMap_comp_assoc, homologyMap_ι_comp_mayerVietorisδ _ _ _ _ n m h]
  congr 1
  exact SSet.mayerVietorisδ_naturality ((ModuleCat.uliftFunctor.{u} k).obj M)
    (sq := (isPushout_toSSet_inter_smallSingularSubcomplex U V).map SSet.uliftFunctor.{u})
    (sq' := isPushout_toSSet_inter_smallSingularSubcomplex _ _)
    (ht := uliftFunctor_map_toSSet_map_inclusion_comp_uliftToSSetSubtypeHom _ _ _ _)
    (hl := uliftFunctor_map_toSSet_map_inclusion_comp_uliftToSSetSubtypeHom _ _ _ _)
    (hr := map_toSmallSingularSubcomplex_left_comp_uliftSmallSingularSubcomplexHom U V)
    (hb := map_toSmallSingularSubcomplex_right_comp_uliftSmallSingularSubcomplexHom U V)
    (n := n) (m := m) (h := h)

/-- The comparison of singular homology across universes commutes with the reduced Mayer–Vietoris
connecting morphism `Hₙ₊₁(X; M) ⟶ H̃ₙ(U ∩ V; M)` followed by the inclusion of reduced into ordinary
homology, in every degree `n`, in the form of
`TopCat.map_mayerVietorisδ_comp_uliftSingularHomologyIso_hom`. -/
theorem map_reducedMayerVietorisδ_ι_comp_uliftSingularHomologyIso_hom (M : ModuleCat.{v} k)
    (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (reducedMayerVietorisδ M hU hV hUV n ≫
        (TauCeti.reducedSingularHomologyι M n).app (of ↥(U ∩ V))) ≫
        ((of ↥(U ∩ V)).uliftSingularHomologyIso M n).hom ≫
          SSet.homologyMap (toSSet.map (uliftFunctorObjSubtypeHom
            ((mapsTo_uliftFunctorObjHomeo_preimage_symm.{v, u} U).inter_inter
              (mapsTo_uliftFunctorObjHomeo_preimage_symm V)))) _ n =
      (X.uliftSingularHomologyIso M (n + 1)).hom ≫
        reducedMayerVietorisδ ((ModuleCat.uliftFunctor.{u} k).obj M)
          (hU.preimage X.uliftFunctorObjHomeo.{u}.symm.continuous)
          (hV.preimage X.uliftFunctorObjHomeo.{u}.symm.continuous)
          (by rw [← Set.preimage_union, hUV, Set.preimage_univ]) n ≫
        (TauCeti.reducedSingularHomologyι _ n).app _ := by
  rw [reducedMayerVietorisδ_comp_ι, reducedMayerVietorisδ_comp_ι]
  exact map_mayerVietorisδ_comp_uliftSingularHomologyIso_hom hU hV hUV M (n + 1) n rfl

/-- `map_reducedMayerVietorisδ_ι_comp_uliftSingularHomologyIso_hom` followed by a further
morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
theorem map_reducedMayerVietorisδ_ι_comp_uliftSingularHomologyIso_hom_assoc (M : ModuleCat.{v} k)
    (n : ℕ) {Z : _} (g' : _ ⟶ Z) :
    (ModuleCat.uliftFunctor.{u} k).map (reducedMayerVietorisδ M hU hV hUV n ≫
        (TauCeti.reducedSingularHomologyι M n).app (of ↥(U ∩ V))) ≫
        ((of ↥(U ∩ V)).uliftSingularHomologyIso M n).hom ≫
          SSet.homologyMap (toSSet.map (uliftFunctorObjSubtypeHom
            ((mapsTo_uliftFunctorObjHomeo_preimage_symm.{v, u} U).inter_inter
              (mapsTo_uliftFunctorObjHomeo_preimage_symm V)))) _ n ≫ g' =
      (X.uliftSingularHomologyIso M (n + 1)).hom ≫
        reducedMayerVietorisδ ((ModuleCat.uliftFunctor.{u} k).obj M)
          (hU.preimage X.uliftFunctorObjHomeo.{u}.symm.continuous)
          (hV.preimage X.uliftFunctorObjHomeo.{u}.symm.continuous)
          (by rw [← Set.preimage_union, hUV, Set.preimage_univ]) n ≫
        (TauCeti.reducedSingularHomologyι _ n).app _ ≫ g' :=
  ((Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
   Category.assoc _ _ _).symm.trans <|
    (eq_whisker (map_reducedMayerVietorisδ_ι_comp_uliftSingularHomologyIso_hom ..) g').trans <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
      Category.assoc _ _ _

end TopCat

end
