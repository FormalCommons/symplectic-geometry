/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# The relative singular chain functor: homology and the quotient map

Tau Ceti's relative singular chain functor `TopPair.singularChainComplexFunctor C` sends a
coefficient object `R` and a topological pair `P` to the relative chains of `P`, but only up to
unfolding (`TopPair.singularChainComplexFunctor_obj_obj`). This file gives the resulting
isomorphism between the homology of `((TopPair.singularChainComplexFunctor C).obj R).obj P` in
degree `n` and the relative singular homology `P.singularHomology R n`
(`TopPair.singularChainComplexFunctorHomologyIso`), so that results on relative singular homology
apply to the homology of complexes built with the functor. For maps, the map that the functor's
complexes induce on homology is an isomorphism exactly when the induced map on relative singular
homology is (`TopPair.isIso_homologyMap_singularChainComplexFunctor_obj_map_iff`).

The quotient map from the singular chains of the ambient space of `P` onto the relative chains,
with the functor's complex as target, is `TopPair.singularChainComplexFunctorπ`: Tau Ceti's
`TopPair.singularChainComplexπ` followed by the identification above. Its components are those of
the two maps (`TopPair.singularChainComplexFunctorπ_f`), it is an epimorphism, and it is natural
in maps of pairs (`TopPair.singularChainComplexFunctorπ_pair_naturality`, and its form followed
by a chain map, `TopPair.singularChainComplexFunctorπ_pair_naturality_assoc`). The latter is
written by hand, after Tau Ceti's `TopPair.singularChainComplexπ_pair_naturality_assoc`, from
which it follows.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]

section Homology

variable [CategoryWithHomology C]

/-- The homology in degree `n` of the relative singular chains of `P`, as the functor
`TopPair.singularChainComplexFunctor C` gives them, is the relative singular homology of `P`. -/
def singularChainComplexFunctorHomologyIso (P : TopPair.{w}) (R : C) (n : ℕ) :
    (((singularChainComplexFunctor C).obj R).obj P).homology n ≅ P.singularHomology R n :=
  eqToIso (by rw [singularChainComplexFunctor_obj_obj])

/-- The isomorphism `TopPair.singularChainComplexFunctorHomologyIso` is the transport along
`TopPair.singularChainComplexFunctor_obj_obj`. -/
theorem singularChainComplexFunctorHomologyIso_hom (P : TopPair.{w}) (R : C) (n : ℕ) :
    (singularChainComplexFunctorHomologyIso P R n).hom =
      eqToHom (by rw [singularChainComplexFunctor_obj_obj]) :=
  (rfl)

/-- The map induced on homology in degree `n` by the chain map that the functor
`TopPair.singularChainComplexFunctor C` gives to a map of pairs `f` is an isomorphism if and only
if the map `TopPair.singularHomologyMap f R n` induced on relative singular homology is. -/
theorem isIso_homologyMap_singularChainComplexFunctor_obj_map_iff {P P' : TopPair.{w}}
    (f : P ⟶ P') (R : C) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (((singularChainComplexFunctor C).obj R).map f) n) ↔
      IsIso (P.singularHomologyMap f R n) := by
  rw [singularChainComplexFunctor_obj_map, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, isIso_comp_left_iff, isIso_comp_right_iff]

end Homology

/-- The quotient map from the singular chains of the ambient space of a pair `P` onto its relative
singular chains, with the relative chains read as the value of the functor
`TopPair.singularChainComplexFunctor C` at `R` and `P`: Tau Ceti's `TopPair.singularChainComplexπ`
followed by the identification `TopPair.singularChainComplexFunctor_obj_obj`. -/
def singularChainComplexFunctorπ (P : TopPair.{w}) (R : C) :
    (toSSetPair.obj P).right.chainComplex R ⟶ ((singularChainComplexFunctor C).obj R).obj P :=
  P.singularChainComplexπ R ≫ eqToHom (singularChainComplexFunctor_obj_obj P R).symm

theorem singularChainComplexFunctorπ_def (P : TopPair.{w}) (R : C) :
    P.singularChainComplexFunctorπ R =
      P.singularChainComplexπ R ≫ eqToHom (singularChainComplexFunctor_obj_obj P R).symm :=
  (rfl)

/-- The component in degree `n` of `TopPair.singularChainComplexFunctorπ` is that of Tau Ceti's
quotient map `TopPair.singularChainComplexπ`, followed by the component of the identification
`TopPair.singularChainComplexFunctor_obj_obj`. -/
theorem singularChainComplexFunctorπ_f (P : TopPair.{w}) (R : C) (n : ℕ) :
    (P.singularChainComplexFunctorπ R).f n = (P.singularChainComplexπ R).f n ≫
      (eqToHom (singularChainComplexFunctor_obj_obj P R).symm).f n := by
  rw [singularChainComplexFunctorπ_def, HomologicalComplex.comp_f]

/-- Followed by the identification `TopPair.singularChainComplexFunctor_obj_obj`, the quotient map
`TopPair.singularChainComplexFunctorπ` is Tau Ceti's `TopPair.singularChainComplexπ`. -/
@[reassoc (attr := simp)]
theorem singularChainComplexFunctorπ_comp_eqToHom (P : TopPair.{w}) (R : C) :
    P.singularChainComplexFunctorπ R ≫ eqToHom (singularChainComplexFunctor_obj_obj P R) =
      P.singularChainComplexπ R := by
  rw [singularChainComplexFunctorπ_def, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- The quotient map `TopPair.singularChainComplexFunctorπ` is an epimorphism, as Tau Ceti's
`TopPair.singularChainComplexπ` is. -/
instance epi_singularChainComplexFunctorπ (P : TopPair.{w}) (R : C) :
    Epi (P.singularChainComplexFunctorπ R) := by
  rw [singularChainComplexFunctorπ_def]
  infer_instance

/-- The quotient map `TopPair.singularChainComplexFunctorπ` is natural in maps of pairs `f`: the
map of singular chains of the ambient spaces followed by the quotient map of the target pair is
the quotient map of the source pair followed by the map of relative chains that the functor
`TopPair.singularChainComplexFunctor C` gives `f`. -/
-- No `reassoc`: the source of `singularChainComplexFunctorπ` is the ambient chain complex only up
-- to unfolding `toSSetPair`, so the generated lemma would come out unassociated. The `_assoc` form
-- below is written by hand, as Tau Ceti does for `TopPair.singularChainComplexπ_pair_naturality`.
@[simp]
theorem singularChainComplexFunctorπ_pair_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (R : C) :
    SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) R ≫ P'.singularChainComplexFunctorπ R =
      P.singularChainComplexFunctorπ R ≫ ((singularChainComplexFunctor C).obj R).map f := by
  rw [singularChainComplexFunctorπ_def, singularChainComplexFunctorπ_def,
    singularChainComplexFunctor_obj_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact singularChainComplexπ_pair_naturality_assoc f _ _

/-- The naturality square `TopPair.singularChainComplexFunctorπ_pair_naturality`, followed by a
chain map `h` out of the relative chains of the target pair, as the functor gives them. -/
@[simp↓]
theorem singularChainComplexFunctorπ_pair_naturality_assoc {P P' : TopPair.{w}} (f : P ⟶ P')
    (R : C) {K : ChainComplex C ℕ} (h : ((singularChainComplexFunctor C).obj R).obj P' ⟶ K) :
    SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) R ≫
        P'.singularChainComplexFunctorπ R ≫ h =
      P.singularChainComplexFunctorπ R ≫ ((singularChainComplexFunctor C).obj R).map f ≫ h := by
  rw [singularChainComplexFunctorπ_def, singularChainComplexFunctorπ_def,
    singularChainComplexFunctor_obj_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- The left side is associated only up to unfolding `toSSetPair`; reassociate it by hand.
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (singularChainComplexπ_pair_naturality_assoc f R (eqToHom _ ≫ h))

end TopPair

end
