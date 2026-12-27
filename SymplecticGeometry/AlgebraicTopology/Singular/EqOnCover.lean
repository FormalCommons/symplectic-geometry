/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import TauCeti.Data.Set.Lattice
import TauCeti.Topology.Sets.FinTwo

/-!
# Maps that agree on the members of an open cover

Singular homology sees a map only through its restrictions to the members of an open cover: by
the small-chain theorem, every homology class is represented by a cycle each of whose simplices
lies in one member of the cover.

* `TopCat.homologyMap_eq_of_chainComplexMap_smallSingularSubcomplex_ι_comp_eq`: two chain maps
  out of the singular chains of a space that agree on the chains subordinate to an open cover
  induce the same map on homology.
* `ContinuousMap.homologyMap_add_eq_of_eqOn_swap`: let `Y = U ∪ V` with `U`, `V` open, and let
  `f₁ f₂ g₁ g₂ : C(Y, X)` be such that `f₁ = g₁` and `f₂ = g₂` on `U`, while `f₁ = g₂` and
  `f₂ = g₁` on `V`. Then `f₁_* + f₂_* = g₁_* + g₂_*` on singular homology, in every degree and with
  any coefficients. On a simplex lying in `U` or in `V` the two pairs of composites coincide, so
  the two sums of chain maps agree on small chains.

Homology is read, as in `SymplecticGeometry.AlgebraicTopology.Singular.HomologyMap`, as
`SSet.homologyMap (TopCat.toSSet.map _)`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1, Proposition 2.21.
-/

public section

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C] (R : C)

namespace TopCat

/-- Two chain maps out of the singular chains of `X` that agree on the chains subordinate to an
open cover `U` of `X` induce the same map on homology, in every degree. -/
theorem homologyMap_eq_of_chainComplexMap_smallSingularSubcomplex_ι_comp_eq {X : TopCat.{w}}
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
    {K : ChainComplex C ℕ} {φ ψ : (toSSet.obj X).chainComplex R ⟶ K}
    (h : SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R ≫ φ =
      SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R ≫ ψ) (n : ℕ) :
    HomologicalComplex.homologyMap φ n = HomologicalComplex.homologyMap ψ n := by
  have := TauCeti.isIso_homologyMap_smallSingularChainι R U hU hcov n
  rw [← cancel_epi (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R) n),
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h]

end TopCat

namespace ContinuousMap

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- Let `Y = U ∪ V` with `U` and `V` open, and let `f₁ f₂ g₁ g₂ : C(Y, X)` satisfy `f₁ = g₁`,
`f₂ = g₂` on `U` and `f₁ = g₂`, `f₂ = g₁` on `V`. Then the maps they induce on singular homology
satisfy `f₁_* + f₂_* = g₁_* + g₂_*`, in every degree `n` and with coefficients `R` in any preadditive
category with coproducts and homology. -/
theorem homologyMap_add_eq_of_eqOn_swap {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {f₁ f₂ g₁ g₂ : C(Y, X)} (h₁U : Set.EqOn f₁ g₁ U)
    (h₂U : Set.EqOn f₂ g₂ U) (h₁V : Set.EqOn f₁ g₂ V) (h₂V : Set.EqOn f₂ g₁ V) (n : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f₁)) R n +
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f₂)) R n =
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom g₁)) R n +
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom g₂)) R n := by
  -- maps that agree on `S` induce the same chain map on the singular chains of `S`
  have hres : ∀ {S : Set Y} {a b : C(Y, X)}, Set.EqOn a b S →
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))) R ≫
          SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom a)) R =
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))) R ≫
          SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom b)) R := by
    intro S a b h
    have hab : TopCat.ofHom (ContinuousMap.subtypeVal S) ≫ TopCat.ofHom a =
        TopCat.ofHom (ContinuousMap.subtypeVal S) ≫ TopCat.ofHom b := by
      ext x
      exact h x.property
    simp only [← Functor.map_comp, hab]
  rw [← HomologicalComplex.homologyMap_add, ← HomologicalComplex.homologyMap_add]
  refine TopCat.homologyMap_eq_of_chainComplexMap_smallSingularSubcomplex_ι_comp_eq R
    (X := TopCat.of Y) ![U, V] (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV) ?_ n
  rw [← sub_eq_zero, ← Preadditive.comp_sub]
  refine TopCat.chainComplexMap_smallSingularSubcomplex_ι_comp_eq_zero _ _ <|
    Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    rw [Preadditive.comp_sub, sub_eq_zero, Preadditive.comp_add, Preadditive.comp_add]
  · exact congrArg₂ (· + ·) (hres h₁U) (hres h₂U)
  · exact (add_comm _ _).trans (congrArg₂ (· + ·) (hres h₂V) (hres h₁V))

end ContinuousMap

end
