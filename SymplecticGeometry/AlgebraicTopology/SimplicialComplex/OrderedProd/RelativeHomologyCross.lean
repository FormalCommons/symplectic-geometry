/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.RelativeAffineShuffle
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffinePairHomology

/-!
# The relative simplicial–singular comparison and the cross product of pairs

Let `K` and `K'` be abstract simplicial complexes on linearly ordered types whose ordered product
has finitely many faces, let `L ≤ M` be families of faces of `K` and `L' ≤ M'` families of faces
of `K'`, each closed under nonempty subsets, and let `k` be a commutative ring. Write `|M|` for
the polyhedron of `M` in `|K|`, and `A ⊆ |M|`, `B ⊆ |M'|` for the polyhedra of `L` and `L'` read
in `|M|` and `|M'|`.

The relative staircase product `TauCeti.OrderedSimplicialChain.relativeStaircaseProdCycles` sends
a relative `p`-cycle `a` of `(M, L)` and a relative `q`-cycle `b` of `(M', L')` to a relative
`n`-cycle of the staircase product pair `(M.orderedProdLex M', L.orderedProdLex M' ⊔
M.orderedProdLex L')`, for `p + q = n`. This file shows that the comparison of relative ordered
simplicial homology with relative singular homology,
`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology`, carries the class of that cycle to
the cross product of pairs `TopCat.singularHomologyCrossRelPair` of the classes of `a` and `b`,
with the unitor `k ⊗ k ≅ k` on coefficients, read in the pair of polyhedra of the staircase product
through `AbstractSimplicialComplex.orderedProdLexPolyhedronPairIso`, which on ambient spaces is the
inverse of `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph`
(`singularHomologyCrossRelPair_relativeOrderedSimplicialHomologyIsoSingularHomology`, in the
namespace `TauCeti.OrderedSimplicialChain`).

The proof passes to chains. The comparison is the homology map of the relative affine singular
chain map (`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap`), the
cross product of the classes of two cycles is the class of their tensor product
(`HomologicalComplex.homologyπ_tensorHom_homologyCross`), and on chains the shuffle map of the
pairs carries the tensor product of the relative affine chains to the relative affine chain of the
relative staircase product
(`TauCeti.OrderedSimplicialChain.shufflePair_relativeAffineSingularChainMap`). The passage from
classes to cycles and back follows Tau Ceti's
`TauCeti.homologyMap_cubicalCrossProduct_homologyCross_homologyπ`, which does the same for the
cubical cross product.

## Main results

* `singularHomologyCrossRelPair_relativeOrderedSimplicialHomologyIsoSingularHomology`, in
  `TauCeti.OrderedSimplicialChain`: the comparison carries the class of the relative staircase
  product of two relative cycles to the cross product of pairs of their classes.

## References

* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.B (the relative cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

namespace TauCeti.OrderedSimplicialChain

open _root_.AbstractSimplicialComplex TensorProduct HomologicalComplex
open _root_.PreAbstractSimplicialComplex (orderedProdLex_sup_orderedProdLex_le)

variable {α β : Type u} [LinearOrder α] [LinearOrder β] {K : _root_.AbstractSimplicialComplex α}
  {K' : _root_.AbstractSimplicialComplex β} {k : Type u} [CommRing k]
  {M L : PreAbstractSimplicialComplex α} {M' L' : PreAbstractSimplicialComplex β}

/-- **The simplicial–singular comparison carries the staircase product to the cross product of
pairs.** Let `a` be a relative `p`-cycle of `(M, L)` and `b` a relative `q`-cycle of `(M', L')`,
with `L ≤ M`, `L' ≤ M'` and `p + q = n`. Send their classes to the relative singular homology of
the pairs of polyhedra by `relativeOrderedSimplicialHomologyIsoSingularHomology`, and move them
along `TopPair.ofSubsetPreimageValIso` to the pairs of subsets `(|M|, A)` and `(|M'|, B)`. Their
cross product of pairs `TopCat.singularHomologyCrossRelPair`, followed by the unitor `k ⊗ k ≅ k`
on coefficients and by `orderedProdLexPolyhedronPairIso`, is the image under the comparison for
the staircase product pair of the class of the relative staircase product
`relativeStaircaseProdCycles k M L M' L' p q n hn a b`. -/
theorem singularHomologyCrossRelPair_relativeOrderedSimplicialHomologyIsoSingularHomology
    (hprod : (K.orderedProd K').faces.Finite) (h : L ≤ M) (h' : L' ≤ M') {p q n : ℕ}
    (hn : p + q = n) (a : (relativeOrderedSimplicialChainComplex K k M L).cycles p)
    (b : (relativeOrderedSimplicialChainComplex K' k M' L').cycles q) :
    (TopCat.singularHomologyCrossRelPair (TopCat.of (realizationPolyhedron K M))
          (TopCat.of (realizationPolyhedron K' M'))
          (Subtype.val ⁻¹' realizationPolyhedron K L) (Subtype.val ⁻¹' realizationPolyhedron K' L')
          (ModuleCat.of k k) (ModuleCat.of k k) p q n hn ≫
        TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} k))).hom _ n ≫
        TopPair.singularHomologyMap (K.orderedProdLexPolyhedronPairIso K' hprod h h').hom
          (ModuleCat.of k k) n).hom
      ((TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso
            (X := TopCat.of (Realization K)) (realizationPolyhedron_mono h)).inv
            (ModuleCat.of k k) p).hom
          ((relativeOrderedSimplicialHomologyIsoSingularHomology K k h p).hom.hom
            ((relativeOrderedSimplicialChainComplex K k M L).homologyπ p a)) ⊗ₜ[k]
        (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso
            (X := TopCat.of (Realization K')) (realizationPolyhedron_mono h')).inv
            (ModuleCat.of k k) q).hom
          ((relativeOrderedSimplicialHomologyIsoSingularHomology K' k h' q).hom.hom
            ((relativeOrderedSimplicialChainComplex K' k M' L').homologyπ q b))) =
    (relativeOrderedSimplicialHomologyIsoSingularHomology (K.orderedProdLex K') k
        (orderedProdLex_sup_orderedProdLex_le h h') n).hom.hom
      ((relativeOrderedSimplicialChainComplex (K.orderedProdLex K') k (M.orderedProdLex M')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L')).homologyπ n
          (relativeStaircaseProdCycles k M L M' L' p q n hn a b)) := by
  subst hn
  simp only [relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap,
    TopPair.singularHomologyCoefficientMap_def, TopCat.singularHomologyCrossRelPair_def]
  -- a map of pairs acts on homology as the homology map of its chain map, by definition
  dsimp only [TopPair.singularHomologyMap, SSetPair.homologyMap]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, moduleCat_homologyMap_homologyπ]
  have hcross := fun c d ↦ ConcreteCategory.congr_hom (homologyπ_tensorHom_homologyCross
    ((TopPair.ofSubset (Subtype.val ⁻¹' realizationPolyhedron K L :
      Set (TopCat.of (realizationPolyhedron K M)))).singularChainComplex (ModuleCat.of k k))
    ((TopPair.ofSubset (Subtype.val ⁻¹' realizationPolyhedron K' L' :
      Set (TopCat.of (realizationPolyhedron K' M')))).singularChainComplex (ModuleCat.of k k))
    p q (p + q) rfl) (c ⊗ₜ d)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at hcross
  rw [hcross]
  -- the homology maps are applied with `ModuleCat.Hom.hom`, the lemma with `ConcreteCategory.hom`
  erw [moduleCat_homologyMap_homologyπ,
    moduleCat_homologyMap_homologyπ, moduleCat_homologyMap_homologyπ]
  refine congrArg _ (moduleCat_iCycles_injective _ _ ?_)
  simp only [moduleCat_iCycles_cyclesMap_apply]
  have hcc := fun c d ↦ ConcreteCategory.congr_hom (cyclesCross_iCycles
    ((TopPair.ofSubset (Subtype.val ⁻¹' realizationPolyhedron K L :
      Set (TopCat.of (realizationPolyhedron K M)))).singularChainComplex (ModuleCat.of k k))
    ((TopPair.ofSubset (Subtype.val ⁻¹' realizationPolyhedron K' L' :
      Set (TopCat.of (realizationPolyhedron K' M')))).singularChainComplex (ModuleCat.of k k))
    p q (p + q) rfl) (c ⊗ₜ d)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at hcc
  -- the cycles of the tensor product are those of `cyclesCross` only up to unfolding the
  -- relative singular chain complexes, so `rw` does not see them
  erw [hcc]
  simp only [moduleCat_iCycles_cyclesMap_apply, iCycles_relativeStaircaseProdCycles,
    LinearEquiv.cast_apply, cast_eq]
  have key := shufflePair_relativeAffineSingularChainMap hprod h h'
    (((relativeOrderedSimplicialChainComplex K k M L).iCycles p).hom a)
    (((relativeOrderedSimplicialChainComplex K' k M' L').iCycles q).hom b)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at key
  exact key

end TauCeti.OrderedSimplicialChain

end
