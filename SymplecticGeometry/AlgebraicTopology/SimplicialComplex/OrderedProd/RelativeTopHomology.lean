/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.IsPseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.RelativeStaircase
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopHomology
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.AffineShuffle
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Products of relative top cycles in top-degree relative homology

Let `K` and `L` be pseudomanifolds of dimensions `k` and `l`
(`PreAbstractSimplicialComplex.IsPseudomanifold`) inside abstract simplicial complexes `A` and `B`
on linearly ordered vertex types, and let `e : ℤ ≃+* S` be a ring isomorphism onto a commutative
ring. The library has two products of relative top cycles of `K` and `L`:

* the integral one, `PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv`,
  which sends `z ⊗ w` to a relative top cycle of the staircase product `K.orderedProdLex L`;
* the relative staircase product of relative cycles,
  `TauCeti.OrderedSimplicialChain.relativeStaircaseProdCycles`, which sends a relative cycle of
  `(K, ∂K)` and one of `(L, ∂L)` to a relative cycle of the pair
  `(K.orderedProdLex L, ∂K.orderedProdLex L ⊔ K.orderedProdLex ∂L)` in `A.orderedProdLex B`.

The second pair has the same relative chains as `(K.orderedProdLex L, ∂(K.orderedProdLex L))`,
since the two families of faces agree
(`PreAbstractSimplicialComplex.pseudomanifoldBoundary_orderedProdLex`). This file shows that the
two products agree in top-degree relative homology: the class
(`PreAbstractSimplicialComplex.relativeTopCyclesEquivHomology`) of the product of `z` and `w`, with
coefficients moved to `S` by `e`, is the image of the class of the relative staircase product of
the cycles that represent the classes of `z` and `w`.

On chains, both products are the signed staircase product of the functions of `z` and `w` on
finite sets of vertices
(`PreAbstractSimplicialComplex.IsPseudomanifold.toFinsetFinsupp_relativeTopCyclesTensorEquiv_tmul`,
`TauCeti.OrderedSimplicialChain.toFinsetFinsupp_staircaseProd`), and the change of coefficients
commutes with the staircase product (`TauCeti.OrderedSimplicialChain.mapRange_staircaseProd`).

## Main results

* `IsPseudomanifold.relativeTopCyclesEquivHomology_relativeTopCyclesTensorEquiv_tmul`, in
  `PreAbstractSimplicialComplex`: the product of relative top cycles is the relative staircase
  product in top-degree relative homology.
* `IsPseudomanifold.homologyπ_relativeStaircaseProdCycles`: the same comparison in the other
  direction, through the inverse map given by `relativeOrderedSimplicialChainComplexIsoOfEq`.

## References

* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.OrderedSimplicialChain TensorProduct

universe u v

namespace PreAbstractSimplicialComplex

variable {α β : Type u} [LinearOrder α] [LinearOrder β] {K : PreAbstractSimplicialComplex α}
  {L : PreAbstractSimplicialComplex β} {A : AbstractSimplicialComplex α}
  {B : AbstractSimplicialComplex β} {k l : ℕ} {S : Type v} [CommRing S]

/-- **The product of relative top cycles is the relative staircase product in homology.** Let `K`
and `L` be pseudomanifolds of dimensions `k` and `l` inside `A` and `B`, let `e : ℤ ≃+* S` be a
ring isomorphism, and let `a` and `b` be cycles of the relative chain complexes of `(K, ∂K)` and
`(L, ∂L)` with coefficients in `S` whose underlying relative chains are the classes of the integral
relative top cycles `z` and `w`, moved to `S` by `e`. Then the class in degree `k + l`
(`relativeTopCyclesEquivHomology`) of the image of `z ⊗ w` under `relativeTopCyclesTensorEquiv`,
moved to `S` by `e`, is the class of the relative staircase product of `a` and `b`, sent along the
map of relative chain complexes induced by the equality
`∂(K.orderedProdLex L) = ∂K.orderedProdLex L ⊔ K.orderedProdLex ∂L`
(`pseudomanifoldBoundary_orderedProdLex`). -/
theorem IsPseudomanifold.relativeTopCyclesEquivHomology_relativeTopCyclesTensorEquiv_tmul
    (hK : K.IsPseudomanifold k) (hL : L.IsPseudomanifold l) (e : ℤ ≃+* S)
    (hKA : K ≤ A.toPreAbstractSimplicialComplex) (hLB : L ≤ B.toPreAbstractSimplicialComplex)
    (z : K.relativeTopCycles ℤ k) (w : L.relativeTopCycles ℤ l)
    {a : (relativeOrderedSimplicialChainComplex A S K (K.pseudomanifoldBoundary k)).cycles k}
    {b : (relativeOrderedSimplicialChainComplex B S L (L.pseudomanifoldBoundary l)).cycles l}
    (ha : (relativeOrderedSimplicialChainComplex A S K (K.pseudomanifoldBoundary k)).iCycles k a =
      relativeTopCyclesToRelativeChain hKA k (K.relativeTopCyclesAddEquiv e k z))
    (hb : (relativeOrderedSimplicialChainComplex B S L (L.pseudomanifoldBoundary l)).iCycles l b =
      relativeTopCyclesToRelativeChain hLB l (L.relativeTopCyclesAddEquiv e l w)) :
    relativeTopCyclesEquivHomology ((orderedProdLex_mono hKA hLB).trans_eq
        AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex.symm)
        (fun _ hσ ↦ (hK.orderedProdLex hL).isPure.card_le hσ)
        ((K.orderedProdLex L).relativeTopCyclesAddEquiv e (k + l)
          (hK.relativeTopCyclesTensorEquiv hL (z ⊗ₜ w))) =
      HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexMap S le_rfl
          (pseudomanifoldBoundary_orderedProdLex hK.isPure hL.isPure).ge) (k + l)
        ((relativeOrderedSimplicialChainComplex (A.orderedProdLex B) S (K.orderedProdLex L)
          ((K.pseudomanifoldBoundary k).orderedProdLex L ⊔
            K.orderedProdLex (L.pseudomanifoldBoundary l))).homologyπ (k + l)
          (relativeStaircaseProdCycles S K (K.pseudomanifoldBoundary k) L
            (L.pseudomanifoldBoundary l) k l (k + l) rfl a b)) := by
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
  refine (homologyπ_eq_relativeTopCyclesEquivHomology _ _ ?_).symm
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, iCycles_relativeStaircaseProdCycles,
    ha, hb, LinearEquiv.cast_apply, cast_eq, relativeTopCyclesToRelativeChain_apply,
    relativeTopCyclesToRelativeChain_apply, relativeStaircaseProd_mk,
    relativeOrderedSimplicialChainComplexMap_f_mk, relativeTopCyclesToRelativeChain_apply]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [Submodule.coe_inclusion, coe_staircaseProdOn_apply]
  simp only [coe_relativeTopCyclesAddEquiv_apply, ← RingEquiv.coe_toRingHom, map_mapRange,
    ← mapRange_staircaseProd]
  congr 1
  refine toFinsetFinsupp_injective ?_
  rw [toFinsetFinsupp_staircaseProd, toFinsetFinsupp_map_inclusion, toFinsetFinsupp_map_inclusion,
    toFinsetFinsupp_map_inclusion, hK.toFinsetFinsupp_relativeTopCyclesTensorEquiv_tmul]

/-- **The relative staircase product is the product of relative top cycles in homology.** Under
the hypotheses of `relativeTopCyclesEquivHomology_relativeTopCyclesTensorEquiv_tmul`, the class
in degree `k + l` of the relative staircase product of `a` and `b`, for the pair
`(K.orderedProdLex L, ∂K.orderedProdLex L ⊔ K.orderedProdLex ∂L)`, is the image of the class
(`relativeTopCyclesEquivHomology`) of `relativeTopCyclesTensorEquiv (z ⊗ₜ w)`, moved to `S` by
`e`, under the map of relative chain complexes induced by the equality
`∂(K.orderedProdLex L) = ∂K.orderedProdLex L ⊔ K.orderedProdLex ∂L`. This chain map is
the `hom` of `relativeOrderedSimplicialChainComplexIsoOfEq`, inverse to the map of that theorem. -/
theorem IsPseudomanifold.homologyπ_relativeStaircaseProdCycles
    (hK : K.IsPseudomanifold k) (hL : L.IsPseudomanifold l) (e : ℤ ≃+* S)
    (hKA : K ≤ A.toPreAbstractSimplicialComplex) (hLB : L ≤ B.toPreAbstractSimplicialComplex)
    (z : K.relativeTopCycles ℤ k) (w : L.relativeTopCycles ℤ l)
    {a : (relativeOrderedSimplicialChainComplex A S K (K.pseudomanifoldBoundary k)).cycles k}
    {b : (relativeOrderedSimplicialChainComplex B S L (L.pseudomanifoldBoundary l)).cycles l}
    (ha : (relativeOrderedSimplicialChainComplex A S K (K.pseudomanifoldBoundary k)).iCycles k a =
      relativeTopCyclesToRelativeChain hKA k (K.relativeTopCyclesAddEquiv e k z))
    (hb : (relativeOrderedSimplicialChainComplex B S L (L.pseudomanifoldBoundary l)).iCycles l b =
      relativeTopCyclesToRelativeChain hLB l (L.relativeTopCyclesAddEquiv e l w)) :
    (relativeOrderedSimplicialChainComplex (A.orderedProdLex B) S (K.orderedProdLex L)
        ((K.pseudomanifoldBoundary k).orderedProdLex L ⊔
          K.orderedProdLex (L.pseudomanifoldBoundary l))).homologyπ (k + l)
        (relativeStaircaseProdCycles S K (K.pseudomanifoldBoundary k) L
          (L.pseudomanifoldBoundary l) k l (k + l) rfl a b) =
      HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexMap S le_rfl
          (pseudomanifoldBoundary_orderedProdLex hK.isPure hL.isPure).le) (k + l)
        (relativeTopCyclesEquivHomology ((orderedProdLex_mono hKA hLB).trans_eq
          AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex.symm)
          (fun _ hσ ↦ (hK.orderedProdLex hL).isPure.card_le hσ)
          ((K.orderedProdLex L).relativeTopCyclesAddEquiv e (k + l)
            (hK.relativeTopCyclesTensorEquiv hL (z ⊗ₜ w)))) := by
  rw [hK.relativeTopCyclesEquivHomology_relativeTopCyclesTensorEquiv_tmul hL e hKA hLB z w ha hb]
  have h := pseudomanifoldBoundary_orderedProdLex hK.isPure hL.isPure
  rw [← relativeOrderedSimplicialChainComplexIsoOfEq_hom S rfl h,
    ← relativeOrderedSimplicialChainComplexIsoOfEq_inv S rfl h,
    ← HomologicalComplex.homologyMapIso_hom, ← HomologicalComplex.homologyMapIso_inv,
    Iso.inv_hom_id_apply]

end PreAbstractSimplicialComplex

end
