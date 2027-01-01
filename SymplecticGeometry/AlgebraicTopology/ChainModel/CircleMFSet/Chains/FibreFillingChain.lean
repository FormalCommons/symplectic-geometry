/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ProjectedFundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.SimplexFamily.Filling

/-!
# The filling chains of the projected fundamental chains

Let `E` be a space with a jointly continuous action of `Circle` whose orbit projection is a
principal bundle, `S = simplicial hE` the standard simplicial circle MF-set of `E`, `τ` an ordered
triangulation of `S.toMFSet` and `w` an orientation of the model circle. For a singular
`n`-simplex `f` of `E/S¹`, the projected fundamental chain
`SymplecticGeometry.CircleMFSet.projectedFundamentalChain τ hτ R w f` is a singular
`(n + 1)`-chain `P_f` of `Δⁿ`. This file chooses singular `(n + 2)`-chains
`SymplecticGeometry.CircleMFSet.fibreFillingChain τ hτ R w f`, written `D_f`, with

* `d D_f = P_f` for `n = 0`;
* `d D_f = ∑ i, (-1) ^ i • (dⁱ)_* D_{f ∘ dⁱ} + (-1) ^ (n + 1) • P_f` for `f` of dimension `n + 1`,

where `dⁱ = PLCell.simplexFacetIncl i`. In both cases the sign of `P_f` is `(-1) ^ m` for `f` of
dimension `m`. These are the chains of the proof of [Pardon2016, Lemma 8.7.10] that give the
component in the chains of the orbit space of the comparison of the equivariant chains of `S`
with the cone of the Borel projection. The signs are those of that comparison: there the component
in the chains of the total space carries the sign `(-1) ^ (m + 1)` on a generator of degree `m`,
the chains of the equivariant chains in degree `m` sit in cochain degree `-(m + 1)`, and Mathlib's
`CochainComplex.mappingCone.lift` asks for `δ 0 1 β + α ≫ π = 0`, with `β` sending a generator
`(f, σ)` to the pushforward of `D_f` and `α ≫ π` sending it to `(-1) ^ (m + 1)` times the
pushforward of `P_f`.

The chains are `(-1) ^ n` times the fillings
`SymplecticGeometry.MFSet.simplexFillingChain` of the family `P`, which satisfies the boundary
relation of singular simplices
(`SymplecticGeometry.CircleMFSet.singularChains_d_projectedFundamentalChain`); they exist since the
standard simplices are contractible.

## Main definitions

* `SymplecticGeometry.CircleMFSet.fibreFillingChain`: the chains `D_f`.

## Main results

* `SymplecticGeometry.CircleMFSet.singularChains_d_fibreFillingChain_zero`,
  `SymplecticGeometry.CircleMFSet.singularChains_d_fibreFillingChain`: their boundaries.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti

namespace SymplecticGeometry.CircleMFSet

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E} (τ : (simplicial hE).toMFSet.Triangulation)
  (hτ : τ.IsOrdered) (R : Type) [CommRing R] (w : PLCell.circle.orientation ⊤)

/-- **The filling chain** of a singular `n`-simplex `f` of `E/S¹`, for an ordered triangulation
`τ` of the MF-set of total cells of `simplicial hE` and an orientation `w` of the model circle: a
singular `(n + 2)`-chain of the standard `n`-simplex whose boundary is the alternating sum of the
pushforwards along the face inclusions of the filling chains of the faces, plus `(-1) ^ n` times
`projectedFundamentalChain τ hτ R w f`
(`SymplecticGeometry.CircleMFSet.singularChains_d_fibreFillingChain_zero`,
`SymplecticGeometry.CircleMFSet.singularChains_d_fibreFillingChain`). It is `(-1) ^ n` times
`MFSet.simplexFillingChain` of the family `projectedFundamentalChain τ hτ R w`. -/
def fibreFillingChain {n : ℕ} (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} n))).X (n + 2) :=
  (-1 : ℤ) ^ n • MFSet.simplexFillingChain (projectedFundamentalChain τ hτ R w) f

/-- `SymplecticGeometry.CircleMFSet.fibreFillingChain` unfolded. -/
theorem fibreFillingChain_def {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E)) :
    fibreFillingChain τ hτ R w f =
      (-1 : ℤ) ^ n • MFSet.simplexFillingChain (projectedFundamentalChain τ hτ R w) f :=
  (rfl)

/-- **The boundary of the filling chains in dimension `0`** [Pardon2016, §8.7, proof of
Lemma 8.7.10]: for a singular `0`-simplex `f` of `E/S¹`, the singular boundary of
`fibreFillingChain τ hτ R w f` is `projectedFundamentalChain τ hτ R w f`. -/
theorem singularChains_d_fibreFillingChain_zero
    (f : C(PLCell.simplex.{0} 0, orbitRel.Quotient Circle E)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} 0))).d 2 1
        (fibreFillingChain τ hτ R w f) = projectedFundamentalChain τ hτ R w f := by
  rw [fibreFillingChain_def, pow_zero, one_smul, MFSet.d_simplexFillingChain_zero]

/-- **The boundary of the filling chains** [Pardon2016, §8.7, proof of Lemma 8.7.10]: for a
singular `(n + 1)`-simplex `f` of `E/S¹`, the singular boundary of `fibreFillingChain τ hτ R w f`
is the alternating sum over the vertices `i` of the pushforwards, along the inclusions
`dⁱ = PLCell.simplexFacetIncl i` of the faces opposite to them, of the filling chains of the faces
`f ∘ dⁱ`, plus `(-1) ^ (n + 1)` times `projectedFundamentalChain τ hτ R w f`. -/
theorem singularChains_d_fibreFillingChain {n : ℕ}
    (f : C(PLCell.simplex.{0} (n + 1), orbitRel.Quotient Circle E)) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} (n + 1)))).d (n + 3) (n + 2)
        (fibreFillingChain τ hτ R w f) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          ((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{0} i))).f (n + 2)
            (fibreFillingChain τ hτ R w (f.comp (PLCell.simplexFacetIncl i))) +
        (-1 : ℤ) ^ (n + 1) • projectedFundamentalChain τ hτ R w f := by
  rw [fibreFillingChain_def, map_zsmul,
    MFSet.d_simplexFillingChain_succ _
      (fun f => singularChains_d_projectedFundamentalChain τ hτ R w f),
    smul_sub, sub_eq_neg_add, Finset.smul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fibreFillingChain_def, map_zsmul, smul_comm, pow_succ, mul_neg_one, neg_smul, smul_neg,
    neg_neg]

end SymplecticGeometry.CircleMFSet

end
