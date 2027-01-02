/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Carrier.Chain
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Carrier.Inl.Boundary
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Carrier.Inr.Face

/-!
# The boundary of the carrier chain of a generator

For a generator `g = (f, σ)` of degree `n + 1` of the equivariant chains of the standard
simplicial circle MF-set `simplicial hE`, this file computes the singular boundary of the carrier
chain $c_g$ (`SymplecticGeometry.CircleMFSet.toCircleChainsCarrier`):
$$\partial c_g = \sum_i (-1)^i (d^i)_*\, c_{g \circ d^i},$$
where $d^i$ is the inclusion `PLCell.simplexFacetIncl i` of the face opposite to the vertex `i`
and the face generator $g \circ d^i$ has its equivariant map cast to the index `f ∘ dⁱ` along
`MFSet.singular_faceIdx_simplexFacet`, as in `MFSet.chains_d_chainsLof_singular_cast`. So the
carrier chains have the boundary that the differential of the equivariant chains asks for.

The carrier chain is $c_g = c^{\mathrm{inr}}_g + (-1)^{n+2} c^{\mathrm{inl}}_g$
(`SymplecticGeometry.CircleMFSet.toCircleChainsCarrier_def`). The boundary of
$c^{\mathrm{inr}}_g$ is the alternating sum of its faces plus $(-1)^{n+1}$ times
`lineBundleModelThomCap` of the projected fundamental chain $P_f$
(`SymplecticGeometry.CircleMFSet.singularChains_d_fibreFillingInrChain`); that of
$c^{\mathrm{inl}}_g$ is the same cap of $P_f$ minus the alternating sum of its faces
(`singularChains_d_singularChainsIsoOfIsEmpty_inv_radialThomCapFundamentalChain`).
With the sign $(-1)^{n+2}$ the two terms in $P_f$ cancel, and the faces of $c^{\mathrm{inl}}$
come with the sign $(-1)^{n+1}$ that they carry in the carrier chains of the faces.

This is the computation of the boundary of the chain of a generator in the proof of
[Pardon2016, Lemma 8.7.10].

## Main results

* `SymplecticGeometry.CircleMFSet.singularChains_d_toCircleChainsCarrier`: the boundary of the
  carrier chain of a generator.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open Bundle CategoryTheory HomologicalComplex TauCeti MulAction

namespace SymplecticGeometry

namespace CircleMFSet

open circleBorel

attribute [local instance] CirclePair.mulAction

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
  (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
  (w : PLCell.circle.orientation ⊤)

/-- **The boundary of the carrier chain of a generator** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. Let `g = (f, σ)` be a generator of degree `n + 1` of the equivariant chains of
`simplicial hE`. The singular boundary of the carrier chain `toCircleChainsCarrier P R e τ hτ w f σ`
is the alternating sum over the vertices `i` of the pushforwards along
`dⁱ = PLCell.simplexFacetIncl i` of the carrier chains of the faces `g ∘ dⁱ` of `g`, their
equivariant maps cast to the index `f ∘ dⁱ` along `MFSet.singular_faceIdx_simplexFacet`:
$\partial c_g = \sum_i (-1)^i (d^i)_* c_{g \circ d^i}$. -/
theorem singularChains_d_toCircleChainsCarrier {n : ℕ}
    (f : C(PLCell.simplex.{0} (n + 1), orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n + 1⟩, f⟩) :
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{0} (n + 1)))).d (n + 1) n).hom
        (toCircleChainsCarrier P R e τ hτ w f σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{0} i))).f n).hom
          (toCircleChainsCarrier P R e τ hτ w (f.comp (PLCell.simplexFacetIncl i))
            (_root_.cast (congrArg
                ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj
                (MFSet.singular_faceIdx_simplexFacet f i))
              ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
                ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator
                  (n + 1)).face (PLCell.simplexFacet i)
                  (PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one i)).val)) := by
  -- Split both sides into their two components and insert the boundaries of the components.
  rw [toCircleChainsCarrier_def, map_add, map_zsmul_unit, singularChains_d_fibreFillingInrChain,
    singularChains_d_singularChainsIsoOfIsEmpty_inv_radialThomCapFundamentalChain]
  simp_rw [toCircleChainsCarrier_def, map_add, map_zsmul_unit, smul_add, Finset.sum_add_distrib]
  -- The signs: `(-1) ^ (n + 1)` and the sign of the faces agree, that of `g` is their opposite.
  have hs : (-1 : ℤ) ^ (n + 1) = (((n : ℤ) + 1).negOnePow : ℤ) := by
    rw [← Int.coe_negOnePow_natCast, Nat.cast_succ]
  have hu : ((↑(n + 1) : ℤ) + 1).negOnePow = -((n : ℤ) + 1).negOnePow := by
    rw [Nat.cast_succ, Int.negOnePow_succ]
  simp_rw [smul_comm ((-1 : ℤ) ^ _) (((n : ℤ) + 1).negOnePow)]
  rw [← Finset.smul_sum, hs, hu, Units.smul_def, Units.smul_def, Units.val_neg, neg_smul,
    smul_sub]
  -- The two terms in `lineBundleModelThomCap` of the projected fundamental chain cancel.
  abel

end CircleMFSet

end SymplecticGeometry

end
