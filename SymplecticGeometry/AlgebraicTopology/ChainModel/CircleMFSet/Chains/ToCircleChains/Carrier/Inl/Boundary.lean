/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Carrier.Inl.Ends
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Carrier.Inl.Face
import TauCeti.Algebra.Homology.Embedding.Extend

/-!
# The boundary of the chain $c^{\mathrm{inl}}$

This file computes the singular boundary of the chain
`SymplecticGeometry.CircleMFSet.radialThomCapChain`, for any circle MF-set, and of the chain
`SymplecticGeometry.CircleMFSet.radialThomCapFundamentalChain` $c^{\mathrm{inl}}_g$ of a generator
`g` of the standard simplicial circle MF-set `simplicial hE`. Both are read in the absolute
chains of the base cell, through the inverse $\iota^{-1}$ of
`TopPair.singularChainsIsoOfIsEmpty`, as `SymplecticGeometry.CircleMFSet.toCircleChainsCarrier`
reads $c^{\mathrm{inl}}_g$. The results below are in the namespace
`SymplecticGeometry.CircleMFSet`.

Let $H$ be the chain homotopy of the radial homotopy
`SymplecticGeometry.CircleMFSet.totalCellRadialPairHomotopy`, from the map
$f_0 : (p, a) \mapsto (p, 0)$ to $f_1 : (p, a) \mapsto (p, \mathrm{toCircle}(a))$, and $A$ the cap
product with $K_\sigma^*\tau$ followed by the push-forward along the first projection, so that
$c_\sigma(x) = A(H(x))$. The homotopy relation $d H(x) = (f_0)_* x - H(dx) - (f_1)_* x$
(Tau Ceti's `Homotopy.comm_succ_apply`) and the fact that $A$ is a chain map give
$$d\, c_\sigma(x) = A((f_0)_* x) - c_\sigma(dx) - A((f_1)_* x).$$
By `Inl/Ends.lean`, the last term vanishes and the first is `lineBundleModelThomCap` of the
push-forward of `x` along the first projection
(`singularChains_d_singularChainsIsoOfIsEmpty_inv_radialThomCapChain`).

For a generator `g = (f, σ)` of degree `n + 1` of `simplicial hE`, take for `x` the fundamental
chain of the total cell. Its boundary is the sum of the push-forwards of the fundamental chains of
the faces (`singularChains_d_totalFundamentalChain`), on which $c_\sigma$ is the push-forward of
the chains of the face generators along $d^i$
(`singularChainComplexMap_simplexFacetIncl_radialThomCapFundamentalChain`), and its projection is
the projected fundamental chain $P_f$ (`singularChains_map_fst_totalFundamentalChain`). So
$$d\, c^{\mathrm{inl}}_g = \mathrm{lineBundleModelThomCap}(P_f) -
  \sum_i (-1)^i (d^i)_*\, c^{\mathrm{inl}}_{g \circ d^i}$$
(`singularChains_d_singularChainsIsoOfIsEmpty_inv_radialThomCapFundamentalChain`). The
push-forward along $d^i$ passes through $\iota^{-1}$ by the naturality of
`TopPair.singularChainsIsoOfIsEmpty`
(`TopPair.singularChainComplexπ_f_singularChains_map_f_singularChainsIsoOfIsEmpty_inv_f_apply`).

This is the computation of the boundary of the component of the chain of a generator on the
chains of the total space in the proof of [Pardon2016, Lemma 8.7.10].

## Main results

* `singularChains_d_singularChainsIsoOfIsEmpty_inv_radialThomCapChain`: the boundary of
  $c_\sigma(x)$.
* `singularChains_d_singularChainsIsoOfIsEmpty_inv_radialThomCapFundamentalChain`: the boundary of
  $c^{\mathrm{inl}}_g$ for a generator `g` of `simplicial hE`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open Bundle CategoryTheory TauCeti Module HomologicalComplex MulAction

namespace SymplecticGeometry

namespace CircleMFSet

open circleBorel

attribute [local instance] CirclePair.mulAction

variable {Y : CircleMFSet.{0}} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section) {i : Y.base.ι}
  (σ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj i)

/-- **The boundary of the chain $c_\sigma(x)$.** For a singular `(m+2)`-chain `x` of the total
cell $\mathrm{cell}(i) \times S^1$, the singular boundary of
`radialThomCapChain P e σ R (m + 1) x`,
read in the absolute chains of $\mathrm{cell}(i)$ through the inverse of
`TopPair.singularChainsIsoOfIsEmpty`, is `lineBundleModelThomCap P R e σ m` of the push-forward of
`x` along the first projection, minus the chain `radialThomCapChain P e σ R m` of the boundary of
`x`, read in the same way. -/
theorem singularChains_d_singularChainsIsoOfIsEmpty_inv_radialThomCapChain (m : ℕ)
    (x : ((singularChains R).obj (TopCat.of (Y.circleCell i).total)).X (m + 2)) :
    (((singularChains R).obj (TopCat.of (Y.base.cell i))).d (m + 1) m).hom
        ((((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainsIsoOfIsEmpty
          (ModuleCat.of R R)).inv.f (m + 1)).hom (radialThomCapChain P e σ R (m + 1) x)) =
      -- The difference is given its type: the inverse lands in the chains of the ambient space of
      -- the pair, which elaboration does not match with the first term.
      HSub.hSub (α := ((singularChains R).obj (TopCat.of (Y.base.cell i))).X m)
        (β := ((singularChains R).obj (TopCat.of (Y.base.cell i))).X m)
        ((lineBundleModelThomCap P R e σ m).hom
          ((((singularChains R).map (TopCat.ofHom
            (ContinuousMap.fst : C((Y.circleCell i).total, Y.base.cell i)))).f (m + 2)).hom x))
        ((((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainsIsoOfIsEmpty
          (ModuleCat.of R R)).inv.f m).hom
          (radialThomCapChain P e σ R m
            ((((singularChains R).obj (TopCat.of (Y.circleCell i).total)).d (m + 2)
              (m + 1)).hom x))) := by
  -- The homotopy relation of the radial homotopy, solved for the boundary of the homotopy.
  have hd : ∀ y : ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total))
      ).singularChainComplex
      (ModuleCat.of R R)).X (m + 2),
      ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i × ℂ)))).singularChainComplex
          (ModuleCat.of R R)).d (m + 3) (m + 2)
        (((totalCellRadialPairHomotopy Y i).singularChainComplexMap (ModuleCat.of R R)).hom
          (m + 2) (m + 3) y) =
      (TopPair.singularChainComplexMap
          (TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
            (B' := (∅ : Set (TopCat.of (Y.base.cell i × ℂ))))
            (TopCat.ofHom (totalCellZeroMap Y i)) (Set.mapsTo_empty _ _))
          (ModuleCat.of R R)).f (m + 2) y -
        ((totalCellRadialPairHomotopy Y i).singularChainComplexMap (ModuleCat.of R R)).hom
          (m + 1) (m + 2)
          (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total))).singularChainComplex
            (ModuleCat.of R R)).d (m + 2) (m + 1) y) -
        (TopPair.singularChainComplexMap
          (TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
            (B' := (∅ : Set (TopCat.of (Y.base.cell i × ℂ))))
            (TopCat.ofHom (totalCellUnitCircleMap Y i)) (Set.mapsTo_empty _ _))
          (ModuleCat.of R R)).f (m + 2) y := fun y ↦ by
    rw [((totalCellRadialPairHomotopy Y i).singularChainComplexMap
      (ModuleCat.of R R)).comm_succ_apply (m + 1) y]
    abel
  have h1 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (singularChainComplexMap_totalCellUnitCircleMap_comp_absolutePushforwardCapChainMap_eq_zero
      P R e σ) (m + 2))
    (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total))).singularChainComplexπ
        (ModuleCat.of R R)).f (m + 2) x)
  rw [comp_f, ConcreteCategory.comp_apply, zero_f] at h1
  -- The zero map of modules sends every chain to zero by definition.
  change _ = 0 at h1
  -- The identification of the extended complex with the relative chains of the base cell
  -- commutes with the differentials.
  have hE : ∀ y, (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplex
      (ModuleCat.of R R)).d (m + 1) m)
        ((((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplex
          (ModuleCat.of R R)).extendXIso
            (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ)))
            (i := m + 1) (by simp)).hom y) =
      (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplex
          (ModuleCat.of R R)).extendXIso
            (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ)))
            (i := m) (by simp)).hom
        ((((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplex
          (ModuleCat.of R R)).extend
            (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ)))).d
            (m + 1 + 2) (m + 2) y) := fun y ↦
    (ConcreteCategory.congr_hom (extend_d_comp_extendXIso_hom _ _ (by simp) (by simp)) y).symm
  rw [radialThomCapChain_apply, radialThomCapChain_apply]
  -- The chains of the cells are written as `singularChains R` or as those of the ambient spaces
  -- of pairs, which agree only up to unfolding, so these rewrites are up to instances: the
  -- inverse, the identification with the extension and the cap are chain maps, the homotopy
  -- relation gives the boundary of the homotopy, and the end `t = 1` vanishes.
  erw [Hom.comm_apply, hE, Hom.comm_apply, hd, map_sub, map_sub, h1]
  erw [map_zero, sub_zero, map_sub, map_sub, map_sub,
    singularChainsIsoOfIsEmpty_inv_absolutePushforwardCapChainMap_totalCellZeroMap, Hom.comm_apply]
  -- The two sides write the differential of the total cell on its chains as a space, or on the
  -- chains of the ambient space of the pair, which agree only up to unfolding `singularChains`.
  rfl

section Simplicial

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E}

/-- **The boundary of the chain $c^{\mathrm{inl}}$ of a generator** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. Let `g = (f, σ)` be a generator of degree `n + 1` of the equivariant chains of
`simplicial hE`. The singular boundary of `radialThomCapFundamentalChain P R e τ hτ w f σ`, read
in the absolute chains of the simplex through the inverse of `TopPair.singularChainsIsoOfIsEmpty`,
is `lineBundleModelThomCap P R e σ n` of the projected fundamental chain `P_f` of `f`, minus the
alternating sum over the vertices `i` of the pushforwards along `dⁱ = PLCell.simplexFacetIncl i`
of the chains `radialThomCapFundamentalChain` of the faces `g ∘ dⁱ` of `g` (their equivariant
maps cast to the index `f ∘ dⁱ` along `MFSet.singular_faceIdx_simplexFacet`), read in the same
way: $\partial c^{\mathrm{inl}}_g = p_*((\iota_0)_* P_f ⌢ K_g^* \tau) -
\sum_i (-1)^i (d^i)_* c^{\mathrm{inl}}_{g \circ d^i}$. -/
theorem singularChains_d_singularChainsIsoOfIsEmpty_inv_radialThomCapFundamentalChain
    (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
    (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
    (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (f : C(PLCell.simplex.{0} (n + 1), orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj
      ⟨⟨n + 1⟩, f⟩) :
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{0} (n + 1)))).d (n + 1) n).hom
        ((((TopPair.ofSubset (∅ : Set (TopCat.of
          ((simplicial hE).base.cell ⟨⟨n + 1⟩, f⟩)))).singularChainsIsoOfIsEmpty
            (ModuleCat.of R R)).inv.f (n + 1)).hom
          (radialThomCapFundamentalChain P R e τ hτ w f σ)) =
      -- The difference is given its type: `lineBundleModelThomCap` lands in the chains of
      -- `(simplicial hE).base.cell`, which elaboration does not match with the sum.
      HSub.hSub (α := ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} (n + 1)))).X n)
        (β := ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} (n + 1)))).X n)
        ((lineBundleModelThomCap P R e σ n).hom (projectedFundamentalChain τ hτ R w f))
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{0} i))).f n).hom
            ((((TopPair.ofSubset (∅ : Set (TopCat.of
              ((simplicial hE).base.cell ⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩)))
                ).singularChainsIsoOfIsEmpty
                (ModuleCat.of R R)).inv.f n).hom
              (radialThomCapFundamentalChain P R e τ hτ w (f.comp (PLCell.simplexFacetIncl i))
                (_root_.cast (congrArg
                    ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj
                    (MFSet.singular_faceIdx_simplexFacet f i))
                  ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
                    ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator
                      (n + 1)).face (PLCell.simplexFacet i)
                      (PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one i)).val)))) := by
  rw [radialThomCapFundamentalChain_def]
  refine (singularChains_d_singularChainsIsoOfIsEmpty_inv_radialThomCapChain P R e σ n
    (totalFundamentalChain τ hτ R w f)).trans ?_
  congr 1
  · exact congrArg _ (singularChains_map_fst_totalFundamentalChain τ hτ R w f)
  · -- The lemma is stated on the chains of the cell of `(simplicial hE).toMFSet`, which are those
    -- of the total cell only up to unfolding.
    erw [singularChains_d_totalFundamentalChain τ hτ R w f]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul, MFSet.Family.Generator.face_val,
      ← singularChainComplexMap_simplexFacetIncl_radialThomCapFundamentalChain]
    -- The push-forward along `dⁱ` passes through the inverse of `singularChainsIsoOfIsEmpty`.
    rw [←
      TopPair.singularChainComplexπ_f_singularChains_map_f_singularChainsIsoOfIsEmpty_inv_f_apply]
    -- The inverse is stated on `singularChains R`, the goal has the chains of the ambient space of
    -- the pair, which agree only up to unfolding.
    erw [TopPair.singularChainsIsoOfIsEmpty_inv_f_singularChainComplexπ_f_apply]
    rw [TopPair.ofSubsetMap_fst]

end Simplicial

end CircleMFSet

end SymplecticGeometry

end
