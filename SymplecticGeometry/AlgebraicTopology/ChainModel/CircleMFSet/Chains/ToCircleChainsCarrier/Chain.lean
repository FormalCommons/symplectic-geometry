/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChainsCarrier.Inl.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChainsCarrier.Inr
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.SSetChainComplex

/-!
# The carrier chain of a generator under `toCircleChains` and `thomComparison`

For the standard simplicial circle MF-set `simplicial hE`, a circle pair `P` with ambient space
$X$, and a generator `g = (f, σ)` of degree `n` of the equivariant chains of `simplicial hE` on
$X$, the chain map `SymplecticGeometry.CircleMFSet.toCircleChains` followed by the comparison map
`SymplecticGeometry.circleChains.thomComparison` sends `g` to the push-forward along
$k_g : \Delta^n \to B(X)$ (`SymplecticGeometry.CircleMFSet.pairSectionBorelFamilyHom`) of a single
singular `n`-chain of the simplex, the carrier chain
$$c_g = c^{\mathrm{inr}}_g + (-1)^{n+1} c^{\mathrm{inl}}_g$$
(`SymplecticGeometry.CircleMFSet.toCircleChainsCarrier`). Here $c^{\mathrm{inl}}_g$ is
`SymplecticGeometry.CircleMFSet.radialThomCapFundamentalChain`, a chain of $\Delta^n$ relative to
the empty subspace, read back in the absolute chains through the inverse of the quotient map (an
isomorphism, since the subspace is empty), and $c^{\mathrm{inr}}_g$ is
`SymplecticGeometry.CircleMFSet.fibreFillingInrChain`.

The proof splits an element of the mapping cone into its two components (`circleChains.id_X`).
The component in the chains of the total space is the cocycle
`transferTriangulationCocycle` (`toCircleChains_f_fst_v`), which `thomComparison` sends to
$(-1)^{n+1} (k_g)_* c^{\mathrm{inl}}_g$
(`thomComparison_app_f_inl_v_transferTriangulationCocycle_v_chainsLof`); the component in the
chains of the base is the cochain `fibreFillingCochain` (`toCircleChains_f_snd_v`), which
`thomComparison`, that is `thomComparisonInr` there, sends to $(k_g)_* c^{\mathrm{inr}}_g$
(`thomComparisonInr_f_fibreFillingCochain_v_chainsLof`). The two results write the chains of the
base pair differently, as the relative chain map of the map of pairs of $k_g$ applied to a
relative chain of $\Delta^n$, or as the quotient map applied to the push-forward of an absolute
chain; `TopPair.singularChainComplexπ_f_singularChains_map_f_apply` relates the two.

This is the computation of the image of a generator in the proof of [Pardon2016, Lemma 8.7.10].

## Main definitions

* `SymplecticGeometry.CircleMFSet.toCircleChainsCarrier`: the chain $c_g$ of a generator.

## Main results

* `SymplecticGeometry.CircleMFSet.thomComparison_app_f_toCircleChains_f_chainsLof`: the image of
  `r • g` under `toCircleChains` followed by `thomComparison`, in cochain degree $-(n+1)$, is
  $r\,(k_g)_* c_g$.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open Bundle CategoryTheory HomologicalComplex ComplexShape TauCeti MulAction
open scoped TensorProduct

namespace SymplecticGeometry

namespace CircleMFSet

open circleBorel

attribute [local instance] CirclePair.mulAction

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
  (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
  (w : PLCell.circle.orientation ⊤)

/-- **The carrier chain $c_g$ of a generator.** For a singular `n`-simplex `f` of `E/S¹` and an
equivariant map `σ` over it, the generator `g = (f, σ)` of the equivariant chains of
`simplicial hE`: the singular `n`-chain $c^{\mathrm{inr}}_g + (-1)^{n+1} c^{\mathrm{inl}}_g$ of
the simplex $\Delta^n$, where $c^{\mathrm{inl}}_g$ is `radialThomCapFundamentalChain`, read in
the absolute chains through the inverse of the quotient map onto the chains relative to the empty
subspace, and $c^{\mathrm{inr}}_g$ is `fibreFillingInrChain`. -/
def toCircleChainsCarrier {n : ℕ} (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} n))).X n :=
  -- The scalar multiplication is given its type: the inverse of the quotient map lands in the
  -- chains of `TopCat.toSSet` of the cell, which elaboration does not match with the summand.
  fibreFillingInrChain P R e τ hτ w f σ + HSMul.hSMul (α := ℤˣ)
    (β := ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} n))).X n)
    ((n : ℤ) + 1).negOnePow
    (((inv ((TopPair.ofSubset (∅ : Set (TopCat.of
      ((simplicial hE).base.cell ⟨⟨n⟩, f⟩)))).singularChainComplexπ
        (ModuleCat.of R R))).f n).hom (radialThomCapFundamentalChain P R e τ hτ w f σ))

theorem toCircleChainsCarrier_def {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩) :
    toCircleChainsCarrier P R e τ hτ w f σ =
      fibreFillingInrChain P R e τ hτ w f σ + HSMul.hSMul (α := ℤˣ)
        (β := ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} n))).X n)
        ((n : ℤ) + 1).negOnePow
        (((inv ((TopPair.ofSubset (∅ : Set (TopCat.of
          ((simplicial hE).base.cell ⟨⟨n⟩, f⟩)))).singularChainComplexπ
            (ModuleCat.of R R))).f n).hom (radialThomCapFundamentalChain P R e τ hτ w f σ)) :=
  (rfl)

/-- **The image of a generator under `toCircleChains` followed by `thomComparison`**
[Pardon2016, §8.7, proof of Lemma 8.7.10]. Let `g` be the generator of degree `n` of the
equivariant chains of `simplicial hE` on the ambient space `X` of `P`, with index a singular
simplex `f` of `E/S¹` and an equivariant map `σ` over it, and `r : R`. The chain map
`toCircleChains P R e τ hτ w` followed by `(circleChains.thomComparison R).app P` sends `r` times
`g`, with the standard orientation, in cochain degree $-(n+1)$, to `r` times the relative chain
of the Borel base pair of the push-forward of the carrier chain `toCircleChainsCarrier` along
$k_g$ (the image of `σ` under `pairSectionBorelFamilyHom`), in the same cochain degree of
`(circleChains.baseChains R).obj P`. -/
theorem thomComparison_app_f_toCircleChains_f_chainsLof (n : ℕ) {p : ℤ}
    (hp : (embeddingUpIntLE (-1)).f n = p) (hq : (embeddingUpIntLE 1).f (n + 2) = p)
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩)
    (r : R) :
    (((circleChains.thomComparison R).app P).f p).hom (((toCircleChains P R e τ hτ w).f p).hom
        ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).inv.hom
          (MFSet.Family.chainsLof R
            (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
              ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator n)
            (r ⊗ₜ PLCell.stdSimplexOrientation ⊤)))) =
      r • (((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).obj (circleBorel.base.obj P)).extend
            (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ)))).extendXIso
              (embeddingUpIntLE 1) hq).inv.hom
        (((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).obj (circleBorel.base.obj P)).extendXIso
            (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ))) (by simp)).inv.hom
          (((eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{0} R)
              (circleBorel.base.obj P) (ModuleCat.of R R)).symm).f n).hom
            ((((circleBorel.base.obj P).singularChainComplexπ (ModuleCat.of R R)).f n).hom
              ((((singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
                ((pairSectionBorelFamilyHom P e).app _ σ))).f n).hom
                (toCircleChainsCarrier P R e τ hτ w f σ))))) := by
  have hinr : (circleChains.inr R P).f p ≫ ((circleChains.thomComparison R).app P).f p =
      (circleChains.thomComparisonInr R P).f p := by
    rw [← comp_f, circleChains.inr_thomComparison_app]
  -- Split the cone into its two components.
  have hsplit :
      (toCircleChains P R e τ hτ w).f p ≫ ((circleChains.thomComparison R).app P).f p =
      (transferTriangulationCocycle P R e τ hτ w).val.v p (p + 1) rfl ≫
          (circleChains.inl R P).v (p + 1) p (by omega) ≫
            ((circleChains.thomComparison R).app P).f p +
        (fibreFillingCochain P R e τ hτ w).v p p (add_zero p) ≫
          (circleChains.thomComparisonInr R P).f p := by
    conv_lhs => rw [← Category.id_comp (((circleChains.thomComparison R).app P).f p),
      ← circleChains.id_X R P p (p + 1) rfl]
    rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc, hinr,
      toCircleChains_f_fst_v_assoc, toCircleChains_f_snd_v_assoc]
  have hq' : (embeddingUpIntLE 1).f (n + 1) = p + 1 := by simp at hq ⊢; omega
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hsplit, ModuleCat.hom_add,
    LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    thomComparisonInr_f_fibreFillingCochain_v_chainsLof P R e τ hτ w n hp hq f σ r]
  -- The lemma applies the maps of modules by `ConcreteCategory.hom`, the goal by
  -- `ModuleCat.Hom.hom`.
  erw [thomComparison_app_f_inl_v_transferTriangulationCocycle_v_chainsLof P R e τ hτ w n hp hq'
    rfl f σ r]
  -- The two results write the chains of the base pair differently: the relative chain map of
  -- `k_g` on a relative chain of the simplex, or the quotient map on the push-forward of an
  -- absolute chain.
  have hk : (((circleBorel.base.obj P).singularChainComplexπ (ModuleCat.of R R)).f n).hom
      ((((singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
        ((pairSectionBorelFamilyHom P e).app _ σ))).f n).hom
        (((inv ((TopPair.ofSubset (∅ : Set (TopCat.of
          ((simplicial hE).base.cell ⟨⟨n⟩, f⟩)))).singularChainComplexπ
            (ModuleCat.of R R))).f n).hom (radialThomCapFundamentalChain P R e τ hτ w f σ))) =
      ((TopPair.singularChainComplexMap (pairSectionBorelPairMap P e σ)
          (ModuleCat.of R R)).f n).hom (radialThomCapFundamentalChain P R e τ hτ w f σ) := by
    rw [← pairSectionBorelPairMap_fst]
    erw [TopPair.singularChainComplexπ_f_singularChains_map_f_apply,
      HomologicalComplex.Hom.inv_f_apply, IsIso.inv_hom_id_apply]
  have hc : (((circleBorel.base.obj P).singularChainComplexπ (ModuleCat.of R R)).f n).hom
      ((((singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
        ((pairSectionBorelFamilyHom P e).app _ σ))).f n).hom
        (toCircleChainsCarrier P R e τ hτ w f σ)) =
      (((circleBorel.base.obj P).singularChainComplexπ (ModuleCat.of R R)).f n).hom
        ((((singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
          ((pairSectionBorelFamilyHom P e).app _ σ))).f n).hom
          (fibreFillingInrChain P R e τ hτ w f σ)) +
      ((n : ℤ) + 1).negOnePow •
        ((TopPair.singularChainComplexMap (pairSectionBorelPairMap P e σ)
          (ModuleCat.of R R)).f n).hom (radialThomCapFundamentalChain P R e τ hτ w f σ) := by
    rw [toCircleChainsCarrier_def]
    -- The sum in `toCircleChainsCarrier` is taken in the absolute chains of the simplex, which
    -- the pushforward sees as the chains of `(simplicial hE).base.cell` only up to unfolding.
    erw [map_add, map_add, map_zsmul_unit, map_zsmul_unit, hk]
  rw [hc, map_add, map_add, map_add, smul_add, map_zsmul_unit, map_zsmul_unit,
    map_zsmul_unit, smul_comm r]
  -- The two sides apply the same maps by `ConcreteCategory.hom` or by `ModuleCat.Hom.hom`.
  exact add_comm _ _

end CircleMFSet

end SymplecticGeometry

end
