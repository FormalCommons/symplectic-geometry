/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Carrier.Model
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Comparison
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.SSetChainComplex
import TauCeti.Algebra.Homology.Embedding.Extend
public import SymplecticGeometry.AlgebraicTopology.Singular.Empty

/-!
# The comparison map on the filling chain of a generator, over its simplex

Let `P` be a circle pair with ambient space $X$, `e` a section of the family of equivariant maps
of a circle MF-set `Y` to $F = ES^1$, and `σ` an equivariant map to $X$ over an index `i` of the
base of `Y`. The model map $K_\sigma : \mathrm{cell}(i) \times \mathbb C \to L_X$
(`SymplecticGeometry.CircleMFSet.lineBundleModelMap`) lies over the map $k_\sigma$ of
`SymplecticGeometry.CircleMFSet.pairSectionBorelFamilyHom`, from $\mathrm{cell}(i)$ to $B(X)$,
and agrees with the zero section of $L_X$ after $k_\sigma$ on $\mathrm{cell}(i) \times \{0\}$.

This file computes the chain map `SymplecticGeometry.circleChains.thomComparisonInr`, the zero
section $s$ followed by $y \mapsto p_*(y ⌢ \tau)$ for the Thom cochain $\tau$ of $L_X$
(`SymplecticGeometry.circleBorel.thomCochain`), on chains pushed forward along $k_\sigma$. Push a
singular chain $x$ of degree $m + 2$ of $\mathrm{cell}(i)$ into $\mathrm{cell}(i) \times \mathbb C$
along the zero section $\iota_0 : p \mapsto (p, 0)$, cap it with the pull-back $K_\sigma^* \tau$
and push the result forward along the first projection: this is the singular chain
`SymplecticGeometry.CircleMFSet.lineBundleModelThomCap P R e σ m x` of degree `m` of
$\mathrm{cell}(i)$, the component in degree `m + 2` of the chain map
`SymplecticGeometry.CircleMFSet.lineBundleModelThomCapChainMap`. The cap product is the library's
`TopPair.absolutePushforwardCapChainMap`,
built on Tau Ceti's cap product, of the pairs $(\mathrm{cell}(i) \times \mathbb C,
\emptyset)$ and $(\mathrm{cell}(i), \emptyset)$, read back in the absolute chains through the
quotient map onto the relative chains modulo the empty subspace, an isomorphism since the
subspace is empty (`TopPair.singularChainsIsoOfIsEmpty`). Then
$$p_*(s_* (k_\sigma)_* x ⌢ \tau) = (k_\sigma)_* \, p_*((\iota_0)_* x ⌢ K_\sigma^* \tau)$$
(`SymplecticGeometry.CircleMFSet.absolutePushforwardCapChainMap_f_lineBundleZeroSection_apply`),
since $s \circ k_\sigma = K_\sigma \circ \iota_0$
(`SymplecticGeometry.CircleMFSet.ofSubsetEmptyZeroSection_comp_lineBundleModelPairMap`) and the cap
product is natural along $K_\sigma$ over $k_\sigma$
(`TopPair.absolutePushforwardCapChainMap_naturality`, with
`SymplecticGeometry.CircleMFSet.lineBundleModelPairMap_comp_lineBundleProj`).

For a generator `g = (f, σ)` of degree `n` of the equivariant chains of the standard simplicial
circle MF-set `simplicial hE`, the base cell is the simplex $\Delta^n$, and the cochain
`SymplecticGeometry.CircleMFSet.fibreFillingCochain` sends `g` to the relative chain of
$(k_g)_* D_f$, for the filling chain $D_f$ of degree `n + 2`
(`SymplecticGeometry.CircleMFSet.fibreFillingChain`). So `thomComparisonInr` sends the value of
`fibreFillingCochain` on `g` to $(k_g)_* c^{\mathrm{inr}}_g$, read in
`SymplecticGeometry.circleChains.baseChains`, where $c^{\mathrm{inr}}_g$ is the singular
`n`-chain `SymplecticGeometry.CircleMFSet.fibreFillingInrChain` of $\Delta^n$, the chain
`lineBundleModelThomCap` of $D_f$
(`SymplecticGeometry.CircleMFSet.thomComparisonInr_f_fibreFillingCochain_v_chainsLof`). This is
the component on the chains of the base of the comparison, in the proof of
[Pardon2016, Lemma 8.7.10], of the chain map `toCircleChains` followed by `thomComparison` with the
chains of the simplices of the generators.

## Main definitions

* `SymplecticGeometry.CircleMFSet.lineBundleModelThomCapChainMap`: the chain map
  $x \mapsto p_*((\iota_0)_* x ⌢ K_\sigma^* \tau)$ from the singular chains of the base cell to
  their extension along `embeddingDownAdd (finrank ℝ (ULift ℂ))`.
* `SymplecticGeometry.CircleMFSet.lineBundleModelThomCap`: the chains
  $x \mapsto p_*((\iota_0)_* x ⌢ K_\sigma^* \tau)$ of the base cell, the components of
  `lineBundleModelThomCapChainMap` read in the singular chains.
* `SymplecticGeometry.CircleMFSet.fibreFillingInrChain`: the chain $c^{\mathrm{inr}}_g$ of a
  generator.

## Main results

* `SymplecticGeometry.CircleMFSet.lineBundleModelThomCap_comp_d`: `lineBundleModelThomCap`
  commutes with the singular differentials.
* `SymplecticGeometry.CircleMFSet.absolutePushforwardCapChainMap_f_lineBundleZeroSection_apply`:
  $p_*(s_* (k_\sigma)_* x ⌢ \tau) = (k_\sigma)_* \, p_*((\iota_0)_* x ⌢ K_\sigma^* \tau)$.
* `SymplecticGeometry.CircleMFSet.thomComparisonInr_f_fibreFillingCochain_v_chainsLof`:
  `thomComparisonInr` on the value of `fibreFillingCochain` on a generator.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open Bundle CategoryTheory HomologicalComplex ComplexShape TauCeti

namespace SymplecticGeometry

namespace CircleMFSet

open circleBorel

attribute [local instance] CirclePair.mulAction

section Model

variable {Y : CircleMFSet.{0}} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section) {i : Y.base.ι}
  (σ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj i)

/-- **Capping with the pulled-back Thom cochain in the model, as a chain map.** The chain map from
the singular chains of the base cell $\mathrm{cell}(i)$ to their extension along
`embeddingDownAdd (finrank ℝ (ULift ℂ))` (the same chains, placed two degrees higher) which sends
`x` to $p_*((\iota_0)_* x ⌢ K_\sigma^* \tau)$: the pushforward along the zero section
$\iota_0 : p \mapsto (p, 0)$, the quotient map onto the relative chains of
$(\mathrm{cell}(i) \times \mathbb C, \emptyset)$, `TopPair.absolutePushforwardCapChainMap` along
the first projection to $(\mathrm{cell}(i), \emptyset)$ for the pull-back of `thomCochain R P`
along the model map, and the extension of the inverse of the isomorphism
`TopPair.singularChainsIsoOfIsEmpty` from the singular chains of $\mathrm{cell}(i)$ onto its
relative chains modulo the empty subspace. -/
def lineBundleModelThomCapChainMap :
    (singularChains R).obj (TopCat.of (Y.base.cell i)) ⟶
      ((singularChains R).obj (TopCat.of (Y.base.cell i))).extend
        (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ))) :=
  (singularChains R).map (TopCat.ofHom ((ContinuousMap.id (Y.base.cell i)).prodMk
      (ContinuousMap.const _ (0 : ℂ)))) ≫
    (TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i × ℂ)))).singularChainComplexπ
      (ModuleCat.of R R) ≫
    TopPair.absolutePushforwardCapChainMap
      (TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ)
      (ModuleCat.of R R) _
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleModelPairMap P e σ)))
        (ModuleCat.of R R)).f _ ≫ thomCochain R P)
      (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P)) ≫
    extendMap ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainsIsoOfIsEmpty
      (ModuleCat.of R R)).inv _

/-- `lineBundleModelThomCapChainMap` is the pushforward along the zero section, then the quotient
onto the relative chains modulo the empty subspace, the cap product with the pulled-back Thom
cochain and the extension of the inverse of the quotient map of the base cell. -/
theorem lineBundleModelThomCapChainMap_def :
    lineBundleModelThomCapChainMap P R e σ =
      (singularChains R).map (TopCat.ofHom ((ContinuousMap.id (Y.base.cell i)).prodMk
          (ContinuousMap.const _ (0 : ℂ)))) ≫
        (TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i × ℂ)))).singularChainComplexπ
          (ModuleCat.of R R) ≫
        TopPair.absolutePushforwardCapChainMap
          (TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ)
          (ModuleCat.of R R) _
          ((SSet.chainComplexMap
            (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleModelPairMap P e σ)))
            (ModuleCat.of R R)).f _ ≫ thomCochain R P)
          (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P)) ≫
        extendMap
          ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainsIsoOfIsEmpty
            (ModuleCat.of R R)).inv _ :=
  (rfl)

/-- **Capping with the pulled-back Thom cochain in the model.** In degree `m + 2`, the map from the
singular chains of the base cell $\mathrm{cell}(i)$ to those of degree `m` which sends `x` to
$p_*((\iota_0)_* x ⌢ K_\sigma^* \tau)$: the component of `lineBundleModelThomCapChainMap` in
degree `m + 2`, read in degree `m` of the singular chains through
`HomologicalComplex.extendXIso`. -/
def lineBundleModelThomCap (m : ℕ) :
    ((singularChains R).obj (TopCat.of (Y.base.cell i))).X (m + 2) ⟶
      ((singularChains R).obj (TopCat.of (Y.base.cell i))).X m :=
  (lineBundleModelThomCapChainMap P R e σ).f (m + 2) ≫
    (((singularChains R).obj (TopCat.of (Y.base.cell i))).extendXIso _ (i := m) (by simp)).hom

/-- `lineBundleModelThomCap` is the component of `lineBundleModelThomCapChainMap` in degree
`m + 2`, read in degree `m` through `HomologicalComplex.extendXIso`. -/
theorem lineBundleModelThomCap_def (m : ℕ) :
    lineBundleModelThomCap P R e σ m =
      (lineBundleModelThomCapChainMap P R e σ).f (m + 2) ≫
        (((singularChains R).obj (TopCat.of (Y.base.cell i))).extendXIso _ (i := m)
          (by simp)).hom :=
  (rfl)

/-- `lineBundleModelThomCap` on a chain `x`: the factors of `lineBundleModelThomCapChainMap_def`,
in degree `m + 2` and with the inverse of the quotient map read in degree `m`, applied to `x` in
turn. -/
theorem lineBundleModelThomCap_apply (m : ℕ)
    (x : ((singularChains R).obj (TopCat.of (Y.base.cell i))).X (m + 2)) :
    (lineBundleModelThomCap P R e σ m).hom x =
      (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainsIsoOfIsEmpty
        (ModuleCat.of R R)).inv.f m).hom
        ((((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplex
          (ModuleCat.of R R)).extendXIso _ (i := m) (by simp)).hom.hom
        (((TopPair.absolutePushforwardCapChainMap (TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ)
          (ModuleCat.of R R) _
          ((SSet.chainComplexMap (TopCat.toSSet.map
            (TopPair.Hom.fst (lineBundleModelPairMap P e σ))) (ModuleCat.of R R)).f _ ≫
              thomCochain R P)
          (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P))).f (m + 2)).hom
        ((((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i × ℂ)))).singularChainComplexπ
          (ModuleCat.of R R)).f (m + 2)).hom
        ((((singularChains R).map (TopCat.ofHom ((ContinuousMap.id (Y.base.cell i)).prodMk
          (ContinuousMap.const _ (0 : ℂ))))).f (m + 2)).hom x)))) := by
  rw [lineBundleModelThomCap_def, ← extendMap_f_comp_extendXIso_hom_apply,
    lineBundleModelThomCapChainMap_def]
  -- The components of a composite of chain maps, applied to `x` in turn. Not a consequence of
  -- `comp_f` and `ModuleCat.hom_comp`: the intermediate complexes agree only up to unfolding
  -- `singularChains`, so these lemmas do not rewrite the composite.
  rfl

/-- **`lineBundleModelThomCap` commutes with the singular differentials.** For a singular chain
`x` of degree `m + 3` of the base cell $\mathrm{cell}(i)$,
$p_*((\iota_0)_* \partial x ⌢ K_\sigma^* \tau) = \partial \, p_*((\iota_0)_* x ⌢ K_\sigma^* \tau)$.
No sign appears, since the sign of `TopPair.absolutePushforwardCapChainMap` is already part of
that chain map. -/
@[reassoc]
theorem lineBundleModelThomCap_comp_d (m : ℕ) :
    lineBundleModelThomCap P R e σ (m + 1) ≫
        ((singularChains R).obj (TopCat.of (Y.base.cell i))).d (m + 1) m =
      ((singularChains R).obj (TopCat.of (Y.base.cell i))).d (m + 3) (m + 2) ≫
        lineBundleModelThomCap P R e σ m := by
  -- `lineBundleModelThomCapChainMap` commutes with the differentials, and so does the
  -- identification of the singular chains with their extension (Tau Ceti's
  -- `HomologicalComplex.extend_d_comp_extendXIso_hom`).
  rw [lineBundleModelThomCap_def, lineBundleModelThomCap_def, Category.assoc,
    ← extend_d_comp_extendXIso_hom _ _ (i' := m + 3) (j' := m + 2) (i := m + 1) (j := m)
      (by simp) (by simp), Hom.comm_assoc]

/-- **The comparison map on the chains pushed forward along $k_\sigma$.** For a singular chain `x`
of degree `m + 2` of the base cell $\mathrm{cell}(i)$: the relative chain of $(k_\sigma)_* x$ of
the Borel pair, pushed forward along the zero section $s$ of the Borel line bundle, capped with the
Thom cochain and pushed forward along the projection $p$, is $(k_\sigma)_*$ of the chain
`lineBundleModelThomCap P R e σ m x`, as a relative chain of degree `m` of the Borel pair read in
degree `m + 2` of its extension along `embeddingDownAdd (finrank ℝ (ULift ℂ))`:
$p_*(s_* (k_\sigma)_* x ⌢ \tau) = (k_\sigma)_* \, p_*((\iota_0)_* x ⌢ K_\sigma^* \tau)$. -/
theorem absolutePushforwardCapChainMap_f_lineBundleZeroSection_apply (m : ℕ)
    (x : ((singularChains R).obj (TopCat.of (Y.base.cell i))).X (m + 2)) :
    ((TopPair.absolutePushforwardCapChainMap (lineBundleProj.app P) (ModuleCat.of R R) _
        (thomCochain R P) (d_comp_thomCochain R P)).f (m + 2)).hom
      (((TopPair.singularChainComplexMap (lineBundleZeroSection.app P)
        (ModuleCat.of R R)).f (m + 2)).hom
        ((((circleBorel.base.obj P).singularChainComplexπ (ModuleCat.of R R)).f (m + 2)).hom
          ((((singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
            ((pairSectionBorelFamilyHom P e).app i σ))).f (m + 2)).hom x))) =
      ((((circleBorel.base.obj P).singularChainComplex (ModuleCat.of R R)).extendXIso
          (embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ))) (by simp)).inv).hom
        ((((circleBorel.base.obj P).singularChainComplexπ (ModuleCat.of R R)).f m).hom
          ((((singularChains R).map (TopCat.ofHom (Y := (circleBorel.base.obj P).fst)
            ((pairSectionBorelFamilyHom P e).app i σ))).f m).hom
              ((lineBundleModelThomCap P R e σ m).hom x))) := by
  -- The cap product is natural along `K_σ` over `k_σ`.
  have hnat := congr_hom (TopPair.absolutePushforwardCapChainMap_naturality (lineBundleProj.app P)
    (ModuleCat.of R R) _ (lineBundleModelPairMap P e σ) _ _
    (lineBundleModelPairMap_comp_lineBundleProj P e σ) (thomCochain R P)
    (d_comp_thomCochain R P)) (m + 2)
  rw [comp_f, comp_f] at hnat
  -- `s ∘ k_σ = K_σ ∘ ι₀`.
  have hs := congr_hom (show TopPair.singularChainComplexMap (pairSectionBorelPairMap P e σ)
      (ModuleCat.of R R) ≫
      TopPair.singularChainComplexMap (lineBundleZeroSection.app P) (ModuleCat.of R R) =
      TopPair.singularChainComplexMap (TopPair.ofSubsetEmptyZeroSection (Y.base.cell i) ℂ)
        (ModuleCat.of R R) ≫
      TopPair.singularChainComplexMap (lineBundleModelPairMap P e σ) (ModuleCat.of R R) by
    rw [← TopPair.singularChainComplexMap_comp, ← TopPair.singularChainComplexMap_comp,
      ofSubsetEmptyZeroSection_comp_lineBundleModelPairMap]) (m + 2)
  rw [comp_f, comp_f] at hs
  -- The quotient maps onto relative chains commute with the pushforwards along `k_σ` and `ι₀`
  -- (`TopPair.singularChainComplexπ_f_singularChains_map_f_apply`), and the pushforward along
  -- `k_σ` of the inverse of `TopPair.singularChainsIsoOfIsEmpty` is the map of relative chains.
  rw [← pairSectionBorelPairMap_fst, TopPair.singularChainComplexπ_f_singularChains_map_f_apply,
    elementwise_of% hs, elementwise_of% hnat, extendMap_f _ _ (i := m) (by simp),
    lineBundleModelThomCap_apply,
    TopPair.singularChainComplexπ_f_singularChains_map_f_singularChainsIsoOfIsEmpty_inv_f_apply,
    ← TopPair.ofSubsetEmptyZeroSection_fst (Y.base.cell i) ℂ,
    TopPair.singularChainComplexπ_f_singularChains_map_f_apply]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]

end Model

section Generator

open MulAction

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
  (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
  (w : PLCell.circle.orientation ⊤)

/-- **The chain $c^{\mathrm{inr}}_g$ of a generator.** For a singular `n`-simplex `f` of `E/S¹` and
an equivariant map `σ` over it, the generator `g = (f, σ)` of the equivariant chains of
`simplicial hE`: the singular `n`-chain of the simplex $\Delta^n$ obtained from the filling chain
$D_f$ = `fibreFillingChain τ hτ R w f` by `lineBundleModelThomCap`, that is
$p_*((\iota_0)_* D_f ⌢ K_g^* \tau)$. -/
def fibreFillingInrChain {n : ℕ} (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{0} n))).X n :=
  (lineBundleModelThomCap P R e σ n).hom (fibreFillingChain τ hτ R w f)

/-- `fibreFillingInrChain` is `lineBundleModelThomCap` of the filling chain. -/
theorem fibreFillingInrChain_def {n : ℕ}
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩) :
    fibreFillingInrChain P R e τ hτ w f σ =
      (lineBundleModelThomCap P R e σ n).hom (fibreFillingChain τ hτ R w f) :=
  (rfl)

/-- **The comparison map on the filling chain of a generator** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. Let `g` be the generator of degree `n` of the equivariant chains of
`simplicial hE` on the ambient space `X` of `P` with index a singular simplex `f` of `E/S¹` and an
equivariant map `σ` over it, and `r : R`. The chain map `circleChains.thomComparisonInr R P`
sends the value of `fibreFillingCochain P R e τ hτ w` on `r` times `g`, with the standard
orientation, in cochain degree $-(n+1)$, to `r` times the relative chain of the Borel pair of the
pushforward of `fibreFillingInrChain P R e τ hτ w f σ` along the map
$k_g : p \mapsto [\sigma(p, 0)_1, e_f(p, 0)_1]$ from $\Delta^n$ to $B(X)$, in the same cochain
degree of `(circleChains.baseChains R).obj P`. -/
theorem thomComparisonInr_f_fibreFillingCochain_v_chainsLof (n : ℕ) {p : ℤ}
    (hp : (embeddingUpIntLE (-1)).f n = p) (hq : (embeddingUpIntLE 1).f (n + 2) = p)
    (f : C(PLCell.simplex.{0} n, orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩)
    (r : R) :
    ((circleChains.thomComparisonInr R P).f p).hom
      (((fibreFillingCochain P R e τ hτ w).v p p (add_zero p)).hom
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
                (fibreFillingInrChain P R e τ hτ w f σ))))) := by
  rw [fibreFillingCochain_v_chainsLof P R e τ hτ w n hp hq (add_zero p) f σ r, map_smul]
  congr 1
  erw [circleChains.thomComparisonInr_f_chainsFunctorπ_f_extendXIso_inv R P n hq]
  -- Through the identifications of the two forms of the relative chains, `thomCapMap` is the cap
  -- product.
  have h : eqToHom (TopPair.singularChainComplexFunctor_obj_obj (C := ModuleCat.{0} R)
      (lineBundlePair.obj P) (ModuleCat.of R R)).symm ≫ circleChains.thomCapMap R P =
      TopPair.absolutePushforwardCapChainMap (lineBundleProj.app P) (ModuleCat.of R R) _
          (thomCochain R P) (d_comp_thomCochain R P) ≫
        extendMap (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _).symm) _ := by
    rw [circleChains.thomCapMap_def, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [congr_hom h (n + 2), comp_f, extendMap_f _ _ (i := n) (by simp)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [absolutePushforwardCapChainMap_f_lineBundleZeroSection_apply P R e σ n
    (fibreFillingChain τ hτ R w f)]
  rw [Iso.inv_hom_id_apply, fibreFillingInrChain_def]

end Generator

end CircleMFSet

end SymplecticGeometry

end
