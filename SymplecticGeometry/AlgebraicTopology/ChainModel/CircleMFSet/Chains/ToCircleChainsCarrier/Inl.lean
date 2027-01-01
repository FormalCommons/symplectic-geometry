/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChainsCarrier.Model
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Comparison

/-!
# The chain homotopy of `thomComparison` on chains pushed from a total cell

Let `P` be a circle pair with ambient space $X$, `Y` a circle MF-set, `e` a section of the family
of equivariant maps of `Y` to $F = ES^1$, and `σ` an equivariant map over an index `i` to $X$.
Write $\psi$ for the first component of the pair of `σ` and $e_i$, a map from the total cell
$\mathrm{cell}(i) \times S^1$ to $X \times F = E(X)$, $K_\sigma$ for the model map
`SymplecticGeometry.CircleMFSet.lineBundleModelMap P e σ` from $\mathrm{cell}(i) \times \mathbb C$
to the Borel line bundle, and $k_\sigma$ for the map
`(SymplecticGeometry.CircleMFSet.pairSectionBorelFamilyHom P e).app i σ` from $\mathrm{cell}(i)$
to $B(X)$ (all in `CircleMFSet/Chains/ToCircleChainsCarrier/Model.lean`).

The spaces $\mathrm{cell}(i) \times S^1$, $\mathrm{cell}(i) \times \mathbb C$ and
$\mathrm{cell}(i)$ are read as pairs with empty subspace, so that $K_\sigma$, $k_\sigma$, the
first projection and the radial homotopy `SymplecticGeometry.CircleMFSet.totalCellRadialHomotopy`
become maps and a homotopy of pairs
(`SymplecticGeometry.CircleMFSet.lineBundleModelPairMap`,
`SymplecticGeometry.CircleMFSet.pairSectionBorelPairMap`,
`SymplecticGeometry.CircleMFSet.cellFstPairMap`,
`SymplecticGeometry.CircleMFSet.totalCellRadialPairHomotopy`).

For `m : ℕ`, the linear map `SymplecticGeometry.CircleMFSet.radialThomCapChain P e σ R m` sends a
singular `(m+1)`-chain `x` of the total cell to the `m`-chain
$$c_\sigma(x) = \mathrm{fst}_*\big(H^{\mathrm{rad}}(x) ⌢ K_\sigma^*\tau\big)$$
of $\mathrm{cell}(i)$ (relative to the empty subspace), where $H^{\mathrm{rad}}$ is the chain
homotopy of the radial homotopy and $\tau$ is `SymplecticGeometry.circleBorel.thomCochain R P`;
the cap and push-forward is `TopPair.absolutePushforwardCapChainMap`
(`SymplecticGeometry.CircleMFSet.radialThomCapChain_apply`).

The main result, `SymplecticGeometry.CircleMFSet.thomComparisonHomotopy_hom_map_totalCell`, says
that the homotopy `SymplecticGeometry.circleChains.thomComparisonHomotopy R P`, from degree
`m + 1` to degree `m + 2`, sends the relative chain of $\psi_* x$ in the Borel total pair (read as
`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle` reads chains of $X \times F$ there)
to the relative chain $(k_\sigma)_* c_\sigma(x)$ of the Borel base pair, in degree `m + 2` of its
extension along `ComplexShape.embeddingDownAdd 2`. The proof commutes the chain homotopy of
`SymplecticGeometry.circleBorel.sphereBundleHomotopy P` with $\psi_*$ and $(K_\sigma)_*$
(`TopPair.Homotopy.singularChainComplexMap_hom_comm`, from
`SymplecticGeometry.CircleMFSet.ofHom_pair_map_fst_whiskerRight_sphereBundleHomotopy`), and then
moves $(K_\sigma)_*$ through the cap by `TopPair.absolutePushforwardCapChainMap_naturality`, with
the square $p \circ K_\sigma = k_\sigma \circ \mathrm{fst}$
(`SymplecticGeometry.CircleMFSet.thomPairProj_comp_lineBundleModelMap`).

For the standard simplicial circle MF-set `simplicial hE` and a generator `g` of degree `n`, with
index a singular simplex `f` of `E/S¹` and an equivariant map `σ` over it, the chain
`SymplecticGeometry.CircleMFSet.radialThomCapFundamentalChain` is $c_g = c_\sigma(x_f)$ for the
fundamental chain $x_f$ of the total cell $\Delta^n \times S^1$
(`SymplecticGeometry.CircleMFSet.totalFundamentalChain`). Since the cocycle
`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle` sends `r • g` to
$(-1)^{n+1} r\, \psi_* x_f$ (`SymplecticGeometry.CircleMFSet.transferTriangulationCocycle_v`,
`SymplecticGeometry.CircleMFSet.transferTriangulation_f_chainsLof`), and the comparison map
`SymplecticGeometry.circleChains.thomComparison` is the extended homotopy on the component
`SymplecticGeometry.circleChains.inl` of the cone
(`SymplecticGeometry.circleChains.inl_v_thomComparison_app_f`, `Homotopy.extend_hom_eq`), the
main result gives the image of `r • g` in cochain degree $-(n+1)$ of the chains of the Borel base
pair: $(-1)^{n+1} r\, (k_g)_* c_g$
(`CircleMFSet.thomComparison_app_f_inl_v_transferTriangulationCocycle_v_chainsLof`).

The first result is the computation on the chains of the total space in the proof of
[Pardon2016, Lemma 8.7.10], before the cone and the extension to cochain complexes indexed by
`ℤ`; the second reads it in the cone, on a generator.

## Main definitions

* `SymplecticGeometry.CircleMFSet.radialThomCapChain`: the chain $c_\sigma(x)$.
* `SymplecticGeometry.CircleMFSet.radialThomCapFundamentalChain`: the chain $c_g$ of a generator
  of `simplicial hE`.

## Main results

* `SymplecticGeometry.CircleMFSet.thomComparisonHomotopy_hom_map_totalCell`: the homotopy of
  `thomComparison` on $\psi_* x$ is $(k_\sigma)_* c_\sigma(x)$.
* `CircleMFSet.thomComparison_app_f_inl_v_transferTriangulationCocycle_v_chainsLof`:
  on a generator `g` of `simplicial hE`, the component of `thomComparison` on the chains of the
  total space, after `transferTriangulationCocycle`, is $(-1)^{n+1} (k_g)_* c_g$.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory TauCeti Module HomologicalComplex

namespace SymplecticGeometry

namespace CircleMFSet

open circleBorel

attribute [local instance] CirclePair.mulAction

variable {Y : CircleMFSet.{0}} (P : CirclePair.{0})
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section) {i : Y.base.ι}
  (σ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj i)

/-- The first component $\psi$ of the pair of `σ` and $e_i$, as a map of pairs from the total cell
with empty subspace to the Borel total pair of `P`. -/
private def totalCellPairMap :
    TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total)) ⟶
      CirclePair.forget.obj (total.obj P) :=
  TopPair.ofSubsetLift (TopCat.ofHom (X := TopCat.of (Y.circleCell i).total)
    (Y := ((circleBorel.total ⋙ CirclePair.forget).obj P).fst)
    (ContinuousMap.fst.comp (σ.pair (e.val i)).map)) (Set.mapsTo_empty _ _)

/-- **The model map as a map of pairs**: $K_\sigma$ from $\mathrm{cell}(i) \times \mathbb C$ with
empty subspace to the pair of the Borel line bundle of `P`. -/
def lineBundleModelPairMap :
    TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i × ℂ))) ⟶ lineBundlePair.obj P :=
  TopPair.ofSubsetLift (TopCat.ofHom (Y := (lineBundlePair.obj P).fst)
    (lineBundleModelMap P e σ)) (Set.mapsTo_empty _ _)

/-- On ambient spaces, `lineBundleModelPairMap` is the model map. -/
@[simp]
theorem lineBundleModelPairMap_fst_apply (x : Y.base.cell i × ℂ) :
    TopPair.Hom.fst (lineBundleModelPairMap P e σ) x = lineBundleModelMap P e σ x :=
  (TopPair.ofSubsetLift_fst_apply _ _ x).trans (TopCat.ofHom_apply _ _)

/-- **The map $k_\sigma$ as a map of pairs**: from $\mathrm{cell}(i)$ with empty subspace to the
Borel base pair of `P`. -/
def pairSectionBorelPairMap :
    TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i))) ⟶ circleBorel.base.obj P :=
  TopPair.ofSubsetLift (TopCat.ofHom ((pairSectionBorelFamilyHom P e).app i σ))
    (Set.mapsTo_empty _ _)

/-- On ambient spaces, `pairSectionBorelPairMap` is $k_\sigma$. -/
@[simp]
theorem pairSectionBorelPairMap_fst_apply (p : Y.base.cell i) :
    TopPair.Hom.fst (pairSectionBorelPairMap P e σ) p = (pairSectionBorelFamilyHom P e).app i σ p :=
  (TopPair.ofSubsetLift_fst_apply _ _ p).trans (TopCat.ofHom_apply _ _)

variable (Y i) in
/-- The first projection $\mathrm{cell}(i) \times \mathbb C \to \mathrm{cell}(i)$, as a map of
pairs with empty subspaces. -/
def cellFstPairMap :
    TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i × ℂ))) ⟶
      TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i))) :=
  TopPair.ofSubsetMap (TopCat.ofHom ContinuousMap.fst) (Set.mapsTo_empty _ _)

/-- On ambient spaces, `cellFstPairMap` is the first projection. -/
@[simp]
theorem cellFstPairMap_fst_apply (x : Y.base.cell i × ℂ) :
    TopPair.Hom.fst (cellFstPairMap Y i) x = x.1 :=
  (TopPair.ofSubsetMap_fst_apply (B := (∅ : Set (TopCat.of (Y.base.cell i × ℂ))))
    (B' := (∅ : Set (TopCat.of (Y.base.cell i)))) _ _ x).trans (TopCat.ofHom_apply _ _)

/-- The model map lies over $k_\sigma$, as maps of pairs: $K_\sigma$ followed by the projection of
the Borel line bundle pair is the first projection followed by $k_\sigma$. -/
theorem lineBundleModelPairMap_comp_lineBundleProj :
    lineBundleModelPairMap P e σ ≫ lineBundleProj.app P =
      cellFstPairMap Y i ≫ pairSectionBorelPairMap P e σ := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
    cellFstPairMap_fst_apply, pairSectionBorelPairMap_fst_apply]
  exact (lineBundleProj_app_fst_apply _).trans ((congrArg TotalSpace.proj
    (lineBundleModelPairMap_fst_apply P e σ x)).trans (proj_lineBundleModelMap P e σ x))

variable (Y i) in
/-- **The radial homotopy as a homotopy of pairs**: `totalCellRadialHomotopy Y i`, from
$(p, a) \mapsto (p, 0)$ to $(p, a) \mapsto (p, \mathrm{toCircle}(a))$, between maps of pairs from
the total cell to $\mathrm{cell}(i) \times \mathbb C$, both with empty subspaces. -/
def totalCellRadialPairHomotopy :
    TopPair.Homotopy
      (TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
        (B' := (∅ : Set (TopCat.of (Y.base.cell i × ℂ))))
        (TopCat.ofHom (totalCellZeroMap Y i)) (Set.mapsTo_empty _ _))
      (TopPair.ofSubsetMap (TopCat.ofHom (totalCellUnitCircleMap Y i)) (Set.mapsTo_empty _ _)) :=
  TopPair.ofSubsetHomotopy (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
    (B' := (∅ : Set (TopCat.of (Y.base.cell i × ℂ)))) (g₀ := TopCat.ofHom (totalCellZeroMap Y i))
    (g₁ := TopCat.ofHom (totalCellUnitCircleMap Y i)) (totalCellRadialHomotopy Y i)
    (fun _ _ h ↦ h.elim)

/-- On ambient spaces, `totalCellRadialPairHomotopy` is the radial homotopy. -/
@[simp]
theorem totalCellRadialPairHomotopy_fst_apply (q : unitInterval × (Y.circleCell i).total) :
    (totalCellRadialPairHomotopy Y i).fst q = totalCellRadialHomotopy Y i q :=
  TopPair.ofSubsetHomotopy_fst_apply (B := (∅ : Set (TopCat.of (Y.circleCell i).total)))
    (B' := (∅ : Set (TopCat.of (Y.base.cell i × ℂ)))) _ _ q

variable (R : Type) [CommRing R]

/-- **The chain $c_\sigma(x)$**: the linear map from singular `(m+1)`-chains `x` of the total
cell $\mathrm{cell}(i) \times S^1$ to `m`-chains of $\mathrm{cell}(i)$ (relative to the empty
subspace) sending `x` to $\mathrm{fst}_*(H^{\mathrm{rad}}(x) ⌢ K_\sigma^*\tau)$: the chain homotopy
of `totalCellRadialPairHomotopy`, from degree `m + 1` to `m + 2`, then the cap product with the
pull-back along the model map $K_\sigma$ of the Thom cochain `thomCochain R P` and the push-forward
along the first projection (`TopPair.absolutePushforwardCapChainMap`, whose sign is `1` since
$\tau$ has the even degree `finrank ℝ (ULift ℂ) = 2`), read in degree `m`
(`radialThomCapChain_apply`). -/
def radialThomCapChain (m : ℕ) :
    ((singularChains R).obj (TopCat.of (Y.circleCell i).total)).X (m + 1) ⟶
      ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplex
        (ModuleCat.of R R)).X m :=
  ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total))).singularChainComplexπ
      (ModuleCat.of R R)).f (m + 1) ≫
    ((totalCellRadialPairHomotopy Y i).singularChainComplexMap (ModuleCat.of R R)).hom
      (m + 1) (m + 2) ≫
    (TopPair.absolutePushforwardCapChainMap (cellFstPairMap Y i) (ModuleCat.of R R)
      (finrank ℝ (ULift.{0} ℂ))
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleModelPairMap P e σ)))
        (ModuleCat.of R R)).f _ ≫ thomCochain R P)
      (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P))).f (m + 2) ≫
    (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplex
      (ModuleCat.of R R)).extendXIso (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ)))
        (by simp)).hom

theorem radialThomCapChain_def (m : ℕ) :
    radialThomCapChain P e σ R m =
      ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total))).singularChainComplexπ
          (ModuleCat.of R R)).f (m + 1) ≫
        ((totalCellRadialPairHomotopy Y i).singularChainComplexMap (ModuleCat.of R R)).hom
          (m + 1) (m + 2) ≫
        (TopPair.absolutePushforwardCapChainMap (cellFstPairMap Y i) (ModuleCat.of R R)
          (finrank ℝ (ULift.{0} ℂ))
          ((SSet.chainComplexMap (TopCat.toSSet.map
            (TopPair.Hom.fst (lineBundleModelPairMap P e σ))) (ModuleCat.of R R)).f _ ≫
              thomCochain R P)
          (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P))).f (m + 2) ≫
        (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplex
          (ModuleCat.of R R)).extendXIso (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ)))
            (by simp)).hom :=
  (rfl)

/-- The value of `radialThomCapChain` at a singular chain `x` of the total cell: the chain homotopy
of the radial homotopy on the relative chain of `x`, capped with $K_\sigma^*\tau$ and pushed
forward along the first projection, read in degree `m`. -/
theorem radialThomCapChain_apply (m : ℕ)
    (x : ((singularChains R).obj (TopCat.of (Y.circleCell i).total)).X (m + 1)) :
    radialThomCapChain P e σ R m x =
      (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplex
        (ModuleCat.of R R)).extendXIso (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ)))
          (by simp)).hom
        ((TopPair.absolutePushforwardCapChainMap (cellFstPairMap Y i) (ModuleCat.of R R)
          (finrank ℝ (ULift.{0} ℂ))
          ((SSet.chainComplexMap (TopCat.toSSet.map
            (TopPair.Hom.fst (lineBundleModelPairMap P e σ))) (ModuleCat.of R R)).f _ ≫
              thomCochain R P)
          (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P))).f (m + 2)
          (((totalCellRadialPairHomotopy Y i).singularChainComplexMap (ModuleCat.of R R)).hom
            (m + 1) (m + 2)
            (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total))).singularChainComplexπ
              (ModuleCat.of R R)).f (m + 1) x))) :=
  (rfl)

/-- **The homotopy of `thomComparison` on a chain pushed from a total cell.** For a singular
`(m+1)`-chain `x` of the total cell, the homotopy `circleChains.thomComparisonHomotopy R P`, from
degree `m + 1` to degree `m + 2`, sends the relative chain in the Borel total pair of
$\psi_* x$, where $\psi$ is the first component of the pair of `σ` and $e_i$ (read through
`forget_obj_total_fst` and the quotient map, as `transferTriangulationCocycle` reads chains of
$X \times F$), to the relative chain $(k_\sigma)_* c_\sigma(x)$ of the Borel base pair, where
$c_\sigma(x)$ is `radialThomCapChain P e σ R m x`, read in degree `m + 2` of the extension along
`ComplexShape.embeddingDownAdd 2`. -/
theorem thomComparisonHomotopy_hom_map_totalCell (m : ℕ)
    (x : ((singularChains R).obj (TopCat.of (Y.circleCell i).total)).X (m + 1)) :
    (circleChains.thomComparisonHomotopy R P).hom (m + 1) (m + 2)
      ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj
          (C := ModuleCat.{0} R) (CirclePair.forget.obj (total.obj P))
          (ModuleCat.of R R)).symm).f (m + 1)
        (((CirclePair.forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of R R)).f
          (m + 1)
          (((singularChains R).map (eqToHom (forget_obj_total_fst P).symm)).f (m + 1)
            (((singularChains R).map (TopCat.ofHom
              (ContinuousMap.fst.comp (σ.pair (e.val i)).map))).f (m + 1) x)))) =
      ((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj
          (circleBorel.base.obj P)).extendXIso
            (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ)))
          (by simp)).inv
        ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj
            (C := ModuleCat.{0} R) (circleBorel.base.obj P) (ModuleCat.of R R)).symm).f m
          ((TopPair.singularChainComplexMap (pairSectionBorelPairMap P e σ)
            (ModuleCat.of R R)).f m (radialThomCapChain P e σ R m x))) := by
  have hψ : TopPair.Hom.fst (totalCellPairMap P e σ) =
      TopCat.ofHom (ContinuousMap.fst.comp (σ.pair (e.val i)).map) ≫
        eqToHom (forget_obj_total_fst P).symm := by
    rw [totalCellPairMap, TopPair.ofSubsetLift_fst]
    -- `forget_obj_total_fst P` holds by `rfl`, so its `eqToHom` is the identity of
    -- `TopCat.of (X × ULift F)`; it only changes how the target of the map is written.
    rfl
  have huv : TopPair.Hom.fst (totalCellPairMap P e σ) ▷ TopCat.I ≫
      (sphereBundleHomotopy P).fst.h =
        (totalCellRadialPairHomotopy Y i).fst.h ≫
          TopPair.Hom.fst (lineBundleModelPairMap P e σ) := by
    have hrad : (totalCellRadialPairHomotopy Y i).fst.h =
        TopCat.Homotopy.h (f₀ := TopCat.ofHom (X := TopCat.of (Y.circleCell i).total)
          (Y := TopCat.of (Y.base.cell i × ℂ)) (totalCellZeroMap Y i))
          (f₁ := TopCat.ofHom (totalCellUnitCircleMap Y i)) (totalCellRadialHomotopy Y i) := by
      ext p
      rw [TopCat.Homotopy.h_hom_apply, TopCat.Homotopy.h_hom_apply,
        totalCellRadialPairHomotopy_fst_apply]
    rw [totalCellPairMap, lineBundleModelPairMap, TopPair.ofSubsetLift_fst,
      TopPair.ofSubsetLift_fst, hrad]
    exact ofHom_pair_map_fst_whiskerRight_sphereBundleHomotopy P e σ
  have hnat := TopPair.absolutePushforwardCapChainMap_naturality (lineBundleProj.app P)
    (ModuleCat.of R R) _ (lineBundleModelPairMap P e σ) (cellFstPairMap Y i)
    (pairSectionBorelPairMap P e σ) (lineBundleModelPairMap_comp_lineBundleProj P e σ)
    (thomCochain R P) (d_comp_thomCochain R P)
  have hcomm := TopPair.Homotopy.singularChainComplexMap_hom_comm
    (totalCellRadialPairHomotopy Y i) (sphereBundleHomotopy P) huv (ModuleCat.of R R)
    (m + 1) (m + 2)
  have hx : ((CirclePair.forget.obj (total.obj P)).singularChainComplexπ (ModuleCat.of R R)).f
      (m + 1) (((singularChains R).map (eqToHom (forget_obj_total_fst P).symm)).f (m + 1)
        (((singularChains R).map (TopCat.ofHom
          (ContinuousMap.fst.comp (σ.pair (e.val i)).map))).f (m + 1) x)) =
      (TopPair.singularChainComplexMap (totalCellPairMap P e σ) (ModuleCat.of R R)).f (m + 1)
        (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total))).singularChainComplexπ
          (ModuleCat.of R R)).f (m + 1) x) := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp, ← hψ]
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (TopPair.singularChainComplexπ_pair_naturality (totalCellPairMap P e σ)
        (ModuleCat.of R R)) (m + 1)) x
  rw [hx, circleChains.thomComparisonHomotopy_def, Homotopy.compRight_hom,
    Homotopy.compLeft_hom, circleChains.thomCapMap_def, radialThomCapChain_apply]
  simp only [HomologicalComplex.comp_f, Category.assoc, HomologicalComplex.eqToHom_f,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ConcreteCategory.comp_apply]
  rw [← ConcreteCategory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
    ConcreteCategory.id_apply, ← ConcreteCategory.comp_apply _
      (((sphereBundleHomotopy P).singularChainComplexMap _).hom _ _), hcomm,
    ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply _
      ((TopPair.absolutePushforwardCapChainMap _ _ _ _ _).f _), ← HomologicalComplex.comp_f, hnat]
  have h : (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ))).f m = m + 2 := by simp
  rw [HomologicalComplex.comp_f, extendMap_f _ _ h, extendMap_f _ _ h]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, HomologicalComplex.eqToHom_f]

section Simplicial

/-! ### On a generator of the standard simplicial circle MF-set -/

open scoped TensorProduct

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E}

/-- **The chain $c_g$ of a generator** of the standard simplicial circle MF-set `simplicial hE`,
with index a singular simplex `f` of `E/S¹` and an equivariant map `σ` over it: the singular
`n`-chain of $\Delta^n$ (relative to the empty subspace) that `radialThomCapChain P e σ R n`
assigns to the fundamental chain `totalFundamentalChain τ hτ R w f` of the total cell
$\Delta^n \times S^1$. -/
def radialThomCapFundamentalChain
    (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
    (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
    (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (f : C(PLCell.simplex.{0} n, MulAction.orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩) :
    ((TopPair.ofSubset
      (∅ : Set (TopCat.of ((simplicial hE).base.cell ⟨⟨n⟩, f⟩)))).singularChainComplex
        (ModuleCat.of R R)).X n :=
  radialThomCapChain P e σ R n (totalFundamentalChain τ hτ R w f)

theorem radialThomCapFundamentalChain_def
    (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
    (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
    (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (f : C(PLCell.simplex.{0} n, MulAction.orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩) :
    radialThomCapFundamentalChain P R e τ hτ w f σ =
      radialThomCapChain P e σ R n (totalFundamentalChain τ hτ R w f) :=
  (rfl)

/-- **The component of `thomComparison` on the chains of the total space, on a generator.** For
the standard simplicial circle MF-set `simplicial hE`, let `g` be the generator of degree `n` of
the equivariant chains on the ambient space of `P`, with index a singular simplex `f` of `E/S¹`
and an equivariant map `σ` over it. The cocycle `transferTriangulationCocycle P R e τ hτ w`, from
cochain degree $-(n+1)$ to $-n$, followed by the component `circleChains.inl R P` of the cone
`circleChains R` and the comparison map `circleChains.thomComparison R`, sends `r` times `g`,
with the standard orientation, to $(-1)^{n+1} r$ times the relative chain
$(k_g)_* c_g$ of the Borel base pair, where $c_g$ is `radialThomCapFundamentalChain` and $k_g$ is
the image of `σ` under `pairSectionBorelFamilyHom`, read in cochain degree $-(n+1)$ of the
extensions of the relative chains along `ComplexShape.embeddingDownAdd 2` (chain degree
`n + 2`) and then along `ComplexShape.embeddingUpIntLE 1`, as in `circleChains.baseChains`. -/
theorem thomComparison_app_f_inl_v_transferTriangulationCocycle_v_chainsLof
    (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
    (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
    (w : PLCell.circle.orientation ⊤) (n : ℕ) {p q : ℤ}
    (hp : (ComplexShape.embeddingUpIntLE (-1)).f n = p)
    (hq : (ComplexShape.embeddingUpIntLE 1).f (n + 1) = q) (hpq : p + 1 = q)
    (f : C(PLCell.simplex.{0} n, MulAction.orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n⟩, f⟩)
    (r : R) :
    ((circleChains.thomComparison R).app P).f p ((circleChains.inl R P).v q p (by omega)
      ((transferTriangulationCocycle P R e τ hτ w).val.v p q hpq
        ((((simplicial hE).chains (CirclePair.forget.obj P).fst R).extendXIso _ hp).inv
          (MFSet.Family.chainsLof R
            (⟨⟨⟨n⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
              ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator n)
            (r ⊗ₜ PLCell.stdSimplexOrientation ⊤))))) =
      ((n : ℤ) + 1).negOnePow • r •
        ((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj
          (circleBorel.base.obj P)).extend (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ)))
            |>.extendXIso (ComplexShape.embeddingUpIntLE 1) (i := n + 2) (i' := p)
              (by simp at hp ⊢; omega)).inv
          (((((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj
              (circleBorel.base.obj P)).extendXIso
                (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ))) (by simp)).inv
            ((eqToHom (TopPair.singularChainComplexFunctor_obj_obj
                (C := ModuleCat.{0} R) (circleBorel.base.obj P) (ModuleCat.of R R)).symm).f n
              ((TopPair.singularChainComplexMap (pairSectionBorelPairMap P e σ)
                (ModuleCat.of R R)).f n (radialThomCapFundamentalChain P R e τ hτ w f σ)))) := by
  subst hpq
  have hj : (ComplexShape.embeddingUpIntLE 1).f (n + 2) = p := by simp at hp ⊢; omega
  have hl (x) : ((circleChains.thomComparison R).app P).f p
      ((circleChains.inl R P).v (p + 1) p (by omega) x) =
      ((circleChains.thomComparisonHomotopy R P).extend (ComplexShape.embeddingUpIntLE 1)).hom
        (p + 1) p x :=
    ConcreteCategory.congr_hom (circleChains.inl_v_thomComparison_app_f R P p) x
  rw [hl, Homotopy.extend_hom_eq _ _ hq hj,
    transferTriangulationCocycle_v P R e τ hτ w n hp hq rfl]
  simp only [Units.smul_def, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, map_zsmul, ModuleCat.hom_comp, LinearMap.comp_apply,
    Iso.inv_hom_id_apply, HomologicalComplex.extendMap_f _ _ hq]
  rw [transferTriangulation_f_chainsLof, radialThomCapFundamentalChain_def]
  simp only [map_smul]
  -- The chains of the total pair are written as those of `(total ⋙ CirclePair.forget).obj P`
  -- in the extended homotopy, and as those of `CirclePair.forget.obj (total.obj P)` in the lemma.
  erw [circleChains.extendXIso_hom_chainsFunctorπ_f_extendXIso_inv]
  congr 3
  -- The goal applies the maps of modules of `transferTriangulation_f_chainsLof` by
  -- `ModuleCat.Hom.hom`, the lemma by `ConcreteCategory.hom`.
  exact thomComparisonHomotopy_hom_map_totalCell P e σ R n _

end Simplicial

end CircleMFSet

end SymplecticGeometry

end
