/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChainsCarrier.Inl

/-!
# The chain $c_\sigma(x)$ on the faces of the base cell

Let `P` be a circle pair, `Y` a circle MF-set, `e` a section of the family of equivariant maps of
`Y` to $ES^1$ and `σ` an equivariant map over an index `i` to the ambient space of `P`. For a
stratum `t` of the base cell $\mathrm{cell}(i)$, write $i_t$ for the face index
`Y.base.faceIdx i t` and $\sigma_t$ for the restriction of `σ` to the face at `t`. This file
compares the chain `SymplecticGeometry.CircleMFSet.radialThomCapChain` of $\sigma_t$ with that of
`σ`, along two maps:

* the **face map of the bases** `SymplecticGeometry.CircleMFSet.cellFaceMap Y i t`,
  $\varphi_t : \mathrm{cell}(i_t) \to \mathrm{cell}(i)$, $q \mapsto n$, where `n` is the point of
  the face at `t` that the face identification of the bases `Y.base.faceIso i t` sends to `q`;
* the **face map of total cells** `SymplecticGeometry.CircleMFSet.totalCellFaceMap Y i t`,
  $\Phi_t : \mathrm{cell}(i_t) \times S^1 \to \mathrm{cell}(i) \times S^1$,
  $(q, a) \mapsto (n, a - \mathrm{faceShift}(n))$
  (`SymplecticGeometry.CircleMFSet.totalCellFaceMap_apply_mk`), the inverse of the face
  identification of total cells through which
  `SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt` reads `σ`
  (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt_map`).

The main result, `SymplecticGeometry.CircleMFSet.singularChainComplexMap_cellFacePairMap_radialThomCapChain`, is the naturality
$$(\varphi_t)_*\, c_{\sigma_t}(x) = c_\sigma\big((\Phi_t)_* x\big)$$
for singular chains `x` of the total cell of $i_t$. The proof follows the three factors of
$c_\sigma$. The face rotation `SymplecticGeometry.CircleMFSet.faceRotation Y i t` turns $\Phi_t$,
read in $\mathrm{cell} \times \mathbb C$ through the radial homotopy, into the radial homotopy of
$i_t$ (`SymplecticGeometry.CircleMFSet.totalCellRadialHomotopy_totalCellFaceMap`), so that the
chain homotopies of the two radial homotopies commute with $(\Phi_t)_*$ and the push-forward along
the face rotation (`TopPair.Homotopy.singularChainComplexMap_hom_comm`). The face rotation lies
over $\varphi_t$, and pulls the cocycle $K_\sigma^*\tau$ back to $K_{\sigma_t}^*\tau$
(`SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_faceRotation`), so that the naturality
of the cap product and push-forward, `TopPair.absolutePushforwardCapChainMap_naturality`, moves
the face rotation through the cap product.

This is the step of the proof of [Pardon2016, Lemma 8.7.10] that identifies the component of the
chain of a generator on the chains of the total space, on its faces, with the chains of the faces.

## Main definitions

* `SymplecticGeometry.CircleMFSet.cellFaceMap`: the face map $\varphi_t$ of the bases.
* `SymplecticGeometry.CircleMFSet.totalCellFaceMap`: the face map $\Phi_t$ of total cells.

## Main results

* `SymplecticGeometry.CircleMFSet.singularChainComplexMap_cellFacePairMap_radialThomCapChain`: the naturality of
  `radialThomCapChain` along the face maps.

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

variable {Y : CircleMFSet.{0}}

/-! ### The face maps of the bases and of the total cells -/

variable (Y) in
/-- **The face map of the bases** at a stratum `t` of the base cell of an index `i`: the continuous
map $\varphi_t$ from the base cell of the face index `Y.base.faceIdx i t` to $\mathrm{cell}(i)$
sending `q` to the point of the face at `t` that the face identification of the bases
`Y.base.faceIso i t` sends to `q`. -/
def cellFaceMap (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    C(Y.base.cell (Y.base.faceIdx i t), Y.base.cell i) where
  toFun q := (inv (Y.base.faceIso i t) q).val
  continuous_toFun := continuous_subtypeVal.comp
    (ContinuousMap.ofClass (ConcreteCategory.hom (inv (Y.base.faceIso i t)))).continuous

variable (Y) in
@[simp]
theorem cellFaceMap_apply (i : Y.base.ι) (t : (Y.base.cell i).Idx)
    (q : Y.base.cell (Y.base.faceIdx i t)) :
    cellFaceMap Y i t q = (inv (Y.base.faceIso i t) q).val :=
  (rfl)

variable (Y) in
/-- **The face map of total cells** at a stratum `t` of the base cell of an index `i`: the
continuous map $\Phi_t$ from the total cell of the face index `Y.base.faceIdx i t` to the total
cell of `i` which is the inverse of the face identification of total cells at `(t, ⊤)`, followed
by the inclusion of the face. It sends `(q, a)` to `(n, a - faceShift i t n)`, where `n` is the
point of the face at `t` that `Y.base.faceIso i t` sends to `q` (`totalCellFaceMap_apply_mk`). -/
def totalCellFaceMap (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    C((Y.circleCell (Y.base.faceIdx i t)).total, (Y.circleCell i).total) where
  toFun x := (inv (Y.toMFSet.faceIso i ((t, ⊤) : (Y.base.cell i).Idx × PLCell.circle.Idx)) x).val
  continuous_toFun := continuous_subtypeVal.comp
    (ContinuousMap.ofClass (ConcreteCategory.hom (inv (Y.toMFSet.faceIso i
      ((t, ⊤) : (Y.base.cell i).Idx × PLCell.circle.Idx))))).continuous

variable (Y) in
theorem totalCellFaceMap_apply (i : Y.base.ι) (t : (Y.base.cell i).Idx)
    (x : (Y.circleCell (Y.base.faceIdx i t)).total) :
    totalCellFaceMap Y i t x =
      (inv (Y.toMFSet.faceIso i ((t, ⊤) : (Y.base.cell i).Idx × PLCell.circle.Idx)) x).val :=
  (rfl)

variable (Y) in
/-- The face map of total cells sends `(q, a)` to `(n, a - faceShift i t n)`, where `n` is the
point of the face at `t` that `Y.base.faceIso i t` sends to `q`. -/
theorem totalCellFaceMap_apply_mk (i : Y.base.ι) (t : (Y.base.cell i).Idx)
    (q : Y.base.cell (Y.base.faceIdx i t)) (a : AddCircle (1 : ℝ)) :
    totalCellFaceMap Y i t ((q, a) : (Y.circleCell (Y.base.faceIdx i t)).total) =
      ((cellFaceMap Y i t q,
        HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) a
          (Y.faceShift i t (inv (Y.base.faceIso i t) q))) : (Y.circleCell i).total) := by
  rw [totalCellFaceMap_apply, cellFaceMap_apply]
  refine Prod.ext ?_ ?_
  · rw [toMFSet_faceIso, MFSet.inv_circleShearFaceIso_apply_fst]
  · rw [toMFSet_faceIso, MFSet.inv_circleShearFaceIso_apply_snd]
    congr 2
    exact Subtype.ext (MFSet.inv_circleShearFaceIso_apply_fst _ _ _)

/-- The map of the restriction of an equivariant map `σ` to the face at `t` is the map of `σ`
after the face map of total cells. -/
theorem EquivariantCellMap.faceAt_map {X : Type} [TopologicalSpace X] [MulAction Circle X]
    {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) (t : (Y.base.cell i).Idx) :
    (σ.faceAt t).map = σ.map.comp (totalCellFaceMap Y i t) :=
  ContinuousMap.ext fun x ↦ EquivariantCellMap.faceAt_map_apply σ t x

variable (Y) in
/-- **The face map of total cells and the radial homotopies.** The radial homotopy of `i` after
the face map of total cells at `t` is the radial homotopy of the face index followed by the face
rotation at `t`: both send `(s, (q, a))` to `(n, s * (a - faceShift i t n).toCircle)`. -/
theorem totalCellRadialHomotopy_totalCellFaceMap (i : Y.base.ι) (t : (Y.base.cell i).Idx)
    (p : unitInterval × (Y.circleCell (Y.base.faceIdx i t)).total) :
    totalCellRadialHomotopy Y i (p.1, totalCellFaceMap Y i t p.2) =
      faceRotation Y i t (totalCellRadialHomotopy Y (Y.base.faceIdx i t) p) := by
  obtain ⟨s, q, a⟩ := p
  rw [totalCellFaceMap_apply_mk, totalCellRadialHomotopy_apply, totalCellRadialHomotopy_apply,
    faceRotation_apply, cellFaceMap_apply]
  refine Prod.ext rfl ?_
  dsimp only
  rw [sub_eq_neg_add, AddCircle.toCircle_add, Circle.coe_mul]
  ring

/-! ### The face maps as maps of pairs -/

variable (Y) in
/-- The face map of the bases $\varphi_t$, as a map of pairs with empty subspaces. -/
def cellFacePairMap (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell (Y.base.faceIdx i t)))) ⟶
      TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i))) :=
  TopPair.ofSubsetMap (TopCat.ofHom (cellFaceMap Y i t)) (Set.mapsTo_empty _ _)

variable (Y) in
/-- On ambient spaces, `cellFacePairMap` is the face map of the bases. -/
theorem cellFacePairMap_fst (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    TopPair.Hom.fst (cellFacePairMap Y i t) = TopCat.ofHom (cellFaceMap Y i t) :=
  TopPair.ofSubsetMap_fst _ _

variable (Y) in
/-- The face map of total cells $\Phi_t$, as a map of pairs with empty subspaces. -/
private def totalCellFacePairMap (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell (Y.base.faceIdx i t)).total)) ⟶
      TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total)) :=
  TopPair.ofSubsetMap (TopCat.ofHom (totalCellFaceMap Y i t)) (Set.mapsTo_empty _ _)

variable (Y) in
/-- The face rotation at `t`, as a map of pairs with empty subspaces. -/
private def faceRotationPairMap (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell (Y.base.faceIdx i t) × ℂ))) ⟶
      TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i × ℂ))) :=
  TopPair.ofSubsetMap (TopCat.ofHom (faceRotation Y i t)) (Set.mapsTo_empty _ _)

/-! ### The naturality of `radialThomCapChain` along the face maps -/

variable (P : CirclePair.{0})
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section) {i : Y.base.ι}
  (σ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj i) (R : Type) [CommRing R]

/-- **The chain $c_\sigma(x)$ on a face of the base cell.** For a stratum `t` of the base cell of
`i`, the chain `radialThomCapChain` of the restriction $\sigma_t$ of `σ` to the face at `t`,
followed by the push-forward along the face map of the bases $\varphi_t$ (`cellFaceMap`), is the
push-forward along the face map of total cells $\Phi_t$ (`totalCellFaceMap`) followed by the chain
`radialThomCapChain` of `σ`: $(\varphi_t)_* c_{\sigma_t}(x) = c_\sigma((\Phi_t)_* x)$. -/
theorem singularChainComplexMap_cellFacePairMap_radialThomCapChain (t : (Y.base.cell i).Idx)
    (m : ℕ)
    (x : ((singularChains R).obj (TopCat.of (Y.circleCell (Y.base.faceIdx i t)).total)).X
      (m + 1)) :
    (TopPair.singularChainComplexMap (cellFacePairMap Y i t) (ModuleCat.of R R)).f m
        (radialThomCapChain P e ((Y.equivariantFamily (CirclePair.forget.obj P).fst).res i t σ)
          R m x) =
      radialThomCapChain P e σ R m
        (((singularChains R).map (TopCat.ofHom (totalCellFaceMap Y i t))).f (m + 1) x) := by
  -- The face rotation pulls the cocycle of `σ` back to that of its restriction.
  have hK : faceRotationPairMap Y i t ≫ lineBundleModelPairMap P e σ =
      lineBundleModelPairMap P e ((Y.equivariantFamily (CirclePair.forget.obj P).fst).res i t σ) := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, lineBundleModelPairMap_fst, lineBundleModelPairMap_fst,
      faceRotationPairMap, TopPair.ofSubsetMap_fst]
    exact TopCat.hom_ext (lineBundleModelMap_comp_faceRotation P e σ t)
  have hcoch : (SSet.chainComplexMap (TopCat.toSSet.map
        (TopPair.Hom.fst (faceRotationPairMap Y i t))) (ModuleCat.of R R)).f _ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map
          (TopPair.Hom.fst (lineBundleModelPairMap P e σ))) (ModuleCat.of R R)).f _ ≫
          thomCochain R P =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleModelPairMap P e
        ((Y.equivariantFamily (CirclePair.forget.obj P).fst).res i t σ)))) (ModuleCat.of R R)).f _ ≫
        thomCochain R P := by
    rw [← Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp,
      ← Functor.map_comp, ← TopPair.Hom.fst_comp, hK]
  -- The face rotation lies over the face map of the bases.
  have hf : faceRotationPairMap Y i t ≫ cellFstPairMap Y i =
      cellFstPairMap Y (Y.base.faceIdx i t) ≫ cellFacePairMap Y i t := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, faceRotationPairMap, TopPair.ofSubsetMap_fst,
      cellFstPairMap_fst, cellFstPairMap_fst, cellFacePairMap_fst]
    ext x
    rw [TopCat.comp_app, TopCat.comp_app, TopCat.ofHom_apply, TopCat.ofHom_apply,
      TopCat.ofHom_apply, TopCat.ofHom_apply, faceRotation_apply]
    rfl
  have hnat := TopPair.absolutePushforwardCapChainMap_naturality (cellFstPairMap Y i)
    (ModuleCat.of R R) _ (faceRotationPairMap Y i t) (cellFstPairMap Y (Y.base.faceIdx i t))
    (cellFacePairMap Y i t) hf
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleModelPairMap P e σ)))
      (ModuleCat.of R R)).f _ ≫ thomCochain R P)
    (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P))
  simp only [hcoch] at hnat
  -- The face map of total cells and the face rotation intertwine the radial homotopies.
  have huv : TopPair.Hom.fst (totalCellFacePairMap Y i t) ▷ TopCat.I ≫
      (totalCellRadialPairHomotopy Y i).fst.h =
        (totalCellRadialPairHomotopy Y (Y.base.faceIdx i t)).fst.h ≫
          TopPair.Hom.fst (faceRotationPairMap Y i t) := by
    ext p
    rw [TopCat.comp_app, TopCat.comp_app, TopCat.Homotopy.h_hom_apply,
      TopCat.Homotopy.h_hom_apply, TopCat.whiskerRight_apply, totalCellRadialPairHomotopy_fst_apply,
      totalCellRadialPairHomotopy_fst_apply, totalCellFacePairMap, faceRotationPairMap,
      TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopCat.ofHom_apply, TopCat.ofHom_apply]
    exact totalCellRadialHomotopy_totalCellFaceMap Y i t (TopCat.I.homeomorph p.2, p.1)
  have hcomm := TopPair.Homotopy.singularChainComplexMap_hom_comm
    (totalCellRadialPairHomotopy Y (Y.base.faceIdx i t)) (totalCellRadialPairHomotopy Y i) huv
    (ModuleCat.of R R) (m + 1) (m + 2)
  have hx : ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total))).singularChainComplexπ
      (ModuleCat.of R R)).f (m + 1)
        (((singularChains R).map (TopCat.ofHom (totalCellFaceMap Y i t))).f (m + 1) x) =
      (TopPair.singularChainComplexMap (totalCellFacePairMap Y i t) (ModuleCat.of R R)).f (m + 1)
        (((TopPair.ofSubset
          (∅ : Set (TopCat.of (Y.circleCell (Y.base.faceIdx i t)).total))).singularChainComplexπ
            (ModuleCat.of R R)).f (m + 1) x) := by
    have hΦ : TopCat.ofHom (totalCellFaceMap Y i t) =
        TopPair.Hom.fst (totalCellFacePairMap Y i t) :=
      (TopPair.ofSubsetMap_fst _ _).symm
    have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (TopPair.singularChainComplexπ_pair_naturality (totalCellFacePairMap Y i t)
        (ModuleCat.of R R)) (m + 1)) x
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at h
    rw [hΦ]
    exact h
  have h2 : (ComplexShape.embeddingDownAdd (finrank ℝ (ULift.{0} ℂ))).f m = m + 2 := by simp
  rw [radialThomCapChain_apply, radialThomCapChain_apply, hx,
    ← ConcreteCategory.comp_apply _ (((totalCellRadialPairHomotopy Y i).singularChainComplexMap
      (ModuleCat.of R R)).hom (m + 1) (m + 2)), hcomm, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply
      ((TopPair.singularChainComplexMap (faceRotationPairMap Y i t) (ModuleCat.of R R)).f (m + 2)),
    ← HomologicalComplex.comp_f, hnat, HomologicalComplex.comp_f, extendMap_f _ _ h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]

end CircleMFSet

end SymplecticGeometry

end
