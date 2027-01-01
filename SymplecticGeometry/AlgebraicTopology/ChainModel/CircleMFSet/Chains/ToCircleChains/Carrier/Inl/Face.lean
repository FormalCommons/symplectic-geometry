/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChains.Carrier.Inl.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Singular

/-!
# The chain $c_\sigma(x)$ on the faces of the base cell

Let `P` be a circle pair, `Y` a circle MF-set, `e` a section of the family of equivariant maps of
`Y` to $ES^1$ and `σ` an equivariant map over an index `i` to the ambient space of `P`. For a
stratum `t` of the base cell $\mathrm{cell}(i)$, write $i_t$ for the face index
`Y.base.faceIdx i t` and $\sigma_t$ for the restriction of `σ` to the face at `t`. This file
compares the chain `SymplecticGeometry.CircleMFSet.radialThomCapChain` of $\sigma_t$ with that of
`σ`, along two face maps `SymplecticGeometry.MFSet.cellFaceMap`:

* the face map of the bases `Y.base.cellFaceMap i t`,
  $\varphi_t : \mathrm{cell}(i_t) \to \mathrm{cell}(i)$, $q \mapsto n$, where `n` is the point of
  the face at `t` that the face identification of the bases `Y.base.faceIso i t` sends to `q`;
* the face map of total cells `Y.toMFSet.cellFaceMap i (t, ⊤)`,
  $\Phi_t : \mathrm{cell}(i_t) \times S^1 \to \mathrm{cell}(i) \times S^1$,
  $(q, a) \mapsto (n, a - \mathrm{faceShift}(n))$
  (`SymplecticGeometry.CircleMFSet.toMFSet_cellFaceMap_apply_mk`), through which
  `SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt` reads `σ`
  (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt_map`).

The main result,
`SymplecticGeometry.CircleMFSet.singularChainComplexMap_cellFacePairMap_radialThomCapChain`, is
the naturality
$$(\varphi_t)_*\, c_{\sigma_t}(x) = c_\sigma\big((\Phi_t)_* x\big)$$
for singular chains `x` of the total cell of $i_t$. The proof follows the three factors of
$c_\sigma$. The radial homotopy of `i` after $\Phi_t$ is the radial homotopy of $i_t$ followed
by the face rotation `SymplecticGeometry.CircleMFSet.faceRotation Y i t`
(`SymplecticGeometry.CircleMFSet.totalCellRadialHomotopy_toMFSet_cellFaceMap`), so that the
chain homotopies of the two radial homotopies commute with $(\Phi_t)_*$ and the push-forward along
the face rotation (`TopPair.Homotopy.singularChainComplexMap_hom_comm`). The face rotation lies
over $\varphi_t$, and pulls the cocycle $K_\sigma^*\tau$ back to $K_{\sigma_t}^*\tau$
(`SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_faceRotation`), so that the naturality
of the cap product and push-forward, `TopPair.absolutePushforwardCapChainMap_naturality`, moves
the face rotation through the cap product.

For the standard simplicial circle MF-set `simplicial hE`, a generator `g` of degree `n + 1` with
index a singular simplex `f` and a vertex `i` of $\Delta^{n+1}$, the face map of the bases at the
face opposite to `i`, read on the simplex of `f ∘ dⁱ`, is the inclusion
`dⁱ = PLCell.simplexFacetIncl i`
(`SymplecticGeometry.MFSet.singular_cellFaceMap_comp_eqToHom_simplexFacet`). So the naturality
gives the face relation of the chains
`SymplecticGeometry.CircleMFSet.radialThomCapFundamentalChain`,
$(d^i)_* c_{g \circ d^i} = c_g\big((\Phi_i)_* x_{f \circ d^i}\big)$ for the fundamental chain
$x_{f \circ d^i}$ of the total cell of `f ∘ dⁱ`
(`CircleMFSet.singularChainComplexMap_simplexFacetIncl_radialThomCapFundamentalChain`).

This is the step of the proof of [Pardon2016, Lemma 8.7.10] that identifies the component of the
chain of a generator on the chains of the total space, on its faces, with the chains of the faces.

## Main definitions

* `SymplecticGeometry.CircleMFSet.cellFacePairMap`: the face map $\varphi_t$ of the bases, as a
  map of pairs with empty subspaces.

## Main results

* `SymplecticGeometry.CircleMFSet.singularChainComplexMap_cellFacePairMap_radialThomCapChain`:
  the naturality of `radialThomCapChain` along the face maps.
* `CircleMFSet.singularChainComplexMap_simplexFacetIncl_radialThomCapFundamentalChain`:
  the face relation of `radialThomCapFundamentalChain` for a generator of `simplicial hE`.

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

variable (Y) in
/-- **The face map of total cells and the radial homotopies.** The radial homotopy of `i` after
the face map of total cells at `(t, ⊤)` is the radial homotopy of the face index followed by the
face rotation at `t`: both send `(s, (q, a))` to `(n, s * (a - faceShift i t n).toCircle)`. -/
theorem totalCellRadialHomotopy_toMFSet_cellFaceMap (i : Y.base.ι) (t : (Y.base.cell i).Idx)
    (p : unitInterval × (Y.circleCell (Y.base.faceIdx i t)).total) :
    totalCellRadialHomotopy Y i
        (p.1, Y.toMFSet.cellFaceMap i ((t, ⊤) : (Y.base.cell i).Idx × PLCell.circle.Idx) p.2) =
      faceRotation Y i t (totalCellRadialHomotopy Y (Y.base.faceIdx i t) p) := by
  obtain ⟨s, q, a⟩ := p
  rw [toMFSet_cellFaceMap_apply_mk, totalCellRadialHomotopy_apply, totalCellRadialHomotopy_apply,
    faceRotation_apply]
  refine Prod.ext (MFSet.cellFaceMap_apply Y.base i t q).symm ?_
  dsimp only
  rw [sub_eq_neg_add, AddCircle.toCircle_add, Circle.coe_mul]
  ring

/-! ### The face maps as maps of pairs -/

variable (Y) in
/-- The face map of the bases $\varphi_t$, as a map of pairs with empty subspaces. -/
def cellFacePairMap (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell (Y.base.faceIdx i t)))) ⟶
      TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i))) :=
  TopPair.ofSubsetMap (TopCat.ofHom (Y.base.cellFaceMap i t)) (Set.mapsTo_empty _ _)

variable (Y) in
/-- On ambient spaces, `cellFacePairMap` is the face map of the bases. -/
theorem cellFacePairMap_fst (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    TopPair.Hom.fst (cellFacePairMap Y i t) = TopCat.ofHom (Y.base.cellFaceMap i t) :=
  TopPair.ofSubsetMap_fst _ _

variable (Y) in
/-- The face map of total cells $\Phi_t$, as a map of pairs with empty subspaces. -/
private def totalCellFacePairMap (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell (Y.base.faceIdx i t)).total)) ⟶
      TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total)) :=
  TopPair.ofSubsetMap
    (TopCat.ofHom (Y.toMFSet.cellFaceMap i ((t, ⊤) : (Y.base.cell i).Idx × PLCell.circle.Idx)))
    (Set.mapsTo_empty _ _)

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
followed by the push-forward along the face map of the bases $\varphi_t$
(`Y.base.cellFaceMap i t`), is the push-forward along the face map of total cells $\Phi_t$
(`Y.toMFSet.cellFaceMap i (t, ⊤)`) followed by the chain
`radialThomCapChain` of `σ`: $(\varphi_t)_* c_{\sigma_t}(x) = c_\sigma((\Phi_t)_* x)$. -/
theorem singularChainComplexMap_cellFacePairMap_radialThomCapChain (t : (Y.base.cell i).Idx)
    (m : ℕ)
    (x : ((singularChains R).obj (TopCat.of (Y.circleCell (Y.base.faceIdx i t)).total)).X
      (m + 1)) :
    (TopPair.singularChainComplexMap (cellFacePairMap Y i t) (ModuleCat.of R R)).f m
        (radialThomCapChain P e ((Y.equivariantFamily (CirclePair.forget.obj P).fst).res i t σ)
          R m x) =
      radialThomCapChain P e σ R m
        (((singularChains R).map (TopCat.ofHom
          (Y.toMFSet.cellFaceMap i ((t, ⊤) : (Y.base.cell i).Idx × PLCell.circle.Idx)))).f (m + 1)
          x) := by
  -- The face rotation pulls the cocycle of `σ` back to that of its restriction.
  have hK : faceRotationPairMap Y i t ≫ lineBundleModelPairMap P e σ =
      lineBundleModelPairMap P e
        ((Y.equivariantFamily (CirclePair.forget.obj P).fst).res i t σ) := by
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
        ((Y.equivariantFamily (CirclePair.forget.obj P).fst).res i t σ))))
          (ModuleCat.of R R)).f _ ≫ thomCochain R P := by
    rw [← Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp,
      ← Functor.map_comp, ← TopPair.Hom.fst_comp, hK]
  -- The face rotation lies over the face map of the bases.
  have hf : faceRotationPairMap Y i t ≫ TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ =
      TopPair.ofSubsetEmptyFst (Y.base.cell (Y.base.faceIdx i t)) ℂ ≫
        cellFacePairMap Y i t := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, faceRotationPairMap, TopPair.ofSubsetMap_fst,
      TopPair.ofSubsetEmptyFst_fst, TopPair.ofSubsetEmptyFst_fst, cellFacePairMap_fst]
    ext x
    rw [TopCat.comp_app, TopCat.comp_app, TopCat.ofHom_apply, TopCat.ofHom_apply,
      TopCat.ofHom_apply, TopCat.ofHom_apply, faceRotation_apply]
    rw [ContinuousMap.fst_apply, ContinuousMap.fst_apply]
  have hnat := TopPair.absolutePushforwardCapChainMap_naturality
    (TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ) (ModuleCat.of R R) _ (faceRotationPairMap Y i t)
    (TopPair.ofSubsetEmptyFst (Y.base.cell (Y.base.faceIdx i t)) ℂ)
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
    exact totalCellRadialHomotopy_toMFSet_cellFaceMap Y i t (TopCat.I.homeomorph p.2, p.1)
  have hcomm := TopPair.Homotopy.singularChainComplexMap_hom_comm
    (totalCellRadialPairHomotopy Y (Y.base.faceIdx i t)) (totalCellRadialPairHomotopy Y i) huv
    (ModuleCat.of R R) (m + 1) (m + 2)
  have hx : ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.circleCell i).total))
      ).singularChainComplexπ (ModuleCat.of R R)).f (m + 1)
        (((singularChains R).map (TopCat.ofHom
          (Y.toMFSet.cellFaceMap i ((t, ⊤) : (Y.base.cell i).Idx × PLCell.circle.Idx)))).f (m + 1)
          x) =
      (TopPair.singularChainComplexMap (totalCellFacePairMap Y i t) (ModuleCat.of R R)).f (m + 1)
        (((TopPair.ofSubset
          (∅ : Set (TopCat.of (Y.circleCell (Y.base.faceIdx i t)).total))).singularChainComplexπ
            (ModuleCat.of R R)).f (m + 1) x) := by
    have hΦ : TopCat.ofHom
        (Y.toMFSet.cellFaceMap i ((t, ⊤) : (Y.base.cell i).Idx × PLCell.circle.Idx)) =
        TopPair.Hom.fst (totalCellFacePairMap Y i t) :=
      (TopPair.ofSubsetMap_fst _ _).symm
    have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (TopPair.singularChainComplexπ_pair_naturality (totalCellFacePairMap Y i t)
        (ModuleCat.of R R)) (m + 1)) x
    simp only [HomologicalComplex.comp_f] at h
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


/-- The naturality of `radialThomCapChain` along the face maps, with the face index written as
an index `j` equal to it: the restriction of `σ` is cast along the equality, and the face maps
are composed with the identifications of the cells of `j` and of the face index. -/
private theorem singularChainComplexMap_radialThomCapChain_cast (t : (Y.base.cell i).Idx)
    {j : Y.base.ι} (h : Y.base.faceIdx i t = j) (m : ℕ)
    (x : ((singularChains R).obj (TopCat.of (Y.circleCell j).total)).X (m + 1)) :
    (TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (Y.base.cell j))))
          (B' := (∅ : Set (TopCat.of (Y.base.cell i))))
          (TopCat.ofHom ((Y.base.cellFaceMap i t).comp (ContinuousMap.ofClass
            (ConcreteCategory.hom (eqToHom (congrArg Y.base.cell h.symm))))))
          (Set.mapsTo_empty _ _)) (ModuleCat.of R R)).f m
        (radialThomCapChain P e (_root_.cast
          (congrArg (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj h)
          ((Y.equivariantFamily (CirclePair.forget.obj P).fst).res i t σ)) R m x) =
      radialThomCapChain P e σ R m
        (((singularChains R).map (TopCat.ofHom (X := TopCat.of (Y.circleCell j).total)
          ((Y.toMFSet.cellFaceMap i ((t, ⊤) : (Y.base.cell i).Idx × PLCell.circle.Idx)).comp
            ((ContinuousMap.ofClass
              (ConcreteCategory.hom (eqToHom (congrArg Y.base.cell h.symm)))).prodMap
              (ContinuousMap.id (AddCircle (1 : ℝ))))))).f (m + 1) x) := by
  subst h
  have hid : ContinuousMap.ofClass
      (ConcreteCategory.hom (𝟙 (Y.base.cell (Y.base.faceIdx i t)))) = ContinuousMap.id _ :=
    ContinuousMap.ext fun x ↦ ConcreteCategory.id_apply x
  have hprod : (ContinuousMap.id (Y.base.cell (Y.base.faceIdx i t))).prodMap
      (ContinuousMap.id (AddCircle (1 : ℝ))) = ContinuousMap.id _ :=
    ContinuousMap.ext fun _ ↦ rfl
  simp only [cast_eq, eqToHom_refl, hid, hprod, ContinuousMap.comp_id]
  exact singularChainComplexMap_cellFacePairMap_radialThomCapChain P e σ R t m x

section Simplicial

/-! ### On a face of a generator of the standard simplicial circle MF-set -/

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E}

/-- **The chain $c_g$ on a face of a generator.** For the standard simplicial circle MF-set
`simplicial hE`, let `g` be a generator of degree `n + 1`, with index a singular simplex `f` of
`E/S¹` and an equivariant map `σ` over it, and `i` a vertex of $\Delta^{n+1}$, with face
generator `g ∘ dⁱ`: the index `f ∘ dⁱ` and the restriction of `σ` to the face opposite to `i`,
cast along `MFSet.singular_faceIdx_simplexFacet`. The push-forward along `dⁱ` of the chain
`radialThomCapFundamentalChain` of `g ∘ dⁱ` is `radialThomCapChain P e σ R n` (the one of `g`)
applied to the push-forward of the fundamental chain `totalFundamentalChain τ hτ R w (f ∘ dⁱ)`
along the face map of total cells `MFSet.cellFaceMap` of `(simplicial hE).toMFSet` at
`(PLCell.simplexFacet i, ⊤)`, read on the total cell of `f ∘ dⁱ`. -/
theorem singularChainComplexMap_simplexFacetIncl_radialThomCapFundamentalChain
    (P : CirclePair.{0}) (R : Type) [CommRing R]
    (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
    (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
    (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (f : C(PLCell.simplex.{0} (n + 1), MulAction.orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj
      ⟨⟨n + 1⟩, f⟩) (i : Fin (n + 2)) :
    (TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (PLCell.simplex.{0} n))))
          (B' := (∅ : Set (TopCat.of (PLCell.simplex.{0} (n + 1)))))
          (TopCat.ofHom (PLCell.simplexFacetIncl i)) (Set.mapsTo_empty _ _))
        (ModuleCat.of R R)).f n
        (radialThomCapFundamentalChain P R e τ hτ w (f.comp (PLCell.simplexFacetIncl i))
          (_root_.cast
            (congrArg ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj
              (MFSet.singular_faceIdx_simplexFacet f i))
            (((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).res
              ⟨⟨n + 1⟩, f⟩ (PLCell.simplexFacet i) σ))) =
      radialThomCapChain P e σ R n
        (((singularChains R).map (TopCat.ofHom
          (X := TopCat.of
            ((simplicial hE).circleCell ⟨⟨n⟩, f.comp (PLCell.simplexFacetIncl i)⟩).total)
          (((simplicial hE).toMFSet.cellFaceMap ⟨⟨n + 1⟩, f⟩
            ((PLCell.simplexFacet i, ⊤) :
              ((simplicial hE).base.cell ⟨⟨n + 1⟩, f⟩).Idx × PLCell.circle.Idx)).comp
            ((ContinuousMap.ofClass (ConcreteCategory.hom (eqToHom
              (congrArg (simplicial hE).base.cell
                (MFSet.singular_faceIdx_simplexFacet f i).symm)))).prodMap
                  (ContinuousMap.id (AddCircle (1 : ℝ))))))).f (n + 1)
          (totalFundamentalChain τ hτ R w (f.comp (PLCell.simplexFacetIncl i)))) := by
  have hpair : TopPair.ofSubsetMap (B := (∅ : Set (TopCat.of (PLCell.simplex.{0} n))))
      (B' := (∅ : Set (TopCat.of (PLCell.simplex.{0} (n + 1)))))
      (TopCat.ofHom (PLCell.simplexFacetIncl i)) (Set.mapsTo_empty _ _) =
      TopPair.ofSubsetMap (TopCat.ofHom (((simplicial hE).base.cellFaceMap ⟨⟨n + 1⟩, f⟩
        (PLCell.simplexFacet i)).comp (ContinuousMap.ofClass (ConcreteCategory.hom
          (eqToHom (congrArg (simplicial hE).base.cell
            (MFSet.singular_faceIdx_simplexFacet f i).symm)))))) (Set.mapsTo_empty _ _) :=
    -- `(simplicial hE).base` is `MFSet.singular (E ⧸ Circle)` by definition (`simplicial_base`).
    congrArg (fun g => TopPair.ofSubsetMap (TopCat.ofHom g) (Set.mapsTo_empty _ _))
      (MFSet.singular_cellFaceMap_comp_eqToHom_simplexFacet f i).symm
  rw [hpair, radialThomCapFundamentalChain_def]
  exact singularChainComplexMap_radialThomCapChain_cast P e σ R _
    (MFSet.singular_faceIdx_simplexFacet f i) n _

end Simplicial

end CircleMFSet

end SymplecticGeometry

end
