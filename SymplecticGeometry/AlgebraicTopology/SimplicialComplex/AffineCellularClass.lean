/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.ShortComplex.HomologicalComplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineSingularChain
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RelativeClass
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.AlternatingIncidence
public import TauCeti.Algebra.Homology.ComplexShape.Basic
public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import TauCeti.AlgebraicTopology.Cellular.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.AlternatingIncidence

/-!
# The class of the affine simplex of a cell in the cellular chain group

Let `K` be an abstract simplicial complex on a linearly ordered vertex type, with the CW structure
`AbstractSimplicialComplex.realizationCWComplex K` on its realization `|K|`, whose
`(n - 1)`-skeleton consists of the points with at most `n` nonzero barycentric coordinates. The
affine singular simplex `c.affineSingularSimplex` of an `n`-cell `c` takes values in the
`n`-skeleton `|K|ⁿ`, and its faces, the affine singular simplices of the faces of `c`, take
values in the `(n - 1)`-skeleton `|K|ⁿ⁻¹`. So it is a relative cycle of the skeletal pair
`TauCeti.skeletonPair _ n = (|K|ⁿ, |K|ⁿ⁻¹)`, and has a class in its singular homology
`Hₙ(|K|ⁿ, |K|ⁿ⁻¹; R)`, the cellular chain group `TauCeti.cellularChainGroup _ (ModuleCat.of R R) n`.
In degree `n + 1` the class is the relative class `SSetPair.relClass` of the simplex in the
singular simplicial-set pair of the skeletal pair
(`AbstractSimplicialComplex.RealizationCell.affineCellularClass_eq_relClass`).

The cellular differential sends the class of an `(n + 1)`-cell `c` to the alternating sum
`∑ j, (-1) ^ j • [c.face j]` of the classes of its faces
(`AbstractSimplicialComplex.RealizationCell.cellularDifferential_affineCellularClass`), for any
ring `R`. The cellular differential is the connecting morphism of the skeletal pair followed by
the map to the next skeletal pair, and the connecting morphism sends a relative class to the
class of the alternating sum of the faces of the simplex (`SSetPair.relClass_homologyδ`).

The class is natural: a simplicial map `f : K → L` that is strictly increasing on `c` sends the
affine simplex of `c` to the affine simplex of the image cell `c.map f _`
(`PreAbstractSimplicialComplex.SimplicialMap.realizationMap_affineSimplexMap`), so the cellular
map of `f` sends the class of `c` to the class of `c.map f _`
(`AbstractSimplicialComplex.RealizationCell.cellularChainGroupMap_affineCellularClass`). This is
the counterpart, for affine simplices, of Tau Ceti's
`TauCeti.cellularChainGroupMap_realization_cellularChainBasis` for the cellular basis vectors
given by characteristic maps; its proof is the naturality of relative classes,
`SSetPair.relClass_homologyMap`, in the form of `HomologicalComplex.liftCycles_comp_cyclesMap`.

The class of an `n`-cell is `tₙ` times its cellular basis vector, for a coefficient
`tₙ = SymplecticGeometry.affineCellularClassCoeff R n` that depends only on `n` and `R`
(`AbstractSimplicialComplex.RealizationCell.affineCellularClass_eq_smul_cellularChainBasis`).
The coefficient is computed on the standard `n`-simplex, whose only `n`-cell is the cell
`TauCeti.modelCell' n` of all its vertices, and the naturality above transports it along the
increasing vertex map `TauCeti.modelMap c` onto any cell `c`, next to Tau Ceti's
`TauCeti.cellularChainGroupMap_realization_cellularChainBasis` for the basis vectors. This
follows the way Tau Ceti defines `TauCeti.realizationFaceIncidence` and proves
`TauCeti.cellularIncidence_realization_face_eq_neg_one_pow_mul_realizationFaceIncidence`.

## Main definitions and results

* `AbstractSimplicialComplex.RealizationCell.skeletonAffineSingularSimplex`: the affine singular
  simplex of an `n`-cell, as a singular simplex of the `n`-skeleton.
* `AbstractSimplicialComplex.RealizationCell.affineCellularClass`: its class in the cellular chain
  group, the homology of the skeletal pair.
* `AbstractSimplicialComplex.RealizationCell.cellularDifferential_affineCellularClass`: its
  cellular differential is the alternating sum of the classes of the faces.
* `AbstractSimplicialComplex.RealizationCell.cellularChainGroupMap_affineCellularClass`: its
  naturality under simplicial maps increasing on the cell.
* `SymplecticGeometry.affineCellularClassCoeff`: the coefficient `tₙ`, the coordinate of the class
  of the cell of all vertices of the standard `n`-simplex.
* `AbstractSimplicialComplex.RealizationCell.affineCellularClass_eq_smul_cellularChainBasis`: the
  class of every `n`-cell of every complex is `tₙ` times its cellular basis vector.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1, the proof of
  Theorem 2.27, and §2.2, the proof of Theorem 2.35, where the simplices of a `Δ`-complex
  represent the cellular generators, and the cellular boundary formula.
-/

public section

noncomputable section

open CategoryTheory Convexity Set Topology Topology.RelCWComplex TauCeti
open scoped Simplicial

universe u

namespace AbstractSimplicialComplex.RealizationCell

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {n : ℕ}

/-- The closed simplex of an `n`-cell lies in the `n`-skeleton `skeletonLT _ (n + 1)` of the
realization: its points have at most `n + 1` nonzero barycentric coordinates. -/
theorem affineSimplexMap_mem_skeletonLT (c : RealizationCell K n)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    letI := realizationCWComplex K
    c.affineSimplexMap w ∈ skeletonLT (univ : Set (Realization K)) ((n + 1 : ℕ) : ℕ∞) := by
  let := realizationCWComplex K
  rw [← SetLike.mem_coe, skeletonLT_realizationCWComplex, mem_ofPred_eq,
    ENat.natCast_le_natCast]
  exact (Finset.card_le_card (c.support_affineSimplexMap_subset w)).trans c.property.le

/-- The affine singular simplex of an `n`-cell `c`, as a singular simplex of the `n`-skeleton
`skeletonObj _ (n + 1)` of the realization, the ambient space of the skeletal pair
`skeletonPair _ n`. -/
def skeletonAffineSingularSimplex (c : RealizationCell K n) :
    letI := realizationCWComplex K
    (TopCat.toSSet.obj (skeletonObj (univ : Set (Realization K)) (n + 1))) _⦋n⦌ :=
  letI := realizationCWComplex K
  ((skeletonObj (univ : Set (Realization K)) (n + 1)).toSSetObjEquiv _).symm
    (c.affineSimplexMap.codRestrict _ c.affineSimplexMap_mem_skeletonLT)

/-- The affine singular simplex of `c` in the `n`-skeleton is the singular simplex of the affine
map of `c` with its codomain restricted to the `n`-skeleton. -/
theorem skeletonAffineSingularSimplex_def (c : RealizationCell K n) :
    letI := realizationCWComplex K
    c.skeletonAffineSingularSimplex =
      ((skeletonObj (univ : Set (Realization K)) (n + 1)).toSSetObjEquiv _).symm
        (c.affineSimplexMap.codRestrict _ c.affineSimplexMap_mem_skeletonLT) :=
  (rfl)

/-- The inclusion of the `n`-skeleton into the realization sends the affine singular simplex of
an `n`-cell `c` in the skeleton to the affine singular simplex of `c`. Not `@[simp]`: `simp`
rewrites the coercion of the skeleton to a type in its left side (`SetLike.coe_sort_coe`). -/
theorem toSSet_map_subtypeVal_skeletonAffineSingularSimplex (c : RealizationCell K n) :
    letI := realizationCWComplex K
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
        (skeletonLT (univ : Set (Realization K)) ((n + 1 : ℕ) : ℕ∞) : Set (Realization K))))).app
        _ c.skeletonAffineSingularSimplex =
      c.affineSingularSimplex := by
  let := realizationCWComplex K
  rw [skeletonAffineSingularSimplex_def, TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm,
    affineSingularSimplex_def, ConcreteCategory.hom_ofHom]
  congr 1
  ext1 w
  rw [ContinuousMap.comp_apply, ContinuousMap.subtypeVal_apply,
    ContinuousMap.coe_codRestrict_apply]

/-- The `j`-th face of the affine singular simplex of an `(n + 1)`-cell `c` in the
`(n + 1)`-skeleton is the affine singular simplex of the face `c.face j` in the `n`-skeleton,
followed by the inclusion of the `n`-skeleton, the subspace of the skeletal pair
`skeletonPair _ (n + 1)`. -/
theorem δ_skeletonAffineSingularSimplex (c : RealizationCell K (n + 1)) (j : Fin (n + 2)) :
    letI := realizationCWComplex K
    (TopCat.toSSet.obj (skeletonObj (univ : Set (Realization K)) (n + 2))).δ j
        c.skeletonAffineSingularSimplex =
      (TopCat.toSSet.map (skeletonPair (univ : Set (Realization K)) (n + 1)).map).app _
        (c.face j).skeletonAffineSingularSimplex := by
  let := realizationCWComplex K
  rw [skeletonAffineSingularSimplex_def, skeletonAffineSingularSimplex_def]
  refine (TauCeti.TopCat.δ_toSSetObjEquiv_symm_eq _ j _ fun w ↦ ?_).trans
      (TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm _ _).symm
  apply Subtype.ext
  rw [ContinuousMap.coe_codRestrict_apply, ContinuousMap.comp_apply]
  -- The map of the skeletal pair is the inclusion of skeleta, which keeps the point of `|K|`.
  exact (c.affineSimplexMap_map_succAbove j w).trans
    (ContinuousMap.coe_codRestrict_apply _ _ (c.face j).affineSimplexMap_mem_skeletonLT w).symm

variable (R : Type u) [Ring R]

/-- The affine singular simplex of an `n`-cell `c`, read in the relative singular chains of the
skeletal pair `skeletonPair _ n`, is a cycle: in degree `0` every chain is, and in degree `n + 1`
its faces lie in the subspace `skeletonObj _ (n + 1)` of the pair. -/
theorem skeletonAffineSingularSimplex_cycle (c : RealizationCell K n) :
    letI := realizationCWComplex K
    ((TopCat.toSSet.obj (skeletonObj (univ : Set (Realization K)) (n + 1))).ιChainComplex
          (R := ModuleCat.of R R) c.skeletonAffineSingularSimplex ≫
        ((skeletonPair (univ : Set (Realization K)) n).singularChainComplexπ
          (ModuleCat.of R R)).f n) ≫
      ((skeletonPair (univ : Set (Realization K)) n).singularChainComplex
        (ModuleCat.of R R)).d n (n - 1) = 0 := by
  let := realizationCWComplex K
  cases n with
  | zero =>
    have h : ¬ (ComplexShape.down ℕ).Rel 0 (0 - 1) := by simp
    rw [HomologicalComplex.shape _ _ _ h, Limits.comp_zero]
  | succ n => exact SSetPair.relClass_cycle _ _ _ c.δ_skeletonAffineSingularSimplex

/-- The **class of the affine simplex of an `n`-cell** `c` in the cellular chain group
`Hₙ(|K|ⁿ, |K|ⁿ⁻¹; R)`, the singular homology of the skeletal pair `skeletonPair _ n` with
coefficients in `R`: the homology class of the relative cycle that the affine singular simplex of
`c` defines. -/
def affineCellularClass (c : RealizationCell K n) :
    letI := realizationCWComplex K
    (cellularChainGroup (univ : Set (Realization K)) (ModuleCat.of R R) n : ModuleCat R) :=
  letI := realizationCWComplex K
  ModuleCat.Hom.hom
  (((skeletonPair (univ : Set (Realization K)) n).singularChainComplex
      (ModuleCat.of R R)).liftCycles
      ((TopCat.toSSet.obj (skeletonObj (univ : Set (Realization K)) (n + 1))).ιChainComplex
          (R := ModuleCat.of R R) c.skeletonAffineSingularSimplex ≫
        ((skeletonPair (univ : Set (Realization K)) n).singularChainComplexπ
          (ModuleCat.of R R)).f n)
      (n - 1) (by cases n <;> simp [ChainComplex.next_nat_zero, ChainComplex.next_nat_succ])
        (c.skeletonAffineSingularSimplex_cycle R) ≫
    ((skeletonPair (univ : Set (Realization K)) n).singularChainComplex
      (ModuleCat.of R R)).homologyπ n) (1 : R)

/-- The class of the affine simplex of `c` is the homology class of the relative cycle that its
affine singular simplex in the `n`-skeleton defines, evaluated at `1 : R`. -/
theorem affineCellularClass_def (c : RealizationCell K n) :
    letI := realizationCWComplex K
    c.affineCellularClass R =
      ModuleCat.Hom.hom
      (((skeletonPair (univ : Set (Realization K)) n).singularChainComplex
          (ModuleCat.of R R)).liftCycles
        ((TopCat.toSSet.obj (skeletonObj (univ : Set (Realization K)) (n + 1))).ιChainComplex
            (R := ModuleCat.of R R) c.skeletonAffineSingularSimplex ≫
          ((skeletonPair (univ : Set (Realization K)) n).singularChainComplexπ
            (ModuleCat.of R R)).f n)
        (n - 1) (by cases n <;> simp [ChainComplex.next_nat_zero, ChainComplex.next_nat_succ])
        (c.skeletonAffineSingularSimplex_cycle R) ≫
      ((skeletonPair (univ : Set (Realization K)) n).singularChainComplex
        (ModuleCat.of R R)).homologyπ n) (1 : R) :=
  (rfl)

/-- In degree `n + 1`, the class of the affine simplex of a cell `c` is the relative class
`SSetPair.relClass`, evaluated at `1 : R`, of its affine singular simplex in the
`(n + 1)`-skeleton, whose faces are those of the faces of `c` in the `n`-skeleton. -/
theorem affineCellularClass_eq_relClass (c : RealizationCell K (n + 1)) :
    letI := realizationCWComplex K
    c.affineCellularClass R =
      ModuleCat.Hom.hom (SSetPair.relClass (ModuleCat.of R R)
        (Q := TopPair.toSSetPair.obj (skeletonPair (univ : Set (Realization K)) (n + 1)))
        c.skeletonAffineSingularSimplex (fun j ↦ (c.face j).skeletonAffineSingularSimplex)
        c.δ_skeletonAffineSingularSimplex) (1 : R) := by
  rw [affineCellularClass_def]
  -- The relative chains of the pair are written `TopPair.singularChainComplex` on the left and
  -- `SSetPair.chainComplex` on the right, and the degree below `n + 1` is `n + 1 - 1` on the left.
  erw [SSetPair.relClass_def]
  rfl

/-- **The cellular differential of the class of the affine simplex of a cell.** The cellular
differential `Hₙ₊₁(|K|ⁿ⁺¹, |K|ⁿ; R) ⟶ Hₙ(|K|ⁿ, |K|ⁿ⁻¹; R)` sends the class of the affine simplex
of an `(n + 1)`-cell `c` to the alternating sum `∑ j, (-1) ^ j • [c.face j]` of the classes of
the affine simplices of its faces. -/
theorem cellularDifferential_affineCellularClass (c : RealizationCell K (n + 1)) :
    letI := realizationCWComplex K
    cellularDifferential (univ : Set (Realization K)) (ModuleCat.of R R) n
        (c.affineCellularClass R) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • (c.face j).affineCellularClass R := by
  let := realizationCWComplex K
  have hn : (ComplexShape.down ℕ).next n = n - 1 := ChainComplex.next_nat n
  -- The connecting morphism of the pair `(|K|ⁿ⁺¹, |K|ⁿ)` sends the relative class of the simplex
  -- to the class of the alternating sum of its faces in `|K|ⁿ`.
  have hδ := SSetPair.relClass_homologyδ_assoc (ModuleCat.of R R)
    (Q := TopPair.toSSetPair.obj (skeletonPair (univ : Set (Realization K)) (n + 1)))
    c.skeletonAffineSingularSimplex (fun j ↦ (c.face j).skeletonAffineSingularSimplex)
    c.δ_skeletonAffineSingularSimplex _ rfl
    (skeletonPairπ (univ : Set (Realization K)) (ModuleCat.of R R) n)
  -- The class of a sum of relative cycles is the sum of their classes.
  have hsum : ((skeletonPair (univ : Set (Realization K)) n).singularChainComplex
        (ModuleCat.of R R)).liftCycles
      ((∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
          (TopPair.toSSetPair.obj (skeletonPair (univ : Set (Realization K)) n)).right.ιChainComplex
            (R := ModuleCat.of R R) (c.face j).skeletonAffineSingularSimplex) ≫
        ((skeletonPair (univ : Set (Realization K)) n).singularChainComplexπ
          (ModuleCat.of R R)).f n) (n - 1) hn
      (by
        rw [Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp]
        exact (congrArg _ ((c.face j).skeletonAffineSingularSimplex_cycle R)).trans
          (smul_zero _)) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        ((skeletonPair (univ : Set (Realization K)) n).singularChainComplex
          (ModuleCat.of R R)).liftCycles
        ((TopCat.toSSet.obj (skeletonObj (univ : Set (Realization K)) (n + 1))).ιChainComplex
            (R := ModuleCat.of R R) (c.face j).skeletonAffineSingularSimplex ≫
          ((skeletonPair (univ : Set (Realization K)) n).singularChainComplexπ
            (ModuleCat.of R R)).f n)
        (n - 1) hn ((c.face j).skeletonAffineSingularSimplex_cycle R) := by
    simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
    rw [HomologicalComplex.liftCycles_sum _ _ _ _ _ _ fun j ↦ by
      rw [Preadditive.zsmul_comp]
      exact (congrArg _ ((c.face j).skeletonAffineSingularSimplex_cycle R)).trans (smul_zero _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    -- The two sides differ only in writing the ambient space of the pair `(|K|ⁿ, |K|ⁿ⁻¹)`, as
    -- `(toSSetPair.obj _).right` and as `toSSet.obj _`, equal by `TopPair.toSSetPair_obj_right`.
    exact HomologicalComplex.liftCycles_zsmul _ _ _ _ _ _
      ((c.face j).skeletonAffineSingularSimplex_cycle R)
  rw [affineCellularClass_eq_relClass, cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ,
    ← ModuleCat.comp_apply]
  refine (congrArg (fun f ↦ ModuleCat.Hom.hom f (1 : R)) hδ).trans ?_
  simp only [affineCellularClass_def]
  rw [skeletonPairπ, TopPair.singularHomologyπ, SSetPair.homologyπ]
  -- The subspace `|K|ⁿ` of the pair `(|K|ⁿ⁺¹, |K|ⁿ)` is written `(toSSetPair.obj _).left` here,
  -- and the ambient space of the pair `(|K|ⁿ, |K|ⁿ⁻¹)` is written `(toSSetPair.obj _).right`.
  erw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap, hsum]
  simp [Preadditive.sum_comp]

section Naturality

variable {κ : Type u} [LinearOrder κ] {L : AbstractSimplicialComplex κ}

/-- The restriction to `n`-skeleta of the realization of a simplicial map `f` strictly increasing
on an `n`-cell `c` sends the affine singular simplex of `c` in the skeleton to that of the image
cell `c.map f _`. -/
theorem toSSet_map_skeletonMap_skeletonAffineSingularSimplex
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (c : RealizationCell K n) (hf : StrictMonoOn f (↑c.val.val : Set ι)) :
    letI := realizationCWComplex K
    letI := realizationCWComplex L
    (TopCat.toSSet.map (skeletonMap (univ : Set (Realization K)) (univ : Set (Realization L))
        f.isCellular_realizationMap (n + 1))).app _ c.skeletonAffineSingularSimplex =
      (c.map f hf.injOn).skeletonAffineSingularSimplex := by
  let := realizationCWComplex K
  let := realizationCWComplex L
  rw [skeletonAffineSingularSimplex_def, skeletonAffineSingularSimplex_def,
    TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm]
  congr 1
  ext1 w
  apply Subtype.ext
  rw [ContinuousMap.comp_apply, ContinuousMap.coe_codRestrict_apply,
    ← f.realizationMap_affineSimplexMap c hf w]
  refine (congrArg Subtype.val (skeletonMap_apply _ _ f.isCellular_realizationMap (n + 1)
    (c.affineSimplexMap.codRestrict _ c.affineSimplexMap_mem_skeletonLT w))).trans ?_
  -- The realization map restricted to the preimage of `univ` keeps the image point of `|L|`.
  exact congrArg f.realizationMap (ContinuousMap.coe_codRestrict_apply _ _ _ w)

/-- **Naturality of the class of the affine simplex of a cell.** For a simplicial map `f` strictly
increasing on an `n`-cell `c`, the cellular map of `f` sends the class of the affine simplex of
`c` to the class of the affine simplex of the image cell `c.map f _`. -/
theorem cellularChainGroupMap_affineCellularClass
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (c : RealizationCell K n) (hf : StrictMonoOn f (↑c.val.val : Set ι)) :
    letI := realizationCWComplex K
    letI := realizationCWComplex L
    cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L))
        f.isCellular_realizationMap (ModuleCat.of R R) n (c.affineCellularClass R) =
      (c.map f hf.injOn).affineCellularClass R := by
  let := realizationCWComplex K
  let := realizationCWComplex L
  rw [affineCellularClass_def, affineCellularClass_def, cellularChainGroupMap_def,
    ← ModuleCat.comp_apply, Category.assoc, TopPair.singularHomologyMap, SSetPair.homologyMap,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  have h : ((TopCat.toSSet.obj (skeletonObj (univ : Set (Realization K)) (n + 1))).ιChainComplex
          (R := ModuleCat.of R R) c.skeletonAffineSingularSimplex ≫
        ((skeletonPair (univ : Set (Realization K)) n).singularChainComplexπ
          (ModuleCat.of R R)).f n) ≫
      (SSetPair.chainComplexMap (TopPair.toSSetPair.map
        (skeletonPairMap _ _ f.isCellular_realizationMap n)) (ModuleCat.of R R)).f n =
      (TopCat.toSSet.obj (skeletonObj (univ : Set (Realization L)) (n + 1))).ιChainComplex
          (R := ModuleCat.of R R) (c.map f hf.injOn).skeletonAffineSingularSimplex ≫
        ((skeletonPair (univ : Set (Realization L)) n).singularChainComplexπ
          (ModuleCat.of R R)).f n := by
    have e := HomologicalComplex.congr_hom (TopPair.singularChainComplexπ_pair_naturality
      (skeletonPairMap _ _ f.isCellular_realizationMap n) (ModuleCat.of R R)) n
    rw [skeletonPairMap_fst] at e
    rw [← toSSet_map_skeletonMap_skeletonAffineSingularSimplex f c hf, ← SSet.ι_chainComplexMap_f]
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e.symm).trans (Category.assoc _ _ _).symm)
  simp only [h]

end Naturality

end AbstractSimplicialComplex.RealizationCell

namespace SymplecticGeometry

open AbstractSimplicialComplex

variable (R : Type u) [Ring R] (n : ℕ)

/-- The coefficient `tₙ` of the class of the affine simplex of an `n`-cell in its cellular basis
vector: the coordinate, in the cellular basis, of the class of the affine simplex of the cell of
all vertices of the standard `n`-simplex, the full complex on `ULift (Fin (n + 1))`. By
`AbstractSimplicialComplex.RealizationCell.affineCellularClass_eq_smul_cellularChainBasis`, the
class of the affine simplex of every `n`-cell of every complex is `tₙ` times its cellular basis
vector. -/
def affineCellularClassCoeff : R :=
  letI := realizationCWComplex (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1))))
  (cellularChainBasis
      (univ : Set (Realization (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))))) R n).repr
    ((modelCell' n).affineCellularClass R) ((realizationCellEquiv _ n).symm (modelCell' n))

/-- `tₙ` is the coordinate, in the cellular basis, of the class of the affine simplex of the cell
of all vertices of the standard `n`-simplex. -/
theorem affineCellularClassCoeff_def :
    letI := realizationCWComplex (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1))))
    affineCellularClassCoeff R n =
      (cellularChainBasis
        (univ : Set (Realization (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))))) R
          n).repr
        ((modelCell' n).affineCellularClass R) ((realizationCellEquiv _ n).symm (modelCell' n)) :=
  (rfl)

end SymplecticGeometry

namespace AbstractSimplicialComplex.RealizationCell

open SymplecticGeometry

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {n : ℕ}
  (R : Type u) [Ring R]

/-- The class of the affine simplex of the cell of all vertices of the standard `n`-simplex is
`tₙ` times its cellular basis vector: it is the only `n`-cell of the standard simplex. -/
private theorem affineCellularClass_modelCell' :
    letI := realizationCWComplex (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1))))
    (modelCell' n).affineCellularClass R =
      affineCellularClassCoeff R n • cellularChainBasis
        (univ : Set (Realization (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))))) R n
        ((realizationCellEquiv _ n).symm (modelCell' n)) := by
  let := realizationCWComplex (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1))))
  -- An `n`-cell of the standard `n`-simplex has all `n + 1` vertices.
  have : Subsingleton (RealizationCell (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1))))
      n) := ⟨fun d e ↦ Subtype.ext <| Subtype.ext <|
        (Finset.eq_univ_of_card _ (d.property.trans (by simp))).trans
          (Finset.eq_univ_of_card _ (e.property.trans (by simp))).symm⟩
  have := (realizationCellEquiv (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))) n)
    |>.subsingleton
  refine (cellularChainBasis _ R n).ext_elem fun i ↦ ?_
  obtain rfl := Subsingleton.elim i ((realizationCellEquiv _ n).symm (modelCell' n))
  rw [map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, affineCellularClassCoeff_def]

/-- **The class of the affine simplex of an `n`-cell is a fixed multiple of its cellular basis
vector.** For every `n`-cell `c` of every complex `K`, the class of the affine simplex of `c` in
the cellular chain group is `tₙ = affineCellularClassCoeff R n` times the cellular basis vector of
`c`, where `tₙ` depends only on `n` and `R`. -/
theorem affineCellularClass_eq_smul_cellularChainBasis (c : RealizationCell K n) :
    letI := realizationCWComplex K
    c.affineCellularClass R =
      affineCellularClassCoeff R n •
        cellularChainBasis (univ : Set (Realization K)) R n
          ((realizationCellEquiv K n).symm c) := by
  let := realizationCWComplex K
  -- Transport the computation on the standard simplex along the increasing vertex map onto `c`.
  have h := cellularChainGroupMap_affineCellularClass R (modelMap c) (modelCell' n)
    (strictMonoOn_modelMap c)
  have hb := cellularChainGroupMap_realization_cellularChainBasis R (modelMap c) (modelCell' n)
    (strictMonoOn_modelMap c)
  rw [modelCell_map] at h hb
  rw [← h, affineCellularClass_modelCell', map_smul, hb]

end AbstractSimplicialComplex.RealizationCell

end
