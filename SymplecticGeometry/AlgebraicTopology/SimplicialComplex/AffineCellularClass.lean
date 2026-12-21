/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineSingularChain
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RelativeClass
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.AlternatingIncidence
public import TauCeti.Algebra.Homology.ComplexShape.Basic
public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import TauCeti.AlgebraicTopology.Cellular.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.PairCellularChain
import SymplecticGeometry.Algebra.Homology.ShortComplex.HomologicalComplex
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.Topology.CWComplex.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.AlternatingIncidence
import TauCeti.AlgebraicTopology.Singular.ReducedRelative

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
This class is defined as the special case, for `|K|` and the family of all faces of `K`, of a
class `AbstractSimplicialComplex.RealizationCell.affineCellularClassOn` in any relative CW
structure on a subset of `|K|`, described below.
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
`SSetPair.relClass_homologyMap`, in the form of `HomologicalComplex.liftCycles_comp_cyclesMap`,
for any cellular map that sends one affine singular simplex to another
(`RealizationCell.cellularChainGroupMap_affineCellularClassOn_of_toSSet_map`).

The class of an `n`-cell is `sₙ⁻¹` times its cellular basis vector, for the unit
`sₙ = TauCeti.realizationChainScale R n` by which Tau Ceti rescales the cellular basis into
ordered simplicial chains. Equivalently, the isomorphism
`TauCeti.cellularChainRealizationLinearEquiv` sends the class of the affine simplex of `c` to the
ordered simplex `c` with coefficient `1`. These are the theorems
`affineCellularClass_eq_realizationChainScale_inv_smul` and
`cellularChainRealizationLinearEquiv_affineCellularClass` in the namespace
`AbstractSimplicialComplex.RealizationCell`.

The proof first shows that the class of an `n`-cell is `tₙ` times its cellular basis vector, for
a coefficient `tₙ` that depends only on `n` and `R`. This coefficient is computed on the
standard `n`-simplex, whose only `n`-cell is the cell
`TauCeti.modelCell' n` of all its vertices, and the naturality above transports it along the
increasing vertex map `TauCeti.modelMap c` onto any cell `c`, next to Tau Ceti's
`TauCeti.cellularChainGroupMap_realization_cellularChainBasis` for the basis vectors. This
follows the way Tau Ceti defines `TauCeti.realizationFaceIncidence` and proves
`TauCeti.cellularIncidence_realization_face_eq_neg_one_pow_mul_realizationFaceIncidence`.

In degree `0` the class of a `0`-cell is its cellular basis vector `TauCeti.cellularChainBasis`
(`AbstractSimplicialComplex.RealizationCell.affineCellularClass_eq_cellularChainBasis`): both are
the class of the vertex of the cell, since the affine simplex of a `0`-cell is the constant
simplex at its vertex, and the characteristic map of a `0`-cell sends the point of `D⁰` there
(`AbstractSimplicialComplex.RealizationCell.characteristicMap_zero`).
The proof goes through Tau Ceti's description of the basis vector by the characteristic map,
`TauCeti.cellularChainBasis_eq_singularHomologyMap_characteristicCellPairMap`, and of the
generator of `H₀(D⁰, ∅)` as the class of the point,
`TauCeti.singularHomologyDiskBoundaryPairIso_zero_inv`.

It then shows `tₙ sₙ = 1` by induction: in degree `0` both factors are `1`, and in degree
`n + 1` the coefficient on the face `0` of a cell `c` of the ordered boundary of the image of the
class of `c`, which is `tₙ₊₁ sₙ₊₁`, equals that of the image of the cellular differential of the
class, which is `tₙ sₙ`, since Tau Ceti's isomorphism carries the cellular differential to the
ordered boundary (`TauCeti.boundary_cellularChainRealizationLinearEquiv`).

The same class makes sense for any relative CW structure `(C, D)` on a subset of `|K|` in whose
`n`-skeleton the closed simplex of each `n`-cell of a family `M` lies
(`AbstractSimplicialComplex.RealizationCell.affineCellularClassOn`). Cellular maps that fix
every point carry these classes to each other
(`AbstractSimplicialComplex.RealizationCell.cellularChainGroupMap_affineCellularClassOn`), by the
same naturality lemma as for simplicial maps. Two
such maps carry the absolute computation to the polyhedra of `L ≤ M`: the inclusion of the
polyhedron of `M`, with its structure as a subcomplex, into `|K|`, and the identity of the
polyhedron of `M` from that structure to the one relative to the polyhedron of `L`
(`AbstractSimplicialComplex.realizationSubcomplexRelCWComplex`). With the compatibilities
`TauCeti.coe_cellularChainRealizationSubcomplexLinearEquiv` and
`TauCeti.cellularChainRealizationPairLinearEquiv_cellularChainGroupMap`, the class of the
affine simplex of an `n`-cell `c` of `M` goes to the class of `c` with coefficient `1` in the
relative ordered chains of `(M, L)`; the unit `sₙ` cancels as in the absolute case.

## Main definitions and results

* `AbstractSimplicialComplex.RealizationCell.affineSimplexMap_mem_skeletonLT`: the closed simplex
  of an `n`-cell lies in the `n`-skeleton, so the affine singular simplex of the cell in a
  subspace, `AbstractSimplicialComplex.RealizationCell.affineSingularSimplexOn`, is a singular
  simplex of the `n`-skeleton.
* `AbstractSimplicialComplex.RealizationCell.affineCellularClassOn`: the class of the affine
  simplex of a cell in the cellular chain group of a CW structure on a subset of `|K|`, natural
  under cellular maps that send one affine simplex to another
  (`RealizationCell.cellularChainGroupMap_affineCellularClassOn_of_toSSet_map`),
  in particular under cellular maps that fix points
  (`AbstractSimplicialComplex.RealizationCell.cellularChainGroupMap_affineCellularClassOn`).
* `AbstractSimplicialComplex.RealizationCell.affineCellularClass`: its special case for `|K|`, the
  class of the affine simplex in the cellular chain group, the homology of the skeletal pair.
* `AbstractSimplicialComplex.RealizationCell.cellularDifferential_affineCellularClass`: its
  cellular differential is the alternating sum of the classes of the faces.
* `AbstractSimplicialComplex.RealizationCell.cellularChainGroupMap_affineCellularClass`: its
  naturality under simplicial maps increasing on the cell.
* `AbstractSimplicialComplex.RealizationCell.affineCellularClass_eq_cellularChainBasis`: for a
  `0`-cell it is the cellular basis vector of the cell.
* `affineCellularClass_eq_realizationChainScale_inv_smul`, in the namespace
  `AbstractSimplicialComplex.RealizationCell`: the class of every `n`-cell is `sₙ⁻¹` times its
  cellular basis vector.
* `cellularChainRealizationLinearEquiv_affineCellularClass`, in the namespace
  `AbstractSimplicialComplex.RealizationCell`: in ordered simplicial chains the class of every
  `n`-cell is the cell with coefficient `1`.
* `cellularChainRealizationSubcomplexLinearEquiv_affineCellularClassOn` and
  `cellularChainRealizationPairLinearEquiv_affineCellularClassOn`, in the namespace
  `AbstractSimplicialComplex.RealizationCell`: in the cellular chains of the polyhedron of `M`,
  and in those of the polyhedron of `M` relative to that of `L`, the class of an `n`-cell `c` of
  `M` is the cell with coefficient `1` in ordered chains supported on `M`, respectively relative
  ordered chains of `(M, L)`;
  `cellularChainComplexRealizationPairIso_hom_f_affineCellularClassOn` says the same through
  `TauCeti.cellularChainComplexRealizationPairIso`.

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

variable (R : Type u) [Ring R]

/-! ### The class of the affine simplex of a cell in CW structures on subsets of `|K|` -/

section On

variable {C D : Set (Realization K)} [RelCWComplex C D] {M : PreAbstractSimplicialComplex ι}

/-- Let `(C, D)` be a relative CW complex in `|K|` in whose `k`-skeleton `skeletonLT C (k + 1)`
the closed simplex of every `k`-cell of `M` lies. Then the affine singular simplex of an `n`-cell
`c` of `M`, read in the relative singular chains of the skeletal pair `skeletonPair C n`, is a
cycle. -/
theorem affineSingularSimplexOn_skeletonLT_cycle_of_mem
    (hM : ∀ {k : ℕ} (d : RealizationCell K k), d.val.val ∈ M →
      ∀ w, d.affineSimplexMap w ∈ skeletonLT C ((k + 1 : ℕ) : ℕ∞))
    (c : RealizationCell K n) (hc : c.val.val ∈ M) :
    ((TopCat.toSSet.obj (skeletonObj C (n + 1))).ιChainComplex
          (R := ModuleCat.of R R) (c.affineSingularSimplexOn (hM c hc)) ≫
        ((skeletonPair C n).singularChainComplexπ (ModuleCat.of R R)).f n) ≫
      ((skeletonPair C n).singularChainComplex (ModuleCat.of R R)).d n (n - 1) = 0 := by
  cases n with
  | zero =>
    have h : ¬ (ComplexShape.down ℕ).Rel 0 (0 - 1) := by simp
    rw [HomologicalComplex.shape _ _ _ h, Limits.comp_zero]
  | succ n =>
    -- The faces of the simplex are cells of `M`, so they lie in the subspace of the pair.
    exact SSetPair.relClass_cycle _ _ _ fun j ↦
      c.δ_affineSingularSimplexOn_eq_toSSet_map_inclusion _ j
        (skeletonLT_subset_skeletonLT_succ _ (n + 1)) (hM _ (c.val_val_face_mem hc j))

/-- The **class of the affine simplex of an `n`-cell `c` of `M`** in the cellular chain group
`Hₙ(Cⁿ, Cⁿ⁻¹; R)` of a relative CW complex `(C, D)` in `|K|`, in whose `k`-skeleton the closed
simplex of every `k`-cell of `M` lies: the homology class of the relative cycle that the affine
singular simplex of `c` defines. For `C = |K|` with its CW structure this is
`AbstractSimplicialComplex.RealizationCell.affineCellularClass`
(`affineCellularClass_eq_affineCellularClassOn`). -/
def affineCellularClassOn
    (hM : ∀ {k : ℕ} (d : RealizationCell K k), d.val.val ∈ M →
      ∀ w, d.affineSimplexMap w ∈ skeletonLT C ((k + 1 : ℕ) : ℕ∞))
    (c : RealizationCell K n) (hc : c.val.val ∈ M) :
    (cellularChainGroup C (ModuleCat.of R R) n : ModuleCat R) :=
  ModuleCat.Hom.hom
  (((skeletonPair C n).singularChainComplex (ModuleCat.of R R)).liftCycles
      ((TopCat.toSSet.obj (skeletonObj C (n + 1))).ιChainComplex
          (R := ModuleCat.of R R) (c.affineSingularSimplexOn (hM c hc)) ≫
        ((skeletonPair C n).singularChainComplexπ (ModuleCat.of R R)).f n)
      (n - 1) (ChainComplex.next_nat n)
        (affineSingularSimplexOn_skeletonLT_cycle_of_mem R hM c hc) ≫
    ((skeletonPair C n).singularChainComplex (ModuleCat.of R R)).homologyπ n) (1 : R)

/-- The class of the affine simplex of `c` in the cellular chain group of `(C, D)` is the
homology class of the relative cycle that its affine singular simplex in the `n`-skeleton of `C`
defines, evaluated at `1 : R`. -/
theorem affineCellularClassOn_def
    (hM : ∀ {k : ℕ} (d : RealizationCell K k), d.val.val ∈ M →
      ∀ w, d.affineSimplexMap w ∈ skeletonLT C ((k + 1 : ℕ) : ℕ∞))
    (c : RealizationCell K n) (hc : c.val.val ∈ M) :
    c.affineCellularClassOn R hM hc =
      ModuleCat.Hom.hom
      (((skeletonPair C n).singularChainComplex (ModuleCat.of R R)).liftCycles
        ((TopCat.toSSet.obj (skeletonObj C (n + 1))).ιChainComplex
            (R := ModuleCat.of R R) (c.affineSingularSimplexOn (hM c hc)) ≫
          ((skeletonPair C n).singularChainComplexπ (ModuleCat.of R R)).f n)
        (n - 1) (ChainComplex.next_nat n)
          (affineSingularSimplexOn_skeletonLT_cycle_of_mem R hM c hc) ≫
      ((skeletonPair C n).singularChainComplex (ModuleCat.of R R)).homologyπ n) (1 : R) :=
  (rfl)

section Naturality

/-- **Naturality of the class of the affine simplex of a cell.** Let `f` be a cellular map from a
relative CW complex `(C, D)` in `|K|` to a relative CW complex `(C', D')` in `|L|`, whose
restriction to the `n`-skeleta sends the affine singular simplex of an `n`-cell `c` of `M` to the
affine singular simplex of an `n`-cell `c'` of `M'`. Then the cellular map of `f` sends the class
of the affine simplex of `c` to the class of the affine simplex of `c'`. -/
theorem cellularChainGroupMap_affineCellularClassOn_of_toSSet_map
    {κ : Type u} [LinearOrder κ] {L : AbstractSimplicialComplex κ}
    {C' D' : Set (Realization L)} [RelCWComplex C' D'] {M' : PreAbstractSimplicialComplex κ}
    {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
    (hM : ∀ {k : ℕ} (d : RealizationCell K k), d.val.val ∈ M →
      ∀ w, d.affineSimplexMap w ∈ skeletonLT C ((k + 1 : ℕ) : ℕ∞))
    (hM' : ∀ {k : ℕ} (d : RealizationCell L k), d.val.val ∈ M' →
      ∀ w, d.affineSimplexMap w ∈ skeletonLT C' ((k + 1 : ℕ) : ℕ∞))
    {c : RealizationCell K n} (hc : c.val.val ∈ M) {c' : RealizationCell L n}
    (hc' : c'.val.val ∈ M')
    (h : (TopCat.toSSet.map (skeletonMap C C' hf (n + 1))).app _
        (c.affineSingularSimplexOn (hM c hc)) = c'.affineSingularSimplexOn (hM' c' hc')) :
    cellularChainGroupMap C C' hf (ModuleCat.of R R) n (c.affineCellularClassOn R hM hc) =
      c'.affineCellularClassOn R hM' hc' := by
  rw [affineCellularClassOn_def, affineCellularClassOn_def, cellularChainGroupMap_def,
    ← ModuleCat.comp_apply, Category.assoc, TopPair.singularHomologyMap, SSetPair.homologyMap,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  have h' : ((TopCat.toSSet.obj (skeletonObj C (n + 1))).ιChainComplex
          (R := ModuleCat.of R R) (c.affineSingularSimplexOn (hM c hc)) ≫
        ((skeletonPair C n).singularChainComplexπ (ModuleCat.of R R)).f n) ≫
      (SSetPair.chainComplexMap (TopPair.toSSetPair.map
        (skeletonPairMap C C' hf n)) (ModuleCat.of R R)).f n =
      (TopCat.toSSet.obj (skeletonObj C' (n + 1))).ιChainComplex
          (R := ModuleCat.of R R) (c'.affineSingularSimplexOn (hM' c' hc')) ≫
        ((skeletonPair C' n).singularChainComplexπ (ModuleCat.of R R)).f n := by
    have e := TopPair.ιChainComplex_singularChainComplexπ_f_singularChainComplexMap_f
      (skeletonPairMap C C' hf n) (ModuleCat.of R R) (c.affineSingularSimplexOn (hM c hc))
    rw [skeletonPairMap_fst, h] at e
    exact (Category.assoc _ _ _).trans e
  simp only [h']

variable {C' D' : Set (Realization K)} [RelCWComplex C' D']

/-- Let `f` be a cellular map from `(C, D)` to `(C', D')`, two relative CW complexes in `|K|`,
that fixes every point of `C`. The restriction of `f` to the `n`-skeleta sends the affine singular
simplex of an `n`-cell `c` in the `n`-skeleton of `C` to the affine singular simplex of `c` in the
`n`-skeleton of `C'`. -/
theorem toSSet_map_skeletonMap_affineSingularSimplexOn_of_val
    {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f) (hfv : ∀ x, (f x).val = x.val)
    (c : RealizationCell K n) (hS : ∀ w, c.affineSimplexMap w ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞))
    (hS' : ∀ w, c.affineSimplexMap w ∈ skeletonLT C' ((n + 1 : ℕ) : ℕ∞)) :
    (TopCat.toSSet.map (skeletonMap C C' hf (n + 1))).app _ (c.affineSingularSimplexOn hS) =
      c.affineSingularSimplexOn hS' := by
  rw [affineSingularSimplexOn_def, affineSingularSimplexOn_def,
    TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm]
  congr 1
  ext1 w
  apply Subtype.ext
  refine (congrArg Subtype.val (skeletonMap_apply _ _ hf (n + 1)
    (c.affineSimplexMap.codRestrict _ hS w))).trans ?_
  exact (hfv _).trans ((ContinuousMap.coe_codRestrict_apply _ _ _ w).trans
    (ContinuousMap.coe_codRestrict_apply _ _ _ w).symm)

/-- **Naturality of the class of the affine simplex of a cell under maps that fix points.** Let
`f` be a cellular map from `(C, D)` to `(C', D')`, two relative CW complexes in `|K|`, that fixes
every point of `C`, such as the inclusion of a subcomplex or the identity from an absolute
structure to a relative one. Then the cellular map of `f` sends the class of the affine simplex of
a cell `c` of `M` in the cellular chain group of `(C, D)` to its class in that of `(C', D')`. -/
theorem cellularChainGroupMap_affineCellularClassOn
    {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f) (hfv : ∀ x, (f x).val = x.val)
    (hM : ∀ {k : ℕ} (d : RealizationCell K k), d.val.val ∈ M →
      ∀ w, d.affineSimplexMap w ∈ skeletonLT C ((k + 1 : ℕ) : ℕ∞))
    (hM' : ∀ {k : ℕ} (d : RealizationCell K k), d.val.val ∈ M →
      ∀ w, d.affineSimplexMap w ∈ skeletonLT C' ((k + 1 : ℕ) : ℕ∞))
    (c : RealizationCell K n) (hc : c.val.val ∈ M) :
    cellularChainGroupMap C C' hf (ModuleCat.of R R) n (c.affineCellularClassOn R hM hc) =
      c.affineCellularClassOn R hM' hc :=
  cellularChainGroupMap_affineCellularClassOn_of_toSSet_map R hf hM hM' hc hc
    (toSSet_map_skeletonMap_affineSingularSimplexOn_of_val hf hfv c (hM c hc) (hM' c hc))

end Naturality

end On

/-- The **class of the affine simplex of an `n`-cell** `c` in the cellular chain group
`Hₙ(|K|ⁿ, |K|ⁿ⁻¹; R)`, the singular homology of the skeletal pair `skeletonPair _ n` with
coefficients in `R`: the homology class of the relative cycle that the affine singular simplex of
`c` defines. It is `affineCellularClassOn` for the CW structure on `|K|` and the family of all
faces of `K`. -/
def affineCellularClass (c : RealizationCell K n) :
    letI := realizationCWComplex K
    (cellularChainGroup (univ : Set (Realization K)) (ModuleCat.of R R) n : ModuleCat R) :=
  letI := realizationCWComplex K
  c.affineCellularClassOn R (M := K.toPreAbstractSimplicialComplex)
    (fun d _ ↦ d.affineSimplexMap_mem_skeletonLT) c.val.property

/-- The class of the affine simplex of `c` in the cellular chain group of `|K|` is its class
`affineCellularClassOn` for the family of all faces of `K`. -/
theorem affineCellularClass_def (c : RealizationCell K n) :
    letI := realizationCWComplex K
    c.affineCellularClass R = c.affineCellularClassOn R (M := K.toPreAbstractSimplicialComplex)
      (fun d _ ↦ d.affineSimplexMap_mem_skeletonLT) c.val.property :=
  (rfl)

/-- For the CW structure on `|K|`, the class of the affine simplex of `c` defined through any
family `M` that contains `c` is `affineCellularClass`. -/
theorem affineCellularClass_eq_affineCellularClassOn {M : PreAbstractSimplicialComplex ι}
    (c : RealizationCell K n) (hc : c.val.val ∈ M) :
    letI := realizationCWComplex K
    c.affineCellularClass R = c.affineCellularClassOn R (M := M)
      (fun d _ ↦ d.affineSimplexMap_mem_skeletonLT) hc := by
  rw [affineCellularClass_def, affineCellularClassOn_def, affineCellularClassOn_def]

/-- In degree `n + 1`, the class of the affine simplex of a cell `c` is the relative class
`SSetPair.relClass`, evaluated at `1 : R`, of its affine singular simplex in the
`(n + 1)`-skeleton, whose faces are those of the faces of `c` in the `n`-skeleton. -/
theorem affineCellularClass_eq_relClass (c : RealizationCell K (n + 1)) :
    letI := realizationCWComplex K
    c.affineCellularClass R =
      ModuleCat.Hom.hom (SSetPair.relClass (ModuleCat.of R R)
        (Q := TopPair.toSSetPair.obj (skeletonPair (univ : Set (Realization K)) (n + 1)))
        (c.affineSingularSimplexOn c.affineSimplexMap_mem_skeletonLT)
        (fun j ↦ (c.face j).affineSingularSimplexOn (c.face j).affineSimplexMap_mem_skeletonLT)
        (fun j ↦
          c.δ_affineSingularSimplexOn_eq_toSSet_map_inclusion _ j
            (skeletonLT_subset_skeletonLT_succ _ (n + 1))
            (c.face j).affineSimplexMap_mem_skeletonLT)) (1 : R) := by
  rw [affineCellularClass_def, affineCellularClassOn_def]
  -- The relative chains of the pair are written `TopPair.singularChainComplex` on the left and
  -- `SSetPair.chainComplex` on the right, and the degree below `n + 1` is `n + 1 - 1` on the left.
  erw [SSetPair.relClass_def]
  rfl

section Zero

/-- The characteristic map of a `0`-cell `c` is constant at the vertex of `c`. -/
theorem characteristicMap_zero (c : RealizationCell K 0) (x : Fin 0 → ℝ) :
    c.characteristicMap x = AbstractSimplicialComplex.vertex K (c.vertexEmbedding 0) := by
  have hc : c.val.val = {c.vertexEmbedding 0} :=
    (congrArg (fun d ↦ d.val.val) c.eq_vertex).trans (vertex_val K _)
  refine Realization.eq_vertex_of_support_eq K _ ?_
  rw [← hc]
  have h := c.characteristicMap.map_source
    (by rw [characteristicMap_source]; exact Metric.mem_ball_self one_pos)
  rw [characteristicMap_target] at h
  rwa [Subsingleton.elim x 0]

/-- The affine singular simplex of a `0`-cell `c` in the `0`-skeleton is the `0`-simplex at the
image of the point of the disk `D⁰` under the characteristic map of the CW cell of `c`. -/
theorem affineSingularSimplexOn_skeletonLT_eq_toSSetObj₀Equiv_symm (c : RealizationCell K 0) :
    letI := realizationCWComplex K
    c.affineSingularSimplexOn c.affineSimplexMap_mem_skeletonLT = TopCat.toSSetObj₀Equiv.symm
      (TopPair.Hom.fst (characteristicCellPairMap (univ : Set (Realization K))
        ((realizationCellEquiv K 0).symm c)) (diskCenter 0)) := by
  let := realizationCWComplex K
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply, TopCat.toSSetObj₀Equiv_apply, affineSingularSimplexOn_def,
    Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_characteristicCellPairMap_fst_diskCenter]
  rw [ContinuousMap.coe_codRestrict_apply, map_realizationCellEquiv_symm,
    Subsingleton.elim default (StdSimplex.single 0), affineSimplexMap_single]
  exact (characteristicMap_zero c _).symm

/-- In degree `0`, the class of the affine simplex of a `0`-cell `c` is the image in relative
homology of the class `SSet.ιHomology₀` of its affine singular simplex, a vertex of the singular
simplicial set of the `0`-skeleton, evaluated at `1 : R`. -/
theorem affineCellularClass_zero_eq_ιHomology₀ (c : RealizationCell K 0) :
    letI := realizationCWComplex K
    c.affineCellularClass R =
      ModuleCat.Hom.hom (SSet.ιHomology₀ (ModuleCat.of R R)
          (c.affineSingularSimplexOn c.affineSimplexMap_mem_skeletonLT) ≫
        (skeletonPair (univ : Set (Realization K)) 0).singularHomologyπ (ModuleCat.of R R) 0)
        (1 : R) :=
  -- The relative chains of the pair are written `TopPair.singularChainComplex` in
  -- `affineCellularClassOn` and `SSetPair.chainComplex` in `SSetPair.ιHomology₀_homologyπ`, and
  -- the degree below `0` is `0 - 1` in the former; these agree only up to unfolding. The map
  -- `TopPair.singularHomologyπ` abbreviates `SSetPair.homologyπ` of the singular pair.
  letI := realizationCWComplex K
  ((affineCellularClass_def R c).trans (affineCellularClassOn_def R _ c _)).trans
    (ConcreteCategory.congr_hom (SSetPair.ιHomology₀_homologyπ _ _) 1).symm

/-- **The class of the affine simplex of a `0`-cell is its cellular basis vector.** Both are the
class of the vertex of `c` in `H₀(|K|⁰, ∅; R)`: the affine singular simplex of a `0`-cell is
the constant simplex at its vertex, and the characteristic map of its CW cell sends the point of
`D⁰` to the same vertex. -/
theorem affineCellularClass_eq_cellularChainBasis (c : RealizationCell K 0) :
    letI := realizationCWComplex K
    c.affineCellularClass R =
      cellularChainBasis (univ : Set (Realization K)) R 0 ((realizationCellEquiv K 0).symm c) := by
  let := realizationCWComplex K
  have h := TopPair.singularHomology₀Section_singularHomologyMap (diskBoundaryPair 0)
    (ModuleCat.of R R) (characteristicCellPairMap (univ : Set (Realization K))
      ((realizationCellEquiv K 0).symm c)) (diskCenter 0) _ rfl
  rw [cellularChainBasis_eq_singularHomologyMap_characteristicCellPairMap,
    singularHomologyDiskBoundaryPairIso_zero_inv]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom h 1).symm
  rw [singularHomology₀Section_def, ← affineSingularSimplexOn_skeletonLT_eq_toSSetObj₀Equiv_symm]
  exact affineCellularClass_zero_eq_ιHomology₀ R c

end Zero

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
  -- The affine simplex of each face of `c` is a relative cycle of `(|K|ⁿ, |K|ⁿ⁻¹)`.
  have hcyc := fun j ↦ affineSingularSimplexOn_skeletonLT_cycle_of_mem R
    (M := K.toPreAbstractSimplicialComplex) (fun d _ ↦ d.affineSimplexMap_mem_skeletonLT)
    (c.face j) (c.face j).val.property
  -- The connecting morphism of the pair `(|K|ⁿ⁺¹, |K|ⁿ)` sends the relative class of the simplex
  -- to the class of the alternating sum of its faces in `|K|ⁿ`.
  have hδ := SSetPair.relClass_homologyδ_assoc (ModuleCat.of R R)
    (Q := TopPair.toSSetPair.obj (skeletonPair (univ : Set (Realization K)) (n + 1)))
    (c.affineSingularSimplexOn c.affineSimplexMap_mem_skeletonLT)
    (fun j ↦ (c.face j).affineSingularSimplexOn (c.face j).affineSimplexMap_mem_skeletonLT)
    (fun j ↦ c.δ_affineSingularSimplexOn_eq_toSSet_map_inclusion _ j
      (skeletonLT_subset_skeletonLT_succ _ (n + 1)) (c.face j).affineSimplexMap_mem_skeletonLT)
    _ rfl
    (skeletonPairπ (univ : Set (Realization K)) (ModuleCat.of R R) n)
  -- The class of a sum of relative cycles is the sum of their classes.
  have hsum : ((skeletonPair (univ : Set (Realization K)) n).singularChainComplex
        (ModuleCat.of R R)).liftCycles
      ((∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
          (TopPair.toSSetPair.obj (skeletonPair (univ : Set (Realization K)) n)).right.ιChainComplex
            (R := ModuleCat.of R R)
              ((c.face j).affineSingularSimplexOn (c.face j).affineSimplexMap_mem_skeletonLT)) ≫
        ((skeletonPair (univ : Set (Realization K)) n).singularChainComplexπ
          (ModuleCat.of R R)).f n) (n - 1) hn
      (by
        rw [Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp]
        exact (congrArg _ (hcyc j)).trans
          (smul_zero _)) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        ((skeletonPair (univ : Set (Realization K)) n).singularChainComplex
          (ModuleCat.of R R)).liftCycles
        ((TopCat.toSSet.obj (skeletonObj (univ : Set (Realization K)) (n + 1))).ιChainComplex
            (R := ModuleCat.of R R)
              ((c.face j).affineSingularSimplexOn (c.face j).affineSimplexMap_mem_skeletonLT) ≫
          ((skeletonPair (univ : Set (Realization K)) n).singularChainComplexπ
            (ModuleCat.of R R)).f n)
        (n - 1) hn (hcyc j) := by
    simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
    rw [HomologicalComplex.liftCycles_sum _ _ _ _ _ _ fun j ↦ by
      rw [Preadditive.zsmul_comp]
      exact (congrArg _ (hcyc j)).trans
        (smul_zero _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    -- The two sides differ only in writing the ambient space of the pair `(|K|ⁿ, |K|ⁿ⁻¹)`, as
    -- `(toSSetPair.obj _).right` and as `toSSet.obj _`, equal by `TopPair.toSSetPair_obj_right`.
    exact HomologicalComplex.liftCycles_zsmul _ _ _ _ _ _
      (hcyc j)
  rw [affineCellularClass_eq_relClass, cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ,
    ← ModuleCat.comp_apply]
  refine (congrArg (fun f ↦ ModuleCat.Hom.hom f (1 : R)) hδ).trans ?_
  simp only [affineCellularClass_def, affineCellularClassOn_def]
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
theorem toSSet_map_skeletonMap_affineSingularSimplexOn
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (c : RealizationCell K n) (hf : StrictMonoOn f (↑c.val.val : Set ι)) :
    letI := realizationCWComplex K
    letI := realizationCWComplex L
    (TopCat.toSSet.map (skeletonMap (univ : Set (Realization K)) (univ : Set (Realization L))
        f.isCellular_realizationMap (n + 1))).app _
        (c.affineSingularSimplexOn c.affineSimplexMap_mem_skeletonLT) =
      (c.map f hf.injOn).affineSingularSimplexOn
        (c.map f hf.injOn).affineSimplexMap_mem_skeletonLT := by
  let := realizationCWComplex K
  let := realizationCWComplex L
  rw [affineSingularSimplexOn_def, affineSingularSimplexOn_def,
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
  rw [affineCellularClass_def, affineCellularClass_def]
  exact cellularChainGroupMap_affineCellularClassOn_of_toSSet_map R _ _ _ _ _
    (toSSet_map_skeletonMap_affineSingularSimplexOn f c hf)

end Naturality

end AbstractSimplicialComplex.RealizationCell

namespace SymplecticGeometry

open AbstractSimplicialComplex

variable (R : Type u) [Ring R] (n : ℕ)

/-- The coefficient `tₙ`: the coordinate, in the cellular basis, of the class of the affine
simplex of the cell of all vertices of the standard `n`-simplex, the full complex on
`ULift (Fin (n + 1))`. It is `sₙ⁻¹` (`affineCellularClassCoeff_eq`). -/
private def affineCellularClassCoeff : R :=
  letI := realizationCWComplex (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1))))
  (cellularChainBasis
      (univ : Set (Realization (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))))) R n).repr
    ((modelCell' n).affineCellularClass R) ((realizationCellEquiv _ n).symm (modelCell' n))

/-- `tₙ` is the coordinate, in the cellular basis, of the class of the affine simplex of the cell
of all vertices of the standard `n`-simplex. -/
private theorem affineCellularClassCoeff_def :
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

/-- For every `n`-cell `c` of every complex `K`, the class of the affine simplex of `c` in
the cellular chain group is `tₙ = affineCellularClassCoeff R n` times the cellular basis vector of
`c`, where `tₙ` depends only on `n` and `R`. -/
private theorem affineCellularClass_eq_smul_cellularChainBasis (c : RealizationCell K n) :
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

/-- The isomorphism `TauCeti.cellularChainRealizationLinearEquiv` with ordered simplicial chains
sends the class of the affine simplex of an `n`-cell `c` to `c` with coefficient `tₙ * sₙ`, where
`tₙ = affineCellularClassCoeff R n` and `sₙ = TauCeti.realizationChainScale R n`. -/
private theorem cellularChainRealizationLinearEquiv_affineCellularClass_eq_single_mul
    (c : RealizationCell K n) :
    cellularChainRealizationLinearEquiv K R n (c.affineCellularClass R) =
      Finsupp.single c (affineCellularClassCoeff R n * realizationChainScale R n) := by
  rw [affineCellularClass_eq_smul_cellularChainBasis, map_smul,
    cellularChainRealizationLinearEquiv_cellularChainBasis, Finsupp.smul_single, smul_eq_mul]

end AbstractSimplicialComplex.RealizationCell

namespace SymplecticGeometry

open AbstractSimplicialComplex AbstractSimplicialComplex.RealizationCell

variable (R : Type u) [Ring R]

/-- `tₙ * sₙ = 1`, where `tₙ = affineCellularClassCoeff R n` and
`sₙ = TauCeti.realizationChainScale R n`. -/
private theorem affineCellularClassCoeff_mul_realizationChainScale (n : ℕ) :
    affineCellularClassCoeff R n * realizationChainScale R n = 1 := by
  induction n with
  | zero =>
    -- Both are `1`, since the class of a `0`-cell is its cellular basis vector.
    let := realizationCWComplex (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin 1)))
    have h := affineCellularClass_eq_smul_cellularChainBasis R (modelCell' 0)
    rw [affineCellularClass_eq_cellularChainBasis] at h
    have h0 := congrArg (fun x ↦ (cellularChainBasis _ R 0).repr x
      ((realizationCellEquiv _ 0).symm (modelCell' 0))) h
    simp only [map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at h0
    rw [realizationChainScale_zero, Units.val_one, mul_one, ← h0]
  | succ n ih =>
    -- The ordered boundary of the image `tₙ₊₁ sₙ₊₁ • c` of the class of an `(n + 1)`-cell `c`
    -- has coefficient `tₙ₊₁ sₙ₊₁` on the face `0` of `c`; it is the image of the cellular
    -- differential of the class, the alternating sum of the classes of the faces, whose
    -- coefficient there is `tₙ sₙ`.
    let K := (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 2))))
    let := realizationCWComplex K
    let c : RealizationCell K (n + 1) := modelCell' (n + 1)
    have h := congrArg (OrderedSimplicialChain.boundary R n)
      (cellularChainRealizationLinearEquiv_affineCellularClass_eq_single_mul R c)
    rw [boundary_cellularChainRealizationLinearEquiv, cellularDifferential_affineCellularClass,
      map_sum, OrderedSimplicialChain.boundary_single] at h
    simp only [map_zsmul, cellularChainRealizationLinearEquiv_affineCellularClass_eq_single_mul,
      ih] at h
    have h0 := congrArg (fun z ↦ z (c.face 0)) h
    simpa [Finsupp.single_apply, c.face_injective.eq_iff] using h0.symm

/-- `tₙ = sₙ⁻¹`, where `sₙ = TauCeti.realizationChainScale R n`. -/
private theorem affineCellularClassCoeff_eq (n : ℕ) :
    affineCellularClassCoeff R n = ↑(realizationChainScale R n)⁻¹ :=
  Units.eq_inv_of_mul_eq_one_right (affineCellularClassCoeff_mul_realizationChainScale R n)

end SymplecticGeometry

namespace AbstractSimplicialComplex.RealizationCell

open SymplecticGeometry

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {n : ℕ}
  (R : Type u) [Ring R]

/-- **The affine simplex of an `n`-cell represents its cellular basis vector rescaled by `sₙ⁻¹`.**
The class of the affine simplex of an `n`-cell `c` in the cellular chain group
`Hₙ(|K|ⁿ, |K|ⁿ⁻¹; R)` is `sₙ⁻¹` times the cellular basis vector of `c`, where
`sₙ = TauCeti.realizationChainScale R n`. -/
theorem affineCellularClass_eq_realizationChainScale_inv_smul (c : RealizationCell K n) :
    letI := realizationCWComplex K
    c.affineCellularClass R =
      (↑(realizationChainScale R n)⁻¹ : R) •
        cellularChainBasis (univ : Set (Realization K)) R n
          ((realizationCellEquiv K n).symm c) := by
  rw [affineCellularClass_eq_smul_cellularChainBasis, affineCellularClassCoeff_eq]

/-- The isomorphism `TauCeti.cellularChainRealizationLinearEquiv` of the cellular chain group of
`|K|` with ordered simplicial chains of `K` sends the class of the affine simplex of an `n`-cell
`c` to the ordered simplex `c` with coefficient `1`. -/
theorem cellularChainRealizationLinearEquiv_affineCellularClass (c : RealizationCell K n) :
    cellularChainRealizationLinearEquiv K R n (c.affineCellularClass R) = Finsupp.single c 1 := by
  rw [affineCellularClass_eq_realizationChainScale_inv_smul, map_smul,
    cellularChainRealizationLinearEquiv_cellularChainBasis, Finsupp.smul_single, smul_eq_mul,
    Units.inv_mul]

end AbstractSimplicialComplex.RealizationCell

/-! ### The class of the affine simplex of a cell of `M` in the polyhedra of `M` and `(M, L)` -/

namespace AbstractSimplicialComplex.RealizationCell

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {n : ℕ}
  (R : Type u) [Ring R] {C D : Set (Realization K)} [RelCWComplex C D]
  {M : PreAbstractSimplicialComplex ι}

section Pair

open OrderedSimplicialChain

/-- The closed simplex of an `n`-cell `c` of `M` lies in the `n`-skeleton of the polyhedron of
`M`, with the CW structure of a subcomplex of `|K|`. -/
theorem affineSimplexMap_mem_skeletonLT_realizationSubcomplex (c : RealizationCell K n)
    (hc : c.val.val ∈ M) (w : StdSimplex ℝ (Fin (n + 1))) :
    letI := realizationCWComplex K
    c.affineSimplexMap w ∈
      skeletonLT (realizationSubcomplex K M : Set (Realization K)) ((n + 1 : ℕ) : ℕ∞) := by
  let := realizationCWComplex K
  rw [← SetLike.mem_coe, coe_skeletonLT_subcomplex, coe_realizationSubcomplex]
  exact ⟨c.affineSimplexMap_mem_realizationPolyhedron hc w, c.affineSimplexMap_mem_skeletonLT w⟩

variable {L : PreAbstractSimplicialComplex ι} (h : L ≤ M)

/-- The closed simplex of an `n`-cell `c` of `M` lies in the `n`-skeleton of the polyhedron of
`M` relative to the polyhedron of `L`. -/
theorem affineSimplexMap_mem_skeletonLT_realizationSubcomplexRelCWComplex (c : RealizationCell K n)
    (hc : c.val.val ∈ M) (w : StdSimplex ℝ (Fin (n + 1))) :
    letI := realizationCWComplex K
    c.affineSimplexMap w ∈
      @skeletonLT _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) ((n + 1 : ℕ) : ℕ∞) :=
  letI := realizationCWComplex K
  (realizationSubcomplexOfLE K h).skeletonLT_subset_skeletonLT_relCWComplex _
    (c.affineSimplexMap_mem_skeletonLT_realizationSubcomplex hc w)

/-- The closed simplex of an `n`-cell `c` of `M` lies in the `m`-skeleton of the polyhedron of
`M` relative to the polyhedron of `L`, for `n ≤ m`. -/
theorem affineSimplexMap_mem_skeletonLT_realizationSubcomplexRelCWComplex_of_le {m : ℕ}
    (hm : n ≤ m) (c : RealizationCell K n) (hc : c.val.val ∈ M) (w : StdSimplex ℝ (Fin (n + 1))) :
    letI := realizationCWComplex K
    c.affineSimplexMap w ∈
      @skeletonLT _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) ((m + 1 : ℕ) : ℕ∞) :=
  letI := realizationCWComplex K
  letI := realizationSubcomplexRelCWComplex K h
  skeletonLT_mono (C := (realizationSubcomplex K M : Set (Realization K)))
    (by exact_mod_cast Nat.succ_le_succ hm)
    (c.affineSimplexMap_mem_skeletonLT_realizationSubcomplexRelCWComplex h hc w)

/-- The closed simplex of a cell `c` of `L` lies in the base of the polyhedron of `M` relative to
the polyhedron of `L`. -/
theorem affineSimplexMap_mem_skeletonLT_zero_realizationSubcomplexRelCWComplex
    (c : RealizationCell K n) (hc : c.val.val ∈ L) (w : StdSimplex ℝ (Fin (n + 1))) :
    letI := realizationCWComplex K
    c.affineSimplexMap w ∈
      @skeletonLT _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) ((0 : ℕ) : ℕ∞) := by
  let := realizationCWComplex K
  rw [← SetLike.mem_coe, Nat.cast_zero,
    @skeletonLT_zero_eq_base _ _ _ _ _ (realizationSubcomplexRelCWComplex K h),
    coe_realizationSubcomplex]
  exact c.affineSimplexMap_mem_realizationPolyhedron hc w

/-- The isomorphism `TauCeti.cellularChainRealizationSubcomplexLinearEquiv` of the cellular chain
group of the polyhedron of `M` with the ordered chains of `K` supported on `M` sends the class of
the affine simplex of an `n`-cell `c` of `M` to the ordered simplex `c` with coefficient `1`. -/
theorem cellularChainRealizationSubcomplexLinearEquiv_affineCellularClassOn
    (c : RealizationCell K n) (hc : c.val.val ∈ M) :
    letI := realizationCWComplex K
    cellularChainRealizationSubcomplexLinearEquiv K R M n
        (c.affineCellularClassOn R
          (fun d hd ↦ affineSimplexMap_mem_skeletonLT_realizationSubcomplex d hd) hc) =
      ⟨Finsupp.single c 1, single_mem_supportedOn hc 1⟩ := by
  let := realizationCWComplex K
  apply Subtype.ext
  -- Push the class forward to `|K|`, where it is computed by
  -- `cellularChainRealizationLinearEquiv_affineCellularClass`.
  rw [coe_cellularChainRealizationSubcomplexLinearEquiv,
    cellularChainGroupMap_affineCellularClassOn R _ (fun _ ↦ rfl) _
      (fun d _ ↦ d.affineSimplexMap_mem_skeletonLT),
    ← affineCellularClass_eq_affineCellularClassOn,
    cellularChainRealizationLinearEquiv_affineCellularClass]

/-- **The affine simplex of a relative cell represents that cell in relative ordered chains.**
For `L ≤ M`, the isomorphism `TauCeti.cellularChainRealizationPairLinearEquiv` of the cellular
chain group of the polyhedron of `M` relative to the polyhedron of `L` with the relative ordered
chains of `(M, L)` sends the class of the affine simplex of an `n`-cell `c` of `M` to the class of
the ordered simplex `c` with coefficient `1`, which is zero when `c` lies in `L`. -/
theorem cellularChainRealizationPairLinearEquiv_affineCellularClassOn
    (c : RealizationCell K n) (hc : c.val.val ∈ M) :
    cellularChainRealizationPairLinearEquiv K R h n
        (@affineCellularClassOn _ _ K n R _ _ _ (realizationSubcomplexRelCWComplex K h) M
          (fun d hd ↦ affineSimplexMap_mem_skeletonLT_realizationSubcomplexRelCWComplex h d hd)
          c hc) =
      Submodule.Quotient.mk ⟨Finsupp.single c 1, single_mem_supportedOn hc 1⟩ := by
  let := realizationCWComplex K
  -- The class is the image of the absolute class in the polyhedron of `M` under the identity,
  -- cellular from the absolute structure to the relative one.
  rw [← @cellularChainGroupMap_affineCellularClassOn _ _ K n R _ _ _ _ M _ _
      (realizationSubcomplexRelCWComplex K h) _
      (isCellular_id_realizationSubcomplexRelCWComplex K h) (fun _ ↦ rfl)
      (fun d hd ↦ affineSimplexMap_mem_skeletonLT_realizationSubcomplex d hd),
    cellularChainRealizationPairLinearEquiv_cellularChainGroupMap,
    cellularChainRealizationSubcomplexLinearEquiv_affineCellularClassOn]

/-- The isomorphism of chain complexes `TauCeti.cellularChainComplexRealizationPairIso` sends, in
degree `n`, the class of the affine simplex of an `n`-cell `c` of `M` to the class of the ordered
simplex `c` with coefficient `1` in the relative ordered chains of `(M, L)`. -/
theorem cellularChainComplexRealizationPairIso_hom_f_affineCellularClassOn
    (c : RealizationCell K n) (hc : c.val.val ∈ M) :
    letI := realizationCWComplex K
    (eqToHom (@cellularChainComplex_X _ _ _ _ _ (realizationSubcomplexRelCWComplex K h) _ _ _ _
          (ModuleCat.of R R) n).symm ≫
        (cellularChainComplexRealizationPairIso K R h).hom.f n ≫
          eqToHom (relativeOrderedSimplicialChainComplex_X R M L n)).hom
        (@affineCellularClassOn _ _ K n R _ _ _ (realizationSubcomplexRelCWComplex K h) M
          (fun d hd ↦ affineSimplexMap_mem_skeletonLT_realizationSubcomplexRelCWComplex h d hd)
          c hc) =
      Submodule.Quotient.mk ⟨Finsupp.single c 1, single_mem_supportedOn hc 1⟩ := by
  let := realizationCWComplex K
  rw [cellularChainComplexRealizationPairIso_hom_f]
  simp only [eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
  exact cellularChainRealizationPairLinearEquiv_affineCellularClassOn R h c hc

end Pair

end AbstractSimplicialComplex.RealizationCell

end
