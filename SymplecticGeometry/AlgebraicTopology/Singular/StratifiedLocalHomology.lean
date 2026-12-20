/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Basic
public import SymplecticGeometry.Algebra.Homology.TotalComplex.AcyclicColumns
import SymplecticGeometry.AlgebraicTopology.Singular.ChainComplexFunctor
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ManifoldBoundaryPair
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.Topology.Stratification.Dimension

/-!
# Homology of the stratified relative chains at a point

Let `σ : M → S` be a cell-like stratification by a finite poset with dimension function `dim`
(`TauCeti.IsCellLike σ dim`), let `p : M`, and let `L` be coefficient lines on the strata
(`SymplecticGeometry.StratumLines`). This file computes the homology of the stratified relative
chains `SymplecticGeometry.stratifiedChains p L d h` of Pardon's Example 6.2.1, following the
first step of his proof of Proposition 6.2.3: it is the line `L.line (σ p)` in degree `d` when
`dim (σ p) ≤ d`, and zero in every other degree.

* **The chains of one stratum.** The closed stratum `M^{≤s}` is a manifold of dimension `dim s`
  with boundary `M^{<s}` (`TauCeti.IsCellLike.isManifoldBoundaryPair`). So the chains of `s`, the
  relative chains of `(M^{≤s}, M^{≤s} \ {p})`, are acyclic when `σ p < s`, since then `p` lies in
  the boundary (`SymplecticGeometry.acyclic_stratumChains_of_lt`), and for `s = σ p` their
  homology is the coefficients in degree `dim (σ p)` and zero elsewhere
  (`SymplecticGeometry.nonempty_homology_stratumChains_self_iso`,
  `SymplecticGeometry.isZero_homology_stratumChains_self`). When `¬ σ p ≤ s` they vanish
  (`SymplecticGeometry.isZero_stratumChains_of_not_le`).
* **The columns.** Since the dimension is monotone on the strata above `σ p`
  (`TauCeti.IsCellLike.dim_le_of_le`), and the only stratum above `σ p` of its dimension is `σ p`
  (`TauCeti.IsCellLike.eq_of_le_of_dim_le`), the column of index `i` of
  `SymplecticGeometry.stratifiedChainsDoubleComplex` is acyclic unless `i = d - dim (σ p)`
  (`SymplecticGeometry.acyclic_stratifiedChainsColumn`), it is zero when `i > d - dim (σ p)`
  (`SymplecticGeometry.isZero_stratifiedChainsColumn_of_lt`), and the column of index
  `d - dim (σ p)` is the chains of `σ p` alone
  (`SymplecticGeometry.stratifiedChainsColumnIsoStratumChains`).
* **The total complex.** By the acyclic assembly lemma for columns
  (`HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero`), the homology of the chains of
  `σ p` in degree `j` is that of the stratified chains in degree `i₀ + j`, where
  `i₀ = d - dim (σ p)` (`SymplecticGeometry.stratifiedChainsHomologyIso`). Its inverse is induced
  by the projection of the double complex onto its column `i₀`. On the chains of a stratum `s` of
  codimension `i₀` in degree `j`, the projection
  `HomologicalComplex₂.totalToExtendOfDToEqZero` is `(-1) ^ (i₀ * j)` times the inclusion of the
  summand of `s` (`SymplecticGeometry.stratifiedChainsι_totalToExtendOfDToEqZero_f_extendXIso_hom`),
  and it vanishes on the other columns
  (`SymplecticGeometry.stratifiedChainsι_totalToExtendOfDToEqZero_f_of_ne`). A map between the
  cycles of two stratified chain complexes that agrees, after these projections onto the summands
  of the strata of the points, with a chain map between the chains of those strata, is compatible
  in homology with the two isomorphisms
  (`SymplecticGeometry.comp_homologyπ_stratifiedChainsHomologyIso_inv`). The inclusion of
  that column is not a chain map in general, since on it the total differential also has the
  stratum maps to the strata above `σ p`. In degrees below `i₀` the stratified chains are exact
  (`SymplecticGeometry.exactAt_stratifiedChains_of_lt`), and when `dim (σ p) > d` they are acyclic
  (`SymplecticGeometry.acyclic_stratifiedChains_of_lt`).

## Main results

* `SymplecticGeometry.isZero_homology_stratifiedChains`: the homology of the stratified chains
  vanishes in degrees other than `d`.
* `SymplecticGeometry.nonempty_homology_stratifiedChains_iso`: when `dim (σ p) ≤ d`, the homology
  in degree `d` is isomorphic to `L.line (σ p)`.
* `SymplecticGeometry.nonempty_homology_stratifiedChains_iso_of_isManifoldBoundaryPair`: the same
  when `M` is a manifold with boundary of dimension `d`, where `dim (σ p) ≤ d` holds by Tau Ceti's
  `TauCeti.IsCellLikeOn.dim_le_of_isManifoldBoundaryPair` (Pardon, Lemma 6.1.5).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Example 6.2.1 and Proposition 6.2.3
  ][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

variable {S : Type} [PartialOrder S] {dim : S → ℤ} {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] {M : Type w} [TopologicalSpace M] {σ : M → S} {p : M}

/-! ### The chains of one stratum -/

section Stratum

/-- The chains of a stratum above the stratum of `p` have zero homology: `p` lies in the boundary
`M^{<s}` of the manifold with boundary `M^{≤s}`. -/
theorem isZero_homology_stratumChains_of_lt (h : TauCeti.IsCellLike σ dim) {s : S}
    (hs : σ p < s) (X : C) (j : ℕ) : IsZero ((stratumChains C σ p X s).homology j) :=
  ((h.isManifoldBoundaryPair s).isZero_singularHomology_ofInclusion_of_mem X
    (mem_preimage.2 hs) j).of_iso (TopPair.singularChainComplexFunctorHomologyIso _ X j)

/-- The chains of a stratum above the stratum of `p` are acyclic. -/
theorem acyclic_stratumChains_of_lt (h : TauCeti.IsCellLike σ dim) {s : S} (hs : σ p < s)
    (X : C) : (stratumChains C σ p X s).Acyclic := fun j ↦
  (HomologicalComplex.exactAt_iff_isZero_homology _ j).2
    (isZero_homology_stratumChains_of_lt h hs X j)

/-- The chains of the stratum of `p` have zero homology in degrees other than `dim (σ p)`, since
`p` is not in the boundary `M^{<σ p}` of the closed stratum. -/
theorem isZero_homology_stratumChains_self (h : TauCeti.IsCellLike σ dim) (X : C) {j : ℕ}
    (hj : (j : ℤ) ≠ dim (σ p)) : IsZero ((stratumChains C σ p X (σ p)).homology j) :=
  ((h.isManifoldBoundaryPair (σ p)).isZero_singularHomology_ofInclusion_of_notMem X
    (mem_preimage.2 le_rfl) (fun hp ↦ lt_irrefl _ (mem_preimage.1 hp)) hj).of_iso
    (TopPair.singularChainComplexFunctorHomologyIso _ X j)

/-- The homology of the chains of the stratum of `p` in degree `dim (σ p)` is isomorphic to the
coefficients. -/
theorem nonempty_homology_stratumChains_self_iso (h : TauCeti.IsCellLike σ dim) (X : C) {j : ℕ}
    (hj : (j : ℤ) = dim (σ p)) : Nonempty ((stratumChains C σ p X (σ p)).homology j ≅ X) :=
  let ⟨e⟩ := (h.isManifoldBoundaryPair (σ p)).nonempty_singularHomology_ofInclusion_iso_of_notMem
    X (mem_preimage.2 le_rfl) (fun hp ↦ lt_irrefl _ (mem_preimage.1 hp)) hj
  ⟨TopPair.singularChainComplexFunctorHomologyIso _ X j ≪≫ e⟩

end Stratum

/-! ### The columns of the double complex -/

section Columns

variable [Finite S] (p) (L : StratumLines σ dim C) (d : ℤ)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The column of index `i` of the double complex is acyclic unless `i = d - dim (σ p)`: each of
its strata is either not above the stratum of `p`, or strictly above it. -/
theorem acyclic_stratifiedChainsColumn (h : TauCeti.IsCellLike σ dim) {i : ℕ}
    (hi : (i : ℤ) ≠ d - dim (σ p)) : (stratifiedChainsColumn p L d i).Acyclic := by
  intro j
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor C _ j).mapBiproduct _)
  refine (Bicone.IsBilimit.isZero_pt_iff (biproduct.isBilimit _)).2 fun t ↦ ?_
  by_cases hle : σ p ≤ t.val
  · refine isZero_homology_stratumChains_of_lt h (lt_of_le_of_ne hle fun e ↦ hi ?_) _ j
    have := t.property
    rw [← e] at this
    omega
  · exact (HomologicalComplex.exactAt_iff_isZero_homology _ j).1
      (HomologicalComplex.acyclic_of_isZero _ (isZero_stratumChains_of_not_le hle _) j)

/-- The column of index `i` of the double complex is zero when `i > d - dim (σ p)`: its strata
have dimension less than that of the stratum of `p`, so none lies above it. -/
theorem isZero_stratifiedChainsColumn_of_lt (h : TauCeti.IsCellLike σ dim) {i : ℕ}
    (hi : d - dim (σ p) < i) : IsZero (stratifiedChainsColumn p L d i) := by
  refine (Bicone.IsBilimit.isZero_pt_iff (biproduct.isBilimit _)).2 fun t ↦
    isZero_stratumChains_of_not_le (fun hle ↦ ?_) _
  have := h.dim_le_of_le hle
  have := t.property
  omega

/-- The differential of the double complex into its column `i` vanishes when
`i ≥ d - dim (σ p)`, since its source, the column `i + 1`, is zero
(`SymplecticGeometry.isZero_stratifiedChainsColumn_of_lt`). -/
theorem stratifiedChainsDoubleComplex_d_eq_zero (h : TauCeti.IsCellLike σ dim) {i : ℕ}
    (hi : d - dim (σ p) ≤ i) : (stratifiedChainsDoubleComplex p L d h).d (i + 1) i = 0 :=
  ((isZero_stratifiedChainsColumn_of_lt p L d h (by omega)).of_iso
    (stratifiedChainsDoubleComplexXIso p L d h (i + 1))).eq_of_src _ _

/-- The column of index `d - dim (σ p)` of the double complex is the chains of the stratum of `p`:
the chains of the other strata of that dimension vanish. The isomorphism is the projection onto
the summand of `σ p` (`SymplecticGeometry.stratifiedChainsColumnIsoStratumChains_hom`), with the
inclusion of that summand as inverse
(`SymplecticGeometry.stratifiedChainsColumnIsoStratumChains_inv`). -/
def stratifiedChainsColumnIsoStratumChains (h : TauCeti.IsCellLike σ dim) (i : ℕ)
    (hi : (i : ℤ) = d - dim (σ p)) :
    stratifiedChainsColumn p L d i ≅ stratumChains C σ p (L.line (σ p)) (σ p) :=
  let s : {t : S // dim t = d - i} := ⟨σ p, by omega⟩
  (TauCeti.biproductSubtypeIsoOfIsZero _ (· = s) fun t ht ↦
      isZero_stratumChains_of_not_le (fun hle ↦ ht (Subtype.ext
        (h.eq_of_le_of_dim_le hle (by have := t.property; omega)).symm)) _).symm ≪≫
    biproductUniqueIso (Subtype.restrict (· = s)
      fun t : {t : S // dim t = d - i} ↦ stratumChains C σ p (L.line t.val) t.val)

/-- The isomorphism `stratifiedChainsColumnIsoStratumChains` is the projection onto the summand of
the stratum of `p`. -/
@[simp]
theorem stratifiedChainsColumnIsoStratumChains_hom (h : TauCeti.IsCellLike σ dim) (i : ℕ)
    (hi : (i : ℤ) = d - dim (σ p)) :
    (stratifiedChainsColumnIsoStratumChains p L d h i hi).hom =
      biproduct.π (fun t : {t : S // dim t = d - i} ↦ stratumChains C σ p (L.line t.val) t.val)
        ⟨σ p, by omega⟩ := by
  simp [stratifiedChainsColumnIsoStratumChains]

/-- The inverse of `stratifiedChainsColumnIsoStratumChains` is the inclusion of the summand of the
stratum of `p`. -/
@[simp]
theorem stratifiedChainsColumnIsoStratumChains_inv (h : TauCeti.IsCellLike σ dim) (i : ℕ)
    (hi : (i : ℤ) = d - dim (σ p)) :
    (stratifiedChainsColumnIsoStratumChains p L d h i hi).inv =
      biproduct.ι (fun t : {t : S // dim t = d - i} ↦ stratumChains C σ p (L.line t.val) t.val)
        ⟨σ p, by omega⟩ := by
  simp [stratifiedChainsColumnIsoStratumChains]

end Columns

/-! ### The total complex -/

section Total

variable [Finite S] (p) (L : StratumLines σ dim C) (d : ℤ)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The homology of the chains of the stratum of `p` in degree `j` is the homology of the
stratified chains in degree `m = i + j`, where `i = d - dim (σ p)`. Its inverse is induced by the
projection of the double complex onto its column `i`
(`HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero_inv`), followed by the projection of
that column onto the summand of `σ p` (`stratifiedChainsHomologyIso_inv`). -/
def stratifiedChainsHomologyIso (h : TauCeti.IsCellLike σ dim) (i j m : ℕ)
    (hi : (i : ℤ) = d - dim (σ p)) (hm : i + j = m) :
    (stratumChains C σ p (L.line (σ p)) (σ p)).homology j ≅
      (stratifiedChains p L d h).homology m :=
  HomologicalComplex.homologyMapIso
      (stratifiedChainsDoubleComplexXIso p L d h i ≪≫
        stratifiedChainsColumnIsoStratumChains p L d h i hi).symm j ≪≫
    HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero _ i
      (fun k hk n ↦ (acyclic_stratifiedChainsColumn p L d h (by omega) n).of_iso
        (stratifiedChainsDoubleComplexXIso p L d h k).symm)
      (stratifiedChainsDoubleComplex_d_eq_zero p L d h (by omega)) j m hm

/-- The inverse of `stratifiedChainsHomologyIso` is the inverse of the assembly isomorphism
`HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero` of the double complex at its column
`i = d - dim (σ p)`, followed by the map induced in homology by the projection of that column onto
the summand of the stratum of `p`. -/
theorem stratifiedChainsHomologyIso_inv (h : TauCeti.IsCellLike σ dim) (i j m : ℕ)
    (hi : (i : ℤ) = d - dim (σ p)) (hm : i + j = m) :
    (stratifiedChainsHomologyIso p L d h i j m hi hm).inv =
      (HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero _ i
          (fun k hk n ↦ (acyclic_stratifiedChainsColumn p L d h (by omega) n).of_iso
            (stratifiedChainsDoubleComplexXIso p L d h k).symm)
          (stratifiedChainsDoubleComplex_d_eq_zero p L d h (by omega)) j m hm).inv ≫
        HomologicalComplex.homologyMap ((stratifiedChainsDoubleComplexXIso p L d h i).hom ≫
          biproduct.π
            (fun t : {t : S // dim t = d - i} ↦ stratumChains C σ p (L.line t.val) t.val)
            ⟨σ p, by omega⟩) j := by
  simp [stratifiedChainsHomologyIso]

/-- The inverse of `stratifiedChainsHomologyIso` is induced in homology by the projection
`HomologicalComplex₂.totalToExtendOfDToEqZero` of the stratified chains onto the column
`i = d - dim (σ p)`, followed by the identification of the homology of the extended column in
degree `m = i + j` with that of the column in degree `j`, and by the map induced by the projection
of that column onto the summand of the stratum of `p`. -/
theorem stratifiedChainsHomologyIso_inv_eq (h : TauCeti.IsCellLike σ dim) (i j m : ℕ)
    (hi : (i : ℤ) = d - dim (σ p)) (hm : i + j = m) :
    (stratifiedChainsHomologyIso p L d h i j m hi hm).inv =
      HomologicalComplex.homologyMap
          ((stratifiedChainsDoubleComplex p L d h).totalToExtendOfDToEqZero i
            (stratifiedChainsDoubleComplex_d_eq_zero p L d h (by omega))) m ≫
        (((stratifiedChainsDoubleComplex p L d h).X i).extendHomologyIso
          (ComplexShape.embeddingDownNatAdd i) (by simp [← hm, add_comm])).hom ≫
        HomologicalComplex.homologyMap ((stratifiedChainsDoubleComplexXIso p L d h i).hom ≫
          biproduct.π
            (fun t : {t : S // dim t = d - i} ↦ stratumChains C σ p (L.line t.val) t.val)
            ⟨σ p, by omega⟩) j := by
  rw [stratifiedChainsHomologyIso_inv,
    HomologicalComplex₂.homologyIsoTotalOfAcyclicOfDToEqZero_inv_eq _ i
      (fun k hk n ↦ (acyclic_stratifiedChainsColumn p L d h (by omega) n).of_iso
        (stratifiedChainsDoubleComplexXIso p L d h k).symm)
      (stratifiedChainsDoubleComplex_d_eq_zero p L d h (by omega)), Category.assoc]

open HomologicalComplex in
/-- **Maps compatible with the projections onto the columns of the strata of the points.** Let
`p : M` and `p' : M'` be points of two cell-like stratified spaces, whose strata have codimension
`i` in `d` and `i'` in `d'`. Let `z` be a map from the cycles of the stratified chains of `M` at
`p` in degree `m = i + j` to those of `M'` at `p'` in degree `m' = i' + j`, and `g` a chain map
from the chains of the stratum of `p` to those of the stratum of `p'`. Suppose that `z`, followed
by the inclusion of the cycles, the projection of the stratified chains of `M'` onto their column
`i'` (`HomologicalComplex₂.totalToExtendOfDToEqZero`) and the projection onto the summand of the
stratum of `p'`, is the same composite for `M`, column `i` and the stratum of `p`, followed by
`g`. Then the homology class of `z c`, carried by the inverse of
`stratifiedChainsHomologyIso` for `M'`, is the image under `g` of the class of `c` carried by the
inverse of `stratifiedChainsHomologyIso` for `M`. -/
theorem comp_homologyπ_stratifiedChainsHomologyIso_inv {S' : Type} [PartialOrder S'] [Finite S']
    {dim' : S' → ℤ} {M' : Type w} [TopologicalSpace M'] {σ' : M' → S'} (p' : M')
    (L' : StratumLines σ' dim' C) (d' : ℤ) (h : TauCeti.IsCellLike σ dim)
    (h' : TauCeti.IsCellLike σ' dim') {i i' : ℕ} (j m m' : ℕ) (hi : (i : ℤ) = d - dim (σ p))
    (hi' : (i' : ℤ) = d' - dim' (σ' p')) (hm : i + j = m) (hm' : i' + j = m')
    (z : (stratifiedChains p L d h).cycles m ⟶ (stratifiedChains p' L' d' h').cycles m')
    (g : stratumChains C σ p (L.line (σ p)) (σ p) ⟶
      stratumChains C σ' p' (L'.line (σ' p')) (σ' p'))
    (hz : z ≫ (stratifiedChains p' L' d' h').iCycles m' ≫
        ((stratifiedChainsDoubleComplex p' L' d' h').totalToExtendOfDToEqZero i'
          (stratifiedChainsDoubleComplex_d_eq_zero p' L' d' h' (by omega))).f m' ≫
        (((stratifiedChainsDoubleComplex p' L' d' h').X i').extendXIso
          (ComplexShape.embeddingDownNatAdd i') (by simp [← hm', add_comm])).hom ≫
        ((stratifiedChainsDoubleComplexXIso p' L' d' h' i').hom ≫
          biproduct.π
            (fun t : {t : S' // dim' t = d' - i'} ↦ stratumChains C σ' p' (L'.line t.val) t.val)
            ⟨σ' p', by omega⟩).f j =
      (stratifiedChains p L d h).iCycles m ≫
        ((stratifiedChainsDoubleComplex p L d h).totalToExtendOfDToEqZero i
          (stratifiedChainsDoubleComplex_d_eq_zero p L d h (by omega))).f m ≫
        (((stratifiedChainsDoubleComplex p L d h).X i).extendXIso
          (ComplexShape.embeddingDownNatAdd i) (by simp [← hm, add_comm])).hom ≫
        ((stratifiedChainsDoubleComplexXIso p L d h i).hom ≫
          biproduct.π
            (fun t : {t : S // dim t = d - i} ↦ stratumChains C σ p (L.line t.val) t.val)
            ⟨σ p, by omega⟩).f j ≫ g.f j) :
    z ≫ (stratifiedChains p' L' d' h').homologyπ m' ≫
        (stratifiedChainsHomologyIso p' L' d' h' i' j m' hi' hm').inv =
      (stratifiedChains p L d h).homologyπ m ≫
        (stratifiedChainsHomologyIso p L d h i j m hi hm).inv ≫ homologyMap g j := by
  rw [stratifiedChainsHomologyIso_inv_eq, stratifiedChainsHomologyIso_inv_eq]
  simp only [homologyπ_naturality_assoc, homologyπ_extendHomologyIso_hom_assoc,
    homologyπ_naturality, Category.assoc]
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono (iCycles _ _)]
  simpa only [Category.assoc, cyclesMap_i, extendCyclesIso_hom_iCycles_assoc,
    cyclesMap_i_assoc] using hz

/-- If the differential of the double complex into its column `i` vanishes, then on the
degree-`j` chains of a stratum `s` of codimension `i`, the projection
`HomologicalComplex₂.totalToExtendOfDToEqZero` of the stratified chains onto that column, followed
by the identification of the extended column in degree `i + j` with the column in degree `j`, is
`(-1) ^ (i * j)` times the inclusion of the summand of `s`. -/
@[reassoc]
theorem stratifiedChainsι_totalToExtendOfDToEqZero_f_extendXIso_hom
    (h : TauCeti.IsCellLike σ dim) (s : S) (i j n : ℕ) (hs : dim s = d - i) (hn : i + j = n)
    (hd : (stratifiedChainsDoubleComplex p L d h).d (i + 1) i = 0) :
    stratifiedChainsι p L d h s i j n hs hn ≫
        ((stratifiedChainsDoubleComplex p L d h).totalToExtendOfDToEqZero i hd).f n ≫
        (((stratifiedChainsDoubleComplex p L d h).X i).extendXIso
          (ComplexShape.embeddingDownNatAdd i) (by simp [← hn, add_comm])).hom =
      ((-1 : ℤ) ^ (i * j)) •
        ((biproduct.ι (fun t : {t : S // dim t = d - i} ↦
            stratumChains C σ p (L.line t.val) t.val) ⟨s, hs⟩).f j ≫
          (stratifiedChainsDoubleComplexXIso p L d h i).inv.f j) := by
  rw [stratifiedChainsι_def, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalToExtendOfDToEqZero_f_assoc, Units.smul_def]
  simp

/-- The projection `HomologicalComplex₂.totalToExtendOfDToEqZero` of the stratified chains onto a
column `i₀` vanishes on the chains of the strata of codimension `i ≠ i₀`. -/
@[reassoc]
theorem stratifiedChainsι_totalToExtendOfDToEqZero_f_of_ne (h : TauCeti.IsCellLike σ dim)
    (s : S) {i i₀ : ℕ} (hi : i ≠ i₀) (j n : ℕ) (hs : dim s = d - i) (hn : i + j = n)
    (hd : (stratifiedChainsDoubleComplex p L d h).d (i₀ + 1) i₀ = 0) :
    stratifiedChainsι p L d h s i j n hs hn ≫
        ((stratifiedChainsDoubleComplex p L d h).totalToExtendOfDToEqZero i₀ hd).f n = 0 := by
  rw [stratifiedChainsι_def, Category.assoc, Category.assoc,
    HomologicalComplex₂.ιTotal_totalToExtendOfDToEqZero_f_of_ne _ _ _ hi, comp_zero, comp_zero]

/-- The stratified chains are exact in degrees below `d - dim (σ p)`. -/
theorem exactAt_stratifiedChains_of_lt (h : TauCeti.IsCellLike σ dim) {n : ℕ}
    (hn : (n : ℤ) < d - dim (σ p)) : (stratifiedChains p L d h).ExactAt n :=
  HomologicalComplex₂.exactAt_total_of_acyclic_of_lt _ (n + 1)
    (fun k hk m ↦ (acyclic_stratifiedChainsColumn p L d h (by omega) m).of_iso
      (stratifiedChainsDoubleComplexXIso p L d h k).symm) (Nat.lt_succ_self n)

/-- When the stratum of `p` has dimension greater than `d`, it appears in no column, and the
stratified chains are acyclic. -/
theorem acyclic_stratifiedChains_of_lt (h : TauCeti.IsCellLike σ dim) (hd : d < dim (σ p)) :
    (stratifiedChains p L d h).Acyclic := fun n ↦
  HomologicalComplex₂.exactAt_total_of_columns _ n fun k m _ ↦
    (acyclic_stratifiedChainsColumn p L d h (by omega) m).of_iso
      (stratifiedChainsDoubleComplexXIso p L d h k).symm

/-- **The homology of the stratified chains vanishes outside the degree `d`.** -/
theorem isZero_homology_stratifiedChains (h : TauCeti.IsCellLike σ dim) {n : ℕ}
    (hn : (n : ℤ) ≠ d) : IsZero ((stratifiedChains p L d h).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  by_cases hd : d < dim (σ p)
  · exact acyclic_stratifiedChains_of_lt p L d h hd n
  by_cases hlt : (n : ℤ) < d - dim (σ p)
  · exact exactAt_stratifiedChains_of_lt p L d h hlt
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = d - dim (σ p) := ⟨(d - dim (σ p)).toNat, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = i + j := ⟨n - i, by omega⟩
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (isZero_homology_stratumChains_self (p := p) h _ (by push_cast at hn; omega)).of_iso
    (stratifiedChainsHomologyIso p L d h i j _ hi rfl).symm

/-- **The homology of the stratified chains in degree `d`.** When the stratum of `p` has
dimension at most `d`, the homology of the stratified chains in degree `d` is isomorphic to the
line of the stratum of `p`. -/
theorem nonempty_homology_stratifiedChains_iso (h : TauCeti.IsCellLike σ dim)
    (hd : dim (σ p) ≤ d) {n : ℕ} (hn : (n : ℤ) = d) :
    Nonempty ((stratifiedChains p L d h).homology n ≅ L.line (σ p)) := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = d - dim (σ p) := ⟨(d - dim (σ p)).toNat, by omega⟩
  have := h.isCellLikeOn_univ.nonneg (mem_univ p)
  obtain ⟨j, rfl⟩ : ∃ j, n = i + j := ⟨n - i, by omega⟩
  obtain ⟨e⟩ := nonempty_homology_stratumChains_self_iso (p := p) h (L.line (σ p)) (j := j)
    (by push_cast at hn; omega)
  exact ⟨(stratifiedChainsHomologyIso p L d h i j _ hi rfl).symm ≪≫ e⟩

/-- **The homology of the stratified chains of a manifold.** If `M` is a manifold with boundary of
dimension `d`, the homology of the stratified chains at `p` in degree `d` is isomorphic to the
line of the stratum of `p`; in the other degrees it vanishes
(`SymplecticGeometry.isZero_homology_stratifiedChains`). -/
theorem nonempty_homology_stratifiedChains_iso_of_isManifoldBoundaryPair
    (h : TauCeti.IsCellLike σ dim) {B : Set M} (hM : TauCeti.IsManifoldBoundaryPair univ B d)
    {n : ℕ} (hn : (n : ℤ) = d) :
    Nonempty ((stratifiedChains p L d h).homology n ≅ L.line (σ p)) :=
  nonempty_homology_stratifiedChains_iso p L d h
    (h.isCellLikeOn_univ.dim_le_of_isManifoldBoundaryPair hM (mem_univ p) le_rfl) hn

end Total

end SymplecticGeometry

end
