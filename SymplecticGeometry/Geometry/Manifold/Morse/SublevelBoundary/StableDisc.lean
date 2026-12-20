/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.NormalizedChart
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.CellBasis
public import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
public import TauCeti.Geometry.Manifold.Morse.Deformation.Homology
public import TauCeti.Topology.Closure
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.DiskGenerator
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear

/-!
# The stable disc of a critical point of a band

Let `f` be a Morse function with orientation data `𝔬`, let `D : 𝔬.BandCellChoice a b c` be choices
for the cells of the band `f⁻¹[a, b]`, of width `ε`, and let `q` be a critical point of index `m`
on the level `c`. In the chart `D.chart q`, the function is
`f = c - x₀² - ⋯ - x_{m-1}² + x_m² + ⋯ + x_{n-1}²`, and the chart contains the closed ball of
radius `√(2ε)` in its target. This file sets up the pieces with which the homology of the band is
read near `q`:

* `TauCeti.MorseOrientation.negativeCoord`: the map `ν_q : M → ℝᵐ` that takes the
  first `m` coordinates of `D.chart q`, those of negative weight;
* `TauCeti.MorseOrientation.BandCellChoice.stableDisc`: the disc `S_q` of the points of the chart
  source where `ν_q` vanishes and the chart has norm at most `√ε`. It is the image under the
  inverse chart of a closed `(n - m)`-disc
  (`TauCeti.MorseOrientation.BandCellChoice.stableDisc_eq_image`), so it is compact, and on it
  `c ≤ f ≤ c + ε`. In particular it lies in `M_{c+ε} = {f ≤ c + ε}` and misses `M_{c-ε}` and
  `M_a`. It contains `q`
  (`TauCeti.MorseOrientation.BandCellChoice.self_mem_stableDisc`);
* `TauCeti.MorseOrientation.BandCellChoice.stableDiscNeighborhood`: the set `V_q` of the points of
  the chart source in `M_{c+ε}` that the chart sends into the open ball of radius `√(2ε)`. It is
  open in `M_{c+ε}`, contains `S_q`, and meets the zero set of `ν_q` exactly in `S_q`
  (`TauCeti.MorseOrientation.BandCellChoice.stableDiscNeighborhood_inter_preimage_zero`), since
  where `ν_q` vanishes `f = c + ‖x‖²`.

The neighbourhood is taken inside `M_{c+ε}` and not inside `M_b`: when the chart reaches past the
radius `r` of the disc and `r² < b - c`, the zero set of `ν_q` runs on past the rim of the disc
inside `M_b`, so no neighbourhood of the disc in `M_b` meets it only in the disc, while inside
`M_{c+ε}` the bound `f ≤ c + ε` cuts it off at the rim.

For `m = 0` the map `ν_q` goes to a point and `V_q = S_q`
(`TauCeti.MorseOrientation.BandCellChoice.stableDiscNeighborhood_eq_stableDisc_of_eq_zero`); for
`m = dim M` the disc is the point `q`
(`TauCeti.MorseOrientation.BandCellChoice.stableDisc_eq_singleton_of_eq_finrank`).

## The normal-slice map

With these pieces, a class of the band is read in the normal slice of `S_q`. Since `V_q` is open in
`M_{c+ε}` and contains the closed set `S_q`, excision gives
`Hₙ(V_q, V_q ∖ S_q) ≅ Hₙ(M_{c+ε}, M_{c+ε} ∖ S_q)`
(`TauCeti.MorseOrientation.BandCellChoice.stableDiscExcisionIso`, an instance of
`TopPair.singularHomologyExcisionIso`), and `ν_q` maps
`(V_q, V_q ∖ S_q)` to `(ℝᵐ, ℝᵐ ∖ {0})`
(`TauCeti.MorseOrientation.BandCellChoice.negativeCoordPairMap`). The normal-slice map of the
narrow band, `ρ'_q : Hₘ(M_{c+ε}, M_{c-ε}) ⟶ Hₘ(ℝᵐ, ℝᵐ ∖ {0})`
(`TauCeti.MorseOrientation.BandCellChoice.symmetricBandNormalSliceMap`), is the inclusion
`(M_{c+ε}, M_{c-ε}) ⟶ (M_{c+ε}, M_{c+ε} ∖ S_q)`, the inverse of the excision, and `ν_q`. The
normal-slice map `ρ_q : Hₘ(M_b, M_a) ⟶ Hₘ(ℝᵐ, ℝᵐ ∖ {0})`
(`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap`) precomposes it with Tau Ceti's
identification `TauCeti.singularHomologySublevelPairIsoSymmetricBand` of `Hₘ(M_b, M_a)` with
`Hₘ(M_{c+ε}, M_{c-ε})`, for a smooth `f` whose band `f⁻¹[a, b]` is compact with its critical
points on the level `c`.

The cells of the band are defined in `Hₘ(M_b, M_{c-ε})`
(`TauCeti.MorseOrientation.bandCellMap`), so `ρ_q` is also read there. The inclusion
`(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_{c-ε})` induces an isomorphism on homology
(`TauCeti.MorseOrientation.isIso_singularHomologyMap_bandUpperInclusion`), and
`σ_q : Hₘ(M_b, M_{c-ε}) ⟶ Hₘ(ℝᵐ, ℝᵐ ∖ {0})`
(`TauCeti.MorseOrientation.BandCellChoice.upperBandNormalSliceMap`) is its inverse followed by
`ρ'_q`. Then `ρ_q` is the map of the inclusion `(M_b, M_a) ⟶ (M_b, M_{c-ε})` followed by `σ_q`
(`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_eq_comp`), since Tau Ceti's
identification, followed by the map of `(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_{c-ε})`, is the map of
`(M_b, M_a) ⟶ (M_b, M_{c-ε})`
(`TauCeti.singularHomologySublevelPairIsoSymmetricBand_hom_comp_singularHomologyMap`, in
`SymplecticGeometry/Geometry/Manifold/Morse/SublevelBoundary/BandCells.lean`). On the map of the
cell of a critical point `q'`, `σ_q` is the characteristic map of that cell into
`(M_{c+ε}, M_{c-ε})` followed by `ρ'_q`
(`TauCeti.MorseOrientation.BandCellChoice.bandCellMap_comp_upperBandNormalSliceMap`).

The normal-slice map of `q` does not see the cells of the other critical points: for `q' ≠ q` of
index `m` on the level `c`, the characteristic map of the cell of `q'` takes its values in the
source of `D.chart q'`
(`TauCeti.MorseOrientation.bandCellCharacteristicMap_fst_apply_mem_chart_source`), which misses
the source of `D.chart q` and so `S_q`
(`TauCeti.MorseOrientation.BandCellChoice.disjoint_stableDisc_chart_source_of_ne`). Its
composite with the inclusion into `(M_{c+ε}, M_{c+ε} ∖ S_q)` then factors through
`M_{c+ε} ∖ S_q` (`TopPair.codRestrict_comp_ofSubset_map`) and is zero on homology, and `ρ_q` sends
the class of the cell of `q'` to `0`
(`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_bandCellClass_of_ne`). The argument is
that of Tau Ceti's
`TauCeti.ι_cellularChainGroupIso_inv_comp_singularHomologyMap_skeletonPairToComplSingleton_of_ne`
for the cells of a CW complex.

## The normal-slice map on the cell of the critical point

The cell of `q` itself lies in `V_q`, and its boundary sphere, which goes into `M_{c-ε}`, misses
`S_q`; so its characteristic map is a map of pairs `(Dᵐ, ∂Dᵐ) ⟶ (V_q, V_q ∖ S_q)`
(`TauCeti.MorseOrientation.BandCellChoice.bandCellToStableDiscNeighborhood`). Followed by `ν_q`,
it is `w ↦ √ε • w`: the inclusion `(Dᵐ, ∂Dᵐ) ⟶ (ℝᵐ, ℝᵐ ∖ {0})` of Tau Ceti's
`TauCeti.diskBoundaryPairToComplZero` followed by the dilation by `√ε`, a linear map of positive
determinant, which acts as the identity on `Hₘ(ℝᵐ, ℝᵐ ∖ {0})` by Tau Ceti's
`TauCeti.singularHomologyMap_continuousLinearMap_compl_zero`. Hence the characteristic map of the
cell of `q`, followed by `ρ'_q`, induces the map of that inclusion on homology, with any
coefficients
(`BandCellChoice.singularHomologyMap_bandCellCharacteristicMap_comp_symmetricBandNormalSliceMap`),
and `ρ_q` sends the class of the cell of `q` to the image of `TauCeti.diskFundamentalClass m`
under the inclusion (`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_bandCellClass_self`).
Against the generator of the target this is the sign `+1`. For `m = 0` the image is the class
of the point `0` of `ℝ⁰`
(`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_bandCellClass_self_zero`, by
`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero`).
For `m = n + 1` it is the generator `(TauCeti.stdULiftLocalHomologyIso _ n).inv 1` of
`Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0}; ℤ)` of Tau Ceti's standard local orientation
(`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_bandCellClass_self_succ`, by
`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ`). Measured
instead against the image of the coordinate disc class `TauCeti.uliftIntCoordinateDiskClass`, the
sign is `(-1) ^ (m (m + 1) / 2)`, which is `-1` for `m ≡ 1, 2 (mod 4)`: by
`TauCeti.diskFundamentalClass_eq_smul_uliftIntCoordinateDiskClass`,
`TauCeti.diskFundamentalClass m` is that multiple of the coordinate disc class. This is the
local degree computation of Hatcher (§2.2): the cell of `q` meets the normal slice of `S_q` once,
transversally, and there it is a dilation in the coordinates of `ν_q`.

## The coefficient of a critical point

Together, the two computations above read the coefficients of the oriented cell basis
`TauCeti.MorseOrientation.bandCellEquiv` off the normal-slice maps. The basis vector of `q'` is
`normalizedSign q'` times the class of the cell of `q'`, so for every class `x` of
`Hₘ(M_b, M_a; ℤ)`, `ρ_q x` is the coefficient of `q` in `x`, times `normalizedSign q`, times the
image of `TauCeti.diskFundamentalClass m`
(`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_eq_bandCellEquiv_smul`, with the forms
`normalSliceMap_eq_bandCellEquiv_smul_zero` and `normalSliceMap_eq_bandCellEquiv_smul_succ` for
the two generators above). For `m = n + 1`, inverting Tau Ceti's standard local orientation gives
the coefficient: it is `normalizedSign q` times the integer that
`TauCeti.stdULiftLocalHomologyIso` assigns to `ρ_q x`
(`TauCeti.MorseOrientation.BandCellChoice.bandCellEquiv_apply_eq_normalizedSign_mul`), since the
sign squares to `1`. The argument is that of Tau Ceti's
`TauCeti.singularHomologyMap_skeletonPairToComplSingleton_eq_repr_smul` and
`TauCeti.cellularChainBasis_repr_eq_inv_cellLocalClass` for the cellular chains of a CW complex:
both sides are linear, and they agree on the basis vectors.

The coefficients are any object of an abelian category with coproducts indexed by the universe
`u` of `M`, such as the `ModuleCat.of ℤ (ULift.{u} ℤ)` of
`SymplecticGeometry/Geometry/Manifold/Morse/SublevelBoundary/CellBasis.lean`. Singular homology
compares spaces of one universe, so `ℝᵐ` is taken as `EuclideanSpace ℝ (ULift.{u} (Fin m))`, a
real inner product space in the universe `u`, as in Tau Ceti's
`TauCeti.diskBoundaryPairToComplZero`: Tau Ceti's local homology of a normed space applies to it
as it stands, and it is linearly isometric to `EuclideanSpace ℝ (Fin m)` by
`LinearIsometryEquiv.piLpCongrLeft`, in the same universe when `u = 0`. For `m = 0` the subspace
`ℝ⁰ ∖ {0}` is empty, and the target is `H₀` of a point.

Milnor (§7) counts the boundary of the cellular chain complex of a Morse function by intersecting
the left-hand (descending) sphere of one critical point with the right-hand (ascending) disc of
another. `S_q` is the part of the right-hand disc of `q` that lies in the chart and below the level
`c + ε`: along it `f` increases from `c`.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Cambridge University Press, 2002,
  §2.1 (excision), §2.2 (local degree).
-/

public section

noncomputable section

open Set Metric Module
open scoped Manifold

universe u v w

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [FiniteDimensional ℝ E] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {𝔬 : MorseOrientation f X} {a b c : ℝ}

namespace MorseOrientation

variable (𝔬) {m : ℕ}

/-- The map `ν_q : M → ℝᵐ` of a critical point `q` of index `m` on the level `c`: the first `m`
normalized coordinates of the Morse chart `𝔬.chart q` (`TauCeti.MorseChart.normalizedChartTake`),
the coordinates of negative weight. It is meaningful on the source of the chart. -/
def negativeCoord
    (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) : M → EuclideanSpace ℝ (Fin m) :=
  (𝔬.chart q.val).normalizedChartTake (q.property ▸ manifoldMorseIndex_le_finrank)

variable (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
  manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m})

theorem negativeCoord_def :
    𝔬.negativeCoord q =
      (𝔬.chart q.val).normalizedChartTake (q.property ▸ manifoldMorseIndex_le_finrank) :=
  (rfl)

/-- `ν_q` vanishes at the critical point `q`, the centre of the chart. -/
@[simp]
theorem negativeCoord_self : 𝔬.negativeCoord q q = 0 := by
  rw [negativeCoord_def, MorseChart.normalizedChartTake_self]

end MorseOrientation

namespace MorseOrientation.BandCellChoice

variable (D : 𝔬.BandCellChoice a b c) {m : ℕ}
  (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
    manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m})

theorem negativeCoord_apply (y : M) (j : Fin m) :
    𝔬.negativeCoord q y j =
      D.chart q.val y (Fin.castLE (q.property ▸ manifoldMorseIndex_le_finrank) j) := by
  rw [negativeCoord_def, MorseChart.normalizedChartTake_apply, coe_chart]

/-- `ν_q` is the first `m` coordinates of the chart `D.chart q`. -/
theorem negativeCoord_eq_take (y : M) :
    𝔬.negativeCoord q y =
      EuclideanSpace.take (q.property ▸ manifoldMorseIndex_le_finrank) (D.chart q.val y) := by
  rw [negativeCoord_def, MorseChart.normalizedChartTake_def, coe_chart]

/-- `ν_q` vanishes at `y` exactly when the first `m` coordinates of `D.chart q` vanish at `y`. -/
theorem negativeCoord_eq_zero_iff {y : M} :
    𝔬.negativeCoord q y = 0 ↔ ∀ j : Fin (finrank ℝ E), j.val < m → D.chart q.val y j = 0 := by
  rw [negativeCoord_def, MorseChart.normalizedChartTake_eq_zero_iff, coe_chart]

/-- `ν_q` is continuous on the source of the chart. -/
theorem continuousOn_negativeCoord : ContinuousOn (𝔬.negativeCoord q) (D.chart q.val).source := by
  rw [negativeCoord_def, chart_source]
  exact ((𝔬.chart q.val).continuousOn_normalizedChartTake _).mono inter_subset_left

/-- Where `ν_q` vanishes on the source of the chart, `f` is `c` plus the square of the norm of the
chart. -/
theorem apply_eq_add_norm_sq {y : M} (hy : y ∈ (D.chart q.val).source)
    (h0 : 𝔬.negativeCoord q y = 0) : f y = c + ‖D.chart q.val y‖ ^ 2 := by
  rw [chart_source] at hy
  rw [negativeCoord_def] at h0
  rw [coe_chart, (𝔬.chart q.val).apply_eq_add_norm_sq_of_normalizedChartTake_eq_zero _ q.property
    hy.1 h0, q.val.property]

/-- The **stable disc** `S_q` of a critical point `q` of index `m` on the level `c`: the points of
the source of `D.chart q` where `ν_q` vanishes and the chart has norm at most `√ε`. -/
def stableDisc : Set M :=
  {y ∈ (D.chart q.val).source | 𝔬.negativeCoord q y = 0 ∧ ‖D.chart q.val y‖ ≤ √D.ε}

theorem mem_stableDisc_iff {y : M} :
    y ∈ D.stableDisc q ↔
      y ∈ (D.chart q.val).source ∧ 𝔬.negativeCoord q y = 0 ∧ ‖D.chart q.val y‖ ≤ √D.ε :=
  Iff.rfl

/-- Let `w` be a vector of the closed ball of radius `√(2ε)` whose first `m` coordinates vanish.
Then the inverse of the chart `D.chart q` sends `w` to a point of the chart source, which the
chart sends back to `w`, and at which `ν_q` vanishes. -/
theorem chart_symm_mem_source_and_negativeCoord_eq_zero
    {w : EuclideanSpace ℝ (Fin (finrank ℝ E))} (hw : w ∈ closedBall 0 √(2 * D.ε))
    (hw0 : EuclideanSpace.take (q.property ▸ manifoldMorseIndex_le_finrank) w = 0) :
    (D.chart q.val).toPartialEquiv.symm w ∈ (D.chart q.val).source ∧
      D.chart q.val ((D.chart q.val).toPartialEquiv.symm w) = w ∧
      𝔬.negativeCoord q ((D.chart q.val).toPartialEquiv.symm w) = 0 := by
  have ht := D.closedBall_subset_chart_target q.val hw
  have hw' := (D.chart q.val).toPartialEquiv.right_inv ht
  exact ⟨(D.chart q.val).toPartialEquiv.map_target ht, hw',
    by rw [D.negativeCoord_eq_take q, hw', hw0]⟩

/-- The stable disc is the image, under the inverse of the chart, of the closed disc of radius
`√ε` in the coordinates of positive weight, those whose first `m` coordinates vanish. -/
theorem stableDisc_eq_image :
    D.stableDisc q = (D.chart q.val).toPartialEquiv.symm ''
      (closedBall 0 √D.ε ∩
        EuclideanSpace.take (q.property ▸ manifoldMorseIndex_le_finrank) ⁻¹' {0}) := by
  ext y
  constructor
  · rintro ⟨hy, h0, hr⟩
    exact ⟨D.chart q.val y,
      ⟨mem_closedBall_zero_iff.2 hr, mem_preimage.2 (mem_singleton_iff.2
        ((D.negativeCoord_eq_take q y).symm.trans h0))⟩,
      (D.chart q.val).toPartialEquiv.left_inv hy⟩
  · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
    obtain ⟨hs, hv', h0⟩ := D.chart_symm_mem_source_and_negativeCoord_eq_zero q
      (closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith [D.ε_pos])) hv)
      (mem_singleton_iff.1 (mem_preimage.1 hv0))
    exact ⟨hs, h0, by rw [hv']; exact mem_closedBall_zero_iff.1 hv⟩

/-- The stable disc is compact. -/
theorem isCompact_stableDisc : IsCompact (D.stableDisc q) := by
  rw [stableDisc_eq_image]
  exact ((isCompact_closedBall _ _).inter_right
    (isClosed_singleton.preimage (EuclideanSpace.continuous_take _))).image_of_continuousOn
    ((D.chart q.val).toOpenPartialHomeomorph.continuousOn_symm.mono
      (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
        (D.closedBall_subset_chart_target q.val)))

/-- The stable disc is closed, `M` being Hausdorff. -/
theorem isClosed_stableDisc [T2Space M] : IsClosed (D.stableDisc q) :=
  (D.isCompact_stableDisc q).isClosed

/-- The critical point `q` lies on its stable disc. -/
theorem self_mem_stableDisc : (q : M) ∈ D.stableDisc q := by
  refine ⟨D.mem_chart_source q.val, 𝔬.negativeCoord_self q, ?_⟩
  rw [coe_chart, MorseChart.normalizedChart_apply_self, norm_zero]
  exact Real.sqrt_nonneg _

/-- On the stable disc, `f ≥ c`. -/
theorem le_apply_of_mem_stableDisc {y : M} (hy : y ∈ D.stableDisc q) : c ≤ f y := by
  rw [D.apply_eq_add_norm_sq q hy.1 hy.2.1]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- On the stable disc, `f ≤ c + ε`. -/
theorem apply_le_of_mem_stableDisc {y : M} (hy : y ∈ D.stableDisc q) : f y ≤ c + D.ε := by
  rw [D.apply_eq_add_norm_sq q hy.1 hy.2.1]
  have := pow_le_pow_left₀ (norm_nonneg _) hy.2.2 2
  rw [Real.sq_sqrt D.ε_pos.le] at this
  linarith

/-- The stable disc lies in `M_{c+ε}`. -/
theorem stableDisc_subset_sublevel : D.stableDisc q ⊆ {y | f y ≤ c + D.ε} :=
  fun _ hy ↦ D.apply_le_of_mem_stableDisc q hy

/-- The stable disc misses every sublevel `M_t` with `t < c`. -/
theorem disjoint_stableDisc_sublevel {t : ℝ} (ht : t < c) :
    Disjoint (D.stableDisc q) {y | f y ≤ t} :=
  disjoint_left.2 fun _ hy hyt ↦ (ht.trans_le (D.le_apply_of_mem_stableDisc q hy)).not_ge hyt

/-- The stable disc misses `M_{c-ε}`. -/
theorem disjoint_stableDisc_sublevel_sub_ε : Disjoint (D.stableDisc q) {y | f y ≤ c - D.ε} :=
  D.disjoint_stableDisc_sublevel q (sub_lt_self c D.ε_pos)

/-- The stable disc misses `M_a`. -/
theorem disjoint_stableDisc_sublevel_lower : Disjoint (D.stableDisc q) {y | f y ≤ a} :=
  D.disjoint_stableDisc_sublevel q (D.le_sub_ε.trans_lt (sub_lt_self c D.ε_pos))

/-- The stable disc of `q` misses the source of the chart of any other critical point `q'` of index
`m` on the level `c`. -/
theorem disjoint_stableDisc_chart_source_of_ne
    {q' : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}} (hq : q' ≠ q) :
    Disjoint (D.stableDisc q) (D.chart q'.val).source :=
  (D.pairwise_disjoint_chart_source fun h ↦ hq (Subtype.ext h)).symm.mono_left
    fun _ hy ↦ ((D.mem_stableDisc_iff q).1 hy).1

/-- The neighbourhood `V_q` of the stable disc in `M_{c+ε}`: the points of the source of
`D.chart q` with `f ≤ c + ε` that the chart sends into the open ball of radius `√(2ε)`. -/
def stableDiscNeighborhood : Set M :=
  {y ∈ (D.chart q.val).source | f y ≤ c + D.ε ∧ D.chart q.val y ∈ ball 0 √(2 * D.ε)}

theorem mem_stableDiscNeighborhood_iff {y : M} :
    y ∈ D.stableDiscNeighborhood q ↔ y ∈ (D.chart q.val).source ∧ f y ≤ c + D.ε ∧
      D.chart q.val y ∈ ball 0 √(2 * D.ε) :=
  Iff.rfl

/-- The neighbourhood of the stable disc lies in `M_{c+ε}`. -/
theorem stableDiscNeighborhood_subset_sublevel :
    D.stableDiscNeighborhood q ⊆ {y | f y ≤ c + D.ε} :=
  fun _ hy ↦ hy.2.1

/-- The neighbourhood of the stable disc is open in the subspace `M_{c+ε}`. -/
theorem isOpen_stableDiscNeighborhood :
    IsOpen ((↑) ⁻¹' D.stableDiscNeighborhood q : Set {y | f y ≤ c + D.ε}) := by
  have hW : IsOpen ((D.chart q.val).source ∩ D.chart q.val ⁻¹' ball 0 √(2 * D.ε)) :=
    (D.chart q.val).toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball
  convert hW.preimage continuous_subtypeVal using 1
  ext ⟨y, hy⟩
  simp only [mem_preimage, mem_inter_iff, mem_stableDiscNeighborhood_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hy, h.2⟩⟩

/-- The neighbourhood contains the stable disc. -/
theorem stableDisc_subset_stableDiscNeighborhood :
    D.stableDisc q ⊆ D.stableDiscNeighborhood q := by
  intro y hy
  refine ⟨hy.1, D.apply_le_of_mem_stableDisc q hy, mem_ball_zero_iff.2 (hy.2.2.trans_lt ?_)⟩
  exact Real.sqrt_lt_sqrt D.ε_pos.le (by linarith [D.ε_pos])

/-- **The neighbourhood meets the zero set of `ν_q` exactly in the stable disc.** -/
theorem stableDiscNeighborhood_inter_preimage_zero :
    D.stableDiscNeighborhood q ∩ 𝔬.negativeCoord q ⁻¹' {0} = D.stableDisc q := by
  refine Subset.antisymm (fun y ⟨hy, h0⟩ ↦ ⟨hy.1, h0, ?_⟩) fun y hy ↦
    ⟨D.stableDisc_subset_stableDiscNeighborhood q hy, hy.2.1⟩
  have h := hy.2.1
  rw [D.apply_eq_add_norm_sq q hy.1 h0] at h
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- For a critical point of index `0`, the neighbourhood is the stable disc. -/
theorem stableDiscNeighborhood_eq_stableDisc_of_eq_zero (hm : m = 0) :
    D.stableDiscNeighborhood q = D.stableDisc q := by
  subst hm
  have h : 𝔬.negativeCoord q ⁻¹' {0} = univ :=
    eq_univ_of_forall fun y ↦ Subsingleton.elim (𝔬.negativeCoord q y) 0
  rw [← D.stableDiscNeighborhood_inter_preimage_zero q, h, inter_univ]

/-- For a critical point of index `dim M`, the stable disc is the point itself. -/
theorem stableDisc_eq_singleton_of_eq_finrank (hm : m = finrank ℝ E) :
    D.stableDisc q = {(q.val : M)} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 (D.self_mem_stableDisc q))
  have hy0 : D.chart q.val y = 0 := by
    ext j
    exact (D.negativeCoord_eq_zero_iff q).1 hy.2.1 j (hm ▸ j.isLt)
  have hs := hy.1
  rw [chart_source] at hs
  rw [coe_chart] at hy0
  exact ((𝔬.chart q.val).normalizedChart_eq_zero_iff hs.1).1 hy0

/-! ### The normal-slice map on the homology of the band -/

section NormalSlice

open CategoryTheory Limits TopPair
open scoped ContDiff

variable {A : Type v} [Category.{w} A] [HasCoproducts.{u} A] [Abelian A] (R : A)

/-- The pair `(M_{c+ε}, M_{c+ε} ∖ S_q)` of the sublevel `M_{c+ε}` and the complement of the stable
disc in it. -/
abbrev complStableDiscPair : TopPair.{u} :=
  ofSubset (X := TopCat.of {y | f y ≤ c + D.ε}) ((↑) ⁻¹' D.stableDisc q)ᶜ

/-- The pair `(V_q, V_q ∖ S_q)` of the neighbourhood of the stable disc in `M_{c+ε}` and the
complement of the stable disc in it. -/
abbrev stableDiscNeighborhoodPair : TopPair.{u} :=
  interPair (X := TopCat.of {y | f y ≤ c + D.ε}) ((↑) ⁻¹' D.stableDiscNeighborhood q)
    ((↑) ⁻¹' D.stableDisc q)ᶜ

/-- The inclusion `(M_{c+ε}, M_{c-ε}) ⟶ (M_{c+ε}, M_{c+ε} ∖ S_q)`: the stable disc misses
`M_{c-ε}`. -/
def sublevelPairToComplStableDisc :
    sublevelPair f D.sub_ε_le_add_ε ⟶
      D.complStableDiscPair q :=
  (ofSubsetPreimageValIso _).inv ≫ ofSubsetMap (𝟙 _) fun _ hy hS ↦
    disjoint_left.1 (D.disjoint_stableDisc_sublevel_sub_ε q) hS hy

@[simp]
theorem sublevelPairToComplStableDisc_fst_apply (y : (sublevelPair f D.sub_ε_le_add_ε).fst) :
    Hom.fst (D.sublevelPairToComplStableDisc q) y = y := by
  rw [sublevelPairToComplStableDisc, Hom.fst_comp, ConcreteCategory.comp_apply,
    ofSubsetPreimageValIso_inv_fst_apply]
  exact (ofSubsetMap_fst_apply _ _ y).trans (ConcreteCategory.id_apply _)

/-- The map `ν_q : (V_q, V_q ∖ S_q) ⟶ (ℝᵐ, ℝᵐ ∖ {0})` of the first `m` coordinates of the chart at
`q`. It maps `V_q ∖ S_q` into `ℝᵐ ∖ {0}`, since `V_q` meets the zero set of `ν_q` only in `S_q`.
The target is `EuclideanSpace ℝ (ULift (Fin m))`, the Euclidean space of the universe of `M`, as
in Tau Ceti's `TauCeti.diskBoundaryPairToComplZero`; its coordinates are those of `ν_q`. -/
def negativeCoordPairMap :
    D.stableDiscNeighborhoodPair q ⟶
      ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin m))))) :=
  ofSubsetMap
    (TopCat.ofHom ⟨fun z ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.ulift.{u}.symm : Fin m ≃ ULift.{u} (Fin m)) (𝔬.negativeCoord q z.val.val),
      (LinearIsometryEquiv.continuous _).comp ((D.continuousOn_negativeCoord q).comp_continuous
        (f := fun z : ((↑) ⁻¹' D.stableDiscNeighborhood q : Set {y | f y ≤ c + D.ε}) ↦
          (z.val.val : M)) (by fun_prop) fun z ↦ z.property.1)⟩)
    fun z hz h0 ↦ hz <| by
      rw [← D.stableDiscNeighborhood_inter_preimage_zero q]
      refine ⟨z.property, ?_⟩
      simpa only [TopCat.hom_ofHom, ContinuousMap.coe_mk, mem_singleton_iff, mem_preimage,
        LinearIsometryEquiv.map_eq_zero_iff] using h0

theorem negativeCoordPairMap_fst_apply_ofLp
    (z : (D.stableDiscNeighborhoodPair q).fst) (j : ULift.{u} (Fin m)) :
    (Hom.fst (D.negativeCoordPairMap q) z : EuclideanSpace ℝ (ULift.{u} (Fin m))).ofLp j =
      𝔬.negativeCoord q z.val.val j.down := by
  rw [negativeCoordPairMap]
  refine (congrArg (fun v : EuclideanSpace ℝ (ULift.{u} (Fin m)) ↦ v.ofLp j)
    (ofSubsetMap_fst_apply _ _ z)).trans ?_
  simp

/-! ### The cell of the critical point in the normal slice -/

/-- **`ν_q` on the cell of `q`**: the characteristic map of the cell of `q`, followed by `ν_q`, is
the dilation `w ↦ √ε • w` of the unit disc. -/
theorem negativeCoord_bandCellCharacteristicMap (w : TopCat.disk.{u} m) :
    𝔬.negativeCoord q (Hom.fst (bandCellCharacteristicMap D m q) w).val =
      √D.ε • (w.down : EuclideanSpace ℝ (Fin m)) := by
  ext j
  rw [negativeCoord_apply, chart_bandCellCharacteristicMap_fst_apply, PiLp.smul_apply,
    PiLp.smul_apply, EuclideanSpace.piLpExtendByZero_castLEEmb_apply_castLE]

/-- The cell of `q` lies in the neighbourhood `V_q` of the stable disc: in the chart it has norm at
most `√ε < √(2ε)`. -/
theorem bandCellCharacteristicMap_mem_stableDiscNeighborhood (w : TopCat.disk.{u} m) :
    (Hom.fst (bandCellCharacteristicMap D m q) w).val ∈ D.stableDiscNeighborhood q := by
  refine ⟨bandCellCharacteristicMap_fst_apply_mem_chart_source D m q w,
    (Hom.fst (bandCellCharacteristicMap D m q) w).property, ?_⟩
  rw [chart_bandCellCharacteristicMap_fst_apply, mem_ball_zero_iff, norm_smul,
    LinearIsometry.norm_map, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hw : ‖(w.down : EuclideanSpace ℝ (Fin m))‖ ≤ 1 := mem_closedBall_zero_iff.1 w.down.property
  calc √D.ε * ‖(w.down : EuclideanSpace ℝ (Fin m))‖ ≤ √D.ε :=
        mul_le_of_le_one_right (Real.sqrt_nonneg _) hw
    _ < √(2 * D.ε) := Real.sqrt_lt_sqrt D.ε_pos.le (by linarith [D.ε_pos])

/-- The characteristic map of the cell of `q` sends the boundary sphere off the stable disc: it
sends it into `M_{c-ε}`, while `f ≥ c` on the stable disc. -/
theorem bandCellCharacteristicMap_notMem_stableDisc {x : (diskBoundaryPair.{u} m).fst}
    (hx : x ∈ range (diskBoundaryPair.{u} m).map) :
    (Hom.fst (bandCellCharacteristicMap D m q) x).val ∉ D.stableDisc q := by
  obtain ⟨s, rfl⟩ := hx
  intro h
  have h1 := D.le_apply_of_mem_stableDisc q h
  rw [← Hom.w_apply] at h1
  have h4 : f (Hom.snd (bandCellCharacteristicMap D m q) s).val ≤ c - D.ε :=
    (Hom.snd (bandCellCharacteristicMap D m q) s).property
  linarith [D.ε_pos, h1.trans h4]

/-- The characteristic map of the cell of `q`, as a map of pairs
`(Dᵐ, ∂Dᵐ) ⟶ (V_q, V_q ∖ S_q)` into the neighbourhood of the stable disc. -/
def bandCellToStableDiscNeighborhood :
    diskBoundaryPair.{u} m ⟶ D.stableDiscNeighborhoodPair q :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨Hom.fst (bandCellCharacteristicMap D m q) x,
        D.bandCellCharacteristicMap_mem_stableDiscNeighborhood q x⟩,
      (Hom.fst (bandCellCharacteristicMap D m q)).hom.continuous.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun s ↦
        ⟨⟨Hom.fst (bandCellCharacteristicMap D m q) ((diskBoundaryPair.{u} m).map s),
          D.bandCellCharacteristicMap_mem_stableDiscNeighborhood q _⟩,
          D.bandCellCharacteristicMap_notMem_stableDisc q ⟨s, rfl⟩⟩,
      (((Hom.fst (bandCellCharacteristicMap D m q)).hom.continuous.comp
        (diskBoundaryPair.{u} m).map.hom.continuous).subtype_mk _).subtype_mk _⟩)
    (by ext; rfl)

theorem coe_bandCellToStableDiscNeighborhood_fst_apply (x : (diskBoundaryPair.{u} m).fst) :
    (Hom.fst (D.bandCellToStableDiscNeighborhood q) x).val =
      Hom.fst (bandCellCharacteristicMap D m q) x :=
  (rfl)

/-- The map of the cell of `q` into `(V_q, V_q ∖ S_q)`, followed by the excision map, is the
characteristic map of the cell followed by the inclusion
`(M_{c+ε}, M_{c-ε}) ⟶ (M_{c+ε}, M_{c+ε} ∖ S_q)`. -/
theorem bandCellToStableDiscNeighborhood_comp_excisionMap :
    D.bandCellToStableDiscNeighborhood q ≫ excisionMap _ _ =
      bandCellCharacteristicMap D m q ≫ D.sublevelPairToComplStableDisc q := by
  refine hom_ext_of_fst _ ?_
  ext x
  rw [Hom.fst_comp, Hom.fst_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    excisionMap_fst_apply, sublevelPairToComplStableDisc_fst_apply,
    coe_bandCellToStableDiscNeighborhood_fst_apply]

/-- **The cell of another critical point misses the stable disc.** For a critical point `q' ≠ q`
of index `m` on the level `c`, the characteristic map of the cell of `q'`, followed by the
inclusion `(M_{c+ε}, M_{c-ε}) ⟶ (M_{c+ε}, M_{c+ε} ∖ S_q)`, induces the zero map on homology: the
cell lies in the source of `D.chart q'`, which is disjoint from that of `D.chart q` and so from
`S_q`, and the map factors through `M_{c+ε} ∖ S_q`. -/
theorem singularHomologyMap_bandCellCharacteristicMap_comp_sublevelPairToComplStableDisc_of_ne
    {q' : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}} (hq : q' ≠ q) (n : ℕ) :
    TopPair.singularHomologyMap
      (bandCellCharacteristicMap D m q' ≫ D.sublevelPairToComplStableDisc q) R n = 0 :=
  singularHomologyMap_eq_zero_of_fac _ R (TopCat.codRestrict _ _ fun w ↦ by
      rw [Hom.fst_comp, ConcreteCategory.comp_apply, sublevelPairToComplStableDisc_fst_apply]
      exact disjoint_right.1 (D.disjoint_stableDisc_chart_source_of_ne q hq)
        (bandCellCharacteristicMap_fst_apply_mem_chart_source D m q' w))
    (codRestrict_comp_ofSubset_map _ _ _) n

variable [T2Space M]

/-- **Excision onto the neighbourhood of the stable disc**: the inclusion
`(V_q, V_q ∖ S_q) ⟶ (M_{c+ε}, M_{c+ε} ∖ S_q)` induces an isomorphism on relative singular
homology, since `V_q` is open in `M_{c+ε}` and contains the closed set `S_q`. -/
def stableDiscExcisionIso (n : ℕ) :
    (D.stableDiscNeighborhoodPair q).singularHomology R n ≅
      (D.complStableDiscPair q).singularHomology R n :=
  singularHomologyExcisionIso R (X := TopCat.of {y | f y ≤ c + D.ε})
    (interior_union_interior_compl_eq_univ (D.isOpen_stableDiscNeighborhood q)
      ((D.isClosed_stableDisc q).preimage continuous_subtypeVal)
      (preimage_mono (D.stableDisc_subset_stableDiscNeighborhood q))) n

theorem stableDiscExcisionIso_def (n : ℕ) :
    D.stableDiscExcisionIso q R n =
      singularHomologyExcisionIso R (X := TopCat.of {y | f y ≤ c + D.ε})
        (interior_union_interior_compl_eq_univ (D.isOpen_stableDiscNeighborhood q)
          ((D.isClosed_stableDisc q).preimage continuous_subtypeVal)
          (preimage_mono (D.stableDisc_subset_stableDiscNeighborhood q))) n :=
  (rfl)

theorem stableDiscExcisionIso_hom (n : ℕ) :
    (D.stableDiscExcisionIso q R n).hom = TopPair.singularHomologyMap (excisionMap _ _) R n :=
  singularHomologyExcisionIso_hom R _ n

/-- The **normal-slice map of the narrow band**
`ρ'_q : Hₘ(M_{c+ε}, M_{c-ε}) ⟶ Hₘ(ℝᵐ, ℝᵐ ∖ {0})` of a critical point `q` of index `m` on the
level `c`: the inclusion `(M_{c+ε}, M_{c-ε}) ⟶ (M_{c+ε}, M_{c+ε} ∖ S_q)`, the inverse of the
excision onto `(V_q, V_q ∖ S_q)`, and `ν_q`. For `m = 0` the target is `H₀` of the pair
`(ℝ⁰, ∅)`. -/
def symmetricBandNormalSliceMap :
    (sublevelPair f D.sub_ε_le_add_ε).singularHomology R m ⟶
      (ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin m)))))).singularHomology
        R m :=
  TopPair.singularHomologyMap (D.sublevelPairToComplStableDisc q) R m ≫
    (D.stableDiscExcisionIso q R m).inv ≫
      TopPair.singularHomologyMap (D.negativeCoordPairMap q) R m

theorem symmetricBandNormalSliceMap_def :
    D.symmetricBandNormalSliceMap q R =
      TopPair.singularHomologyMap (D.sublevelPairToComplStableDisc q) R m ≫
        (D.stableDiscExcisionIso q R m).inv ≫
          TopPair.singularHomologyMap (D.negativeCoordPairMap q) R m :=
  (rfl)

/-- `ρ'_q` through a lift to the neighbourhood: if `g : Hₘ(M_{c+ε}, M_{c-ε}) ⟶ Hₘ(V_q, V_q ∖ S_q)`
followed by the excision is the map of the inclusion
`(M_{c+ε}, M_{c-ε}) ⟶ (M_{c+ε}, M_{c+ε} ∖ S_q)`, then `ρ'_q` is `g` followed by the map of
`ν_q`. -/
theorem symmetricBandNormalSliceMap_eq_comp
    (g : (sublevelPair f D.sub_ε_le_add_ε).singularHomology R m ⟶
      (D.stableDiscNeighborhoodPair q).singularHomology R m)
    (hg : g ≫ TopPair.singularHomologyMap (excisionMap _ _) R m =
      TopPair.singularHomologyMap (D.sublevelPairToComplStableDisc q) R m) :
    D.symmetricBandNormalSliceMap q R =
      g ≫ TopPair.singularHomologyMap (D.negativeCoordPairMap q) R m := by
  rw [symmetricBandNormalSliceMap_def, ← hg, ← stableDiscExcisionIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- **`ρ'_q` on the cell of `q`**: the characteristic map of the cell of `q` into
`(M_{c+ε}, M_{c-ε})`, followed by the normal-slice map `ρ'_q` of the narrow band, induces on
homology the map of the inclusion `(Dᵐ, ∂Dᵐ) ⟶ (ℝᵐ, ℝᵐ ∖ {0})`, with any coefficients. -/
theorem singularHomologyMap_bandCellCharacteristicMap_comp_symmetricBandNormalSliceMap :
    TopPair.singularHomologyMap (bandCellCharacteristicMap D m q) R m ≫
        D.symmetricBandNormalSliceMap q R =
      TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} m) R m := by
  -- Followed by `ν_q`, the cell of `q` is the inclusion of the disc pair followed by the dilation
  -- `L = √ε • id` of `(ℝᵐ, ℝᵐ ∖ {0})`, which acts on homology by the sign of its determinant.
  set L := √D.ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (ULift.{u} (Fin m)))
  have hε : 0 < √D.ε := Real.sqrt_pos.2 D.ε_pos
  have hL : MapsTo L {0}ᶜ {0}ᶜ := fun v hv h ↦
    hv <| by simpa [L, hε.ne'] using h
  have hdet : 0 < L.det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
    exact pow_pos hε _
  have hfac : D.bandCellToStableDiscNeighborhood q ≫ D.negativeCoordPairMap q =
      diskBoundaryPairToComplZero.{u} m ≫
        ofSubsetMap (TopCat.ofHom (ContinuousMap.ofClass L)) hL := by
    refine hom_ext_of_fst _ ?_
    ext x
    refine PiLp.ext fun j ↦ ?_
    rw [Hom.fst_comp, Hom.fst_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      negativeCoordPairMap_fst_apply_ofLp, coe_bandCellToStableDiscNeighborhood_fst_apply,
      negativeCoord_bandCellCharacteristicMap]
    refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (ULift.{u} (Fin m)) ↦ v.ofLp j)
      (ofSubsetMap_fst_apply _ hL _)).symm
    simp [L, ← diskBoundaryPairToComplZero_fst_apply_ofLp]
  rw [symmetricBandNormalSliceMap_def, ← Category.assoc, ← TopPair.singularHomologyMap_comp,
    ← bandCellToStableDiscNeighborhood_comp_excisionMap, TopPair.singularHomologyMap_comp,
    ← stableDiscExcisionIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← TopPair.singularHomologyMap_comp, hfac, TopPair.singularHomologyMap_comp,
    singularHomologyMap_continuousLinearMap_compl_zero, sign_pos hdet, SignType.coe_one, one_smul,
    Category.comp_id]

/-- **`ρ'_q` kills the cells of the other critical points**: for a critical point `q' ≠ q` of
index `m` on the level `c`, the map induced by the characteristic map of the cell of `q'`,
followed by `ρ'_q`, is zero. -/
theorem singularHomologyMap_bandCellCharacteristicMap_comp_symmetricBandNormalSliceMap_of_ne
    {q' : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}} (hq : q' ≠ q) :
    TopPair.singularHomologyMap (bandCellCharacteristicMap D m q') R m ≫
        D.symmetricBandNormalSliceMap q R = 0 := by
  rw [symmetricBandNormalSliceMap_def, ← Category.assoc, ← TopPair.singularHomologyMap_comp,
    D.singularHomologyMap_bandCellCharacteristicMap_comp_sublevelPairToComplStableDisc_of_ne q R hq,
    zero_comp]

variable [IsManifold 𝓘(ℝ, E) ∞ M] (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
  (hcompact : IsCompact (f ⁻¹' Icc a b))
  (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c)

/-- The **normal-slice map** `ρ_q : Hₘ(M_b, M_a) ⟶ Hₘ(ℝᵐ, ℝᵐ ∖ {0})` of a critical point `q` of
index `m` on the level `c`: the identification `Hₘ(M_b, M_a) ≅ Hₘ(M_{c+ε}, M_{c-ε})` of Tau Ceti's
`TauCeti.singularHomologySublevelPairIsoSymmetricBand`, followed by the normal-slice map `ρ'_q`
of the narrow band (`TauCeti.MorseOrientation.BandCellChoice.symmetricBandNormalSliceMap`). -/
def normalSliceMap :
    (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology R m ⟶
      (ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin m)))))).singularHomology
        R m :=
  (singularHomologySublevelPairIsoSymmetricBand hfs (by linarith [D.le_sub_ε, D.ε_pos])
      (by linarith [D.add_ε_le, D.ε_pos]) hcompact hcrit D.ε_pos D.ε_le R m).hom ≫
    D.symmetricBandNormalSliceMap q R

/-- **The factorisation of the normal-slice map** through the narrow band: `ρ_q` is the
identification `Hₘ(M_b, M_a) ≅ Hₘ(M_{c+ε}, M_{c-ε})` followed by `ρ'_q`. -/
theorem normalSliceMap_def :
    D.normalSliceMap q R hfs hcompact hcrit =
      (singularHomologySublevelPairIsoSymmetricBand hfs (by linarith [D.le_sub_ε, D.ε_pos])
        (by linarith [D.add_ε_le, D.ε_pos]) hcompact hcrit D.ε_pos D.ε_le R m).hom ≫
        D.symmetricBandNormalSliceMap q R :=
  (rfl)

/-- The **normal-slice map of the band above `M_{c-ε}`**,
`σ_q : Hₘ(M_b, M_{c-ε}) ⟶ Hₘ(ℝᵐ, ℝᵐ ∖ {0})`, of a critical point `q` of index `m` on the level
`c`: the inverse of the isomorphism induced by the inclusion `(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_{c-ε})`
(`TauCeti.MorseOrientation.isIso_singularHomologyMap_bandUpperInclusion`), followed
by the normal-slice map `ρ'_q` of the narrow band. -/
def upperBandNormalSliceMap :
    (sublevelPair f D.sub_ε_le).singularHomology R m ⟶
      (ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin m)))))).singularHomology
        R m :=
  haveI := isIso_singularHomologyMap_bandUpperInclusion D R hfs hcompact hcrit m
  inv (TopPair.singularHomologyMap (bandUpperInclusion D) R m) ≫ D.symmetricBandNormalSliceMap q R

theorem upperBandNormalSliceMap_def :
    D.upperBandNormalSliceMap q R hfs hcompact hcrit =
      haveI := isIso_singularHomologyMap_bandUpperInclusion D R hfs hcompact hcrit m
      inv (TopPair.singularHomologyMap (bandUpperInclusion D) R m) ≫
        D.symmetricBandNormalSliceMap q R :=
  (rfl)

/-- `σ_q` extends `ρ'_q`: the map induced by the inclusion `(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_{c-ε})`,
followed by `σ_q`, is `ρ'_q`. -/
@[reassoc]
theorem singularHomologyMap_bandUpperInclusion_comp_upperBandNormalSliceMap :
    TopPair.singularHomologyMap (bandUpperInclusion D) R m ≫
        D.upperBandNormalSliceMap q R hfs hcompact hcrit =
      D.symmetricBandNormalSliceMap q R := by
  rw [upperBandNormalSliceMap_def, IsIso.hom_inv_id_assoc]

/-- **The normal-slice map through the lower inclusion of the band**: `ρ_q` is the map induced by
the inclusion `(M_b, M_a) ⟶ (M_b, M_{c-ε})`, followed by `σ_q`. -/
theorem normalSliceMap_eq_comp :
    D.normalSliceMap q R hfs hcompact hcrit =
      TopPair.singularHomologyMap (bandLowerInclusion D) R m ≫
        D.upperBandNormalSliceMap q R hfs hcompact hcrit := by
  rw [normalSliceMap_def,
    ← singularHomologyMap_bandUpperInclusion_comp_upperBandNormalSliceMap D q R hfs hcompact hcrit,
    singularHomologySublevelPairIsoSymmetricBand_hom_comp_singularHomologyMap_assoc]

/-- **`σ_q` on the cells.** For a critical point `q'` of index `m` on the level `c`, the map
`TauCeti.MorseOrientation.bandCellMap` of the cell of `q'`, followed by `σ_q`, is the map induced
by the characteristic map of the cell of `q'` into `(M_{c+ε}, M_{c-ε})`, followed by `ρ'_q`. -/
theorem bandCellMap_comp_upperBandNormalSliceMap
    (q' : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    bandCellMap D m q' ≫
        D.upperBandNormalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hfs hcompact hcrit =
      TopPair.singularHomologyMap (bandCellCharacteristicMap D m q') (ModuleCat.of ℤ (ULift.{u} ℤ))
          m ≫
        D.symmetricBandNormalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) := by
  rw [bandCellMap_def, Category.assoc,
    singularHomologyMap_bandUpperInclusion_comp_upperBandNormalSliceMap]

/-- **The normal-slice map of a critical point on its own cell.** For a critical point `q` of index
`m` on the level `c`, `ρ_q` sends the class of the cell of `q` to the image of the generator
`TauCeti.diskFundamentalClass m` of `Hₘ(Dᵐ, ∂Dᵐ; ℤ)` under the inclusion
`(Dᵐ, ∂Dᵐ) ⟶ (ℝᵐ, ℝᵐ ∖ {0})`. This holds for every `m`, `m = 0` included. -/
theorem normalSliceMap_bandCellClass_self :
    D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hfs hcompact hcrit
        (bandCellClass D m hfs hcompact hcrit q) =
      TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} m)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m (diskFundamentalClass.{u} m) := by
  rw [normalSliceMap_eq_comp, ConcreteCategory.comp_apply, singularHomologyMap_bandCellClass,
    ← ConcreteCategory.comp_apply, bandCellMap_comp_upperBandNormalSliceMap,
    singularHomologyMap_bandCellCharacteristicMap_comp_symmetricBandNormalSliceMap]

/-- **The normal-slice map of a critical point of index `0` on its own cell.** For a critical
point `q` of index `0` on the level `c`, `ρ_q` sends the class of the cell of `q` to the class of
the point `0` of `ℝ⁰` in `H₀(ℝ⁰, ∅; ℤ)`, the generator of the target, with the sign `+1`. -/
theorem normalSliceMap_bandCellClass_self_zero
    (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = 0}) :
    D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hfs hcompact hcrit
        (bandCellClass D 0 hfs hcompact hcrit q) =
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{u} ℤ))
        ({0} : Set (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) 0 (ULift.up 1) := by
  rw [normalSliceMap_bandCellClass_self,
    singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_zero]

/-- **The normal-slice map of a critical point on its own cell, in positive index.** For a
critical point `q` of index `n + 1` on the level `c`, `ρ_q` sends the class of the cell of `q` to
the generator `(TauCeti.stdULiftLocalHomologyIso _ n).inv 1` of `Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0}; ℤ)` of
Tau Ceti's standard local orientation of `EuclideanSpace ℝ (ULift (Fin (n + 1)))`: against that
generator the sign is `+1`. Against the image of the coordinate disc class
`TauCeti.uliftIntCoordinateDiskClass` the sign is `(-1) ^ ((n + 1) (n + 2) / 2)`, since by
`TauCeti.diskFundamentalClass_eq_smul_uliftIntCoordinateDiskClass` the two classes differ by this
sign. -/
theorem normalSliceMap_bandCellClass_self_succ {n : ℕ}
    (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = n + 1}) :
    D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hfs hcompact hcrit
        (bandCellClass D (n + 1) hfs hcompact hcrit q) =
      (stdULiftLocalHomologyIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ)) n).inv (ULift.up 1) := by
  rw [normalSliceMap_bandCellClass_self,
    singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ]

/-- **`σ_q` kills the cells of the other critical points**: for a critical point `q' ≠ q` of index
`m` on the level `c`, the map `TauCeti.MorseOrientation.bandCellMap` of the cell of `q'`, followed
by `σ_q`, is zero. -/
theorem bandCellMap_comp_upperBandNormalSliceMap_of_ne
    {q' : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}} (hq : q' ≠ q) :
    bandCellMap D m q' ≫
        D.upperBandNormalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hfs hcompact hcrit = 0 := by
  rw [bandCellMap_comp_upperBandNormalSliceMap,
    singularHomologyMap_bandCellCharacteristicMap_comp_symmetricBandNormalSliceMap_of_ne D q _ hq]

/-- **The normal-slice map kills the cells of the other critical points**: for critical points
`q' ≠ q` of index `m` on the level `c`, `ρ_q` sends the class of the cell of `q'` in
`Hₘ(M_b, M_a)` to `0`. -/
theorem normalSliceMap_bandCellClass_of_ne
    {q' : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}} (hq : q' ≠ q) :
    D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hfs hcompact hcrit
        (bandCellClass D m hfs hcompact hcrit q') = 0 := by
  rw [normalSliceMap_eq_comp, ConcreteCategory.comp_apply, singularHomologyMap_bandCellClass,
    ← ConcreteCategory.comp_apply, bandCellMap_comp_upperBandNormalSliceMap_of_ne D q hfs hcompact
      hcrit hq]
  simp

variable (hf : IsMorse 𝓘(ℝ, E) f)

/-- **The coefficient of a critical point through its normal-slice map.** For a critical point `q`
of index `m` on the level `c` and a class `x` of `Hₘ(M_b, M_a; ℤ)`, `ρ_q x` is the coefficient of
`q` in `x` for the oriented cell basis `TauCeti.MorseOrientation.bandCellEquiv`, times the sign
`TauCeti.MorseOrientation.normalizedSign` of `𝔬` at `q`, times the image of the generator
`TauCeti.diskFundamentalClass m` of `Hₘ(Dᵐ, ∂Dᵐ; ℤ)` under the inclusion
`(Dᵐ, ∂Dᵐ) ⟶ (ℝᵐ, ℝᵐ ∖ {0})`. This holds for every `m`, `m = 0` included. -/
theorem normalSliceMap_eq_bandCellEquiv_smul
    (x : (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m) :
    D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hf.contMDiff hcompact hcrit x =
      (bandCellEquiv D m hcompact hcrit hf x q * ((𝔬.normalizedSign q.val.val : ℤˣ) : ℤ)) •
        TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} m)
          (ModuleCat.of ℤ (ULift.{u} ℤ)) m (diskFundamentalClass.{u} m) := by
  set e := bandCellEquiv D m hcompact hcrit hf
  set g := TopPair.singularHomologyMap (diskBoundaryPairToComplZero.{u} m)
    (ModuleCat.of ℤ (ULift.{u} ℤ)) m (diskFundamentalClass.{u} m)
  set s : ℤ := ((𝔬.normalizedSign q.val.val : ℤˣ) : ℤ)
  -- Both sides are linear in `x`, so it suffices to compare them on the basis vectors.
  suffices h : (D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hf.contMDiff hcompact
      hcrit).hom ∘ₗ e.symm.toLinearMap =
      LinearMap.toSpanSingleton ℤ _ g ∘ₗ LinearMap.mulRight ℤ s ∘ₗ
        FunLike.evalLinearMap ℤ ({p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
          manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m} →₀ ℤ) q by
    have hx := LinearMap.congr_fun h (e x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      FunLike.evalLinearMap_apply, LinearMap.mulRight_apply, LinearMap.toSpanSingleton_apply] at hx
    -- The scalar action of the module of homology, and that of its additive group.
    exact hx.trans (int_smul_eq_zsmul _ _ _)
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lsingle_apply,
    FunLike.evalLinearMap_apply, LinearMap.mulRight_apply, LinearMap.toSpanSingleton_apply]
  rw [bandCellEquiv_symm_single, map_zsmul]
  -- The scalar action of the module of homology, and that of its additive group.
  refine Eq.trans ?_ (int_smul_eq_zsmul _ _ _).symm
  obtain rfl | hp := eq_or_ne p q
  · rw [normalSliceMap_bandCellClass_self, Finsupp.single_eq_same, one_mul]
  · rw [normalSliceMap_bandCellClass_of_ne D q hf.contMDiff hcompact hcrit hp, zsmul_zero,
      Finsupp.single_eq_of_ne hp.symm, zero_mul, zero_zsmul]

/-- **The coefficient of a critical point of index `0` through its normal-slice map.** For a
critical point `q` of index `0` on the level `c` and a class `x` of `H₀(M_b, M_a; ℤ)`, `ρ_q x` is
the coefficient of `q` in `x` for the oriented cell basis, times the sign of `𝔬` at `q`, times the
class of the point `0` of `ℝ⁰`. -/
theorem normalSliceMap_eq_bandCellEquiv_smul_zero
    (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = 0})
    (x : (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 0) :
    D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hf.contMDiff hcompact hcrit x =
      (bandCellEquiv D 0 hcompact hcrit hf x q * ((𝔬.normalizedSign q.val.val : ℤˣ) : ℤ)) •
        localHomologyPointClass (ModuleCat.of ℤ (ULift.{u} ℤ))
          ({0} : Set (EuclideanSpace ℝ (ULift.{u} (Fin 0)))) 0 (ULift.up 1) := by
  rw [normalSliceMap_eq_bandCellEquiv_smul, ← normalSliceMap_bandCellClass_self D q hf.contMDiff
      hcompact hcrit,
    normalSliceMap_bandCellClass_self_zero]

/-- **The coefficient of a critical point of positive index through its normal-slice map.** For a
critical point `q` of index `n + 1` on the level `c` and a class `x` of `Hₙ₊₁(M_b, M_a; ℤ)`,
`ρ_q x` is the coefficient of `q` in `x` for the oriented cell basis, times the sign of `𝔬` at
`q`, times the generator `(TauCeti.stdULiftLocalHomologyIso _ n).inv 1` of
`Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0}; ℤ)` of Tau Ceti's standard local orientation. -/
theorem normalSliceMap_eq_bandCellEquiv_smul_succ {n : ℕ}
    (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = n + 1})
    (x : (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1)) :
    D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hf.contMDiff hcompact hcrit x =
      (bandCellEquiv D (n + 1) hcompact hcrit hf x q *
          ((𝔬.normalizedSign q.val.val : ℤˣ) : ℤ)) •
        (stdULiftLocalHomologyIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ)) n).inv (ULift.up 1) := by
  rw [normalSliceMap_eq_bandCellEquiv_smul, ← normalSliceMap_bandCellClass_self D q hf.contMDiff
      hcompact hcrit,
    normalSliceMap_bandCellClass_self_succ]

/-- **The coefficient of a critical point read off its normal-slice map.** For a critical point
`q` of index `n + 1` on the level `c` and a class `x` of `Hₙ₊₁(M_b, M_a; ℤ)`, the coefficient of
`q` in `x` for the oriented cell basis `TauCeti.MorseOrientation.bandCellEquiv` is the sign of `𝔬`
at `q` times the integer that Tau Ceti's standard local orientation
`TauCeti.stdULiftLocalHomologyIso` assigns to `ρ_q x`. This is the analogue for the band of Tau
Ceti's `TauCeti.cellularChainBasis_repr_eq_inv_cellLocalClass`. -/
theorem bandCellEquiv_apply_eq_normalizedSign_mul {n : ℕ}
    (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = n + 1})
    (x : (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) (n + 1)) :
    bandCellEquiv D (n + 1) hcompact hcrit hf x q =
      ((𝔬.normalizedSign q.val.val : ℤˣ) : ℤ) *
        ((stdULiftLocalHomologyIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom
          (D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hf.contMDiff hcompact hcrit
            x)).down := by
  rw [normalSliceMap_eq_bandCellEquiv_smul_succ D hcompact hcrit hf, map_zsmul,
    Iso.inv_hom_id_apply]
  obtain h | h := Int.units_eq_one_or (𝔬.normalizedSign q.val.val) <;> simp [h]

end NormalSlice

end MorseOrientation.BandCellChoice

end TauCeti

end
