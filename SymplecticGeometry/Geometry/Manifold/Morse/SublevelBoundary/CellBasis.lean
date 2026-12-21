/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Products
public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.BandCells
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.OrientationSign
import SymplecticGeometry.Algebra.Group.ULift
import SymplecticGeometry.Geometry.Manifold.Morse.CellWidth
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Topology.Category.TopPair

/-!
# The oriented cell basis of the homology of a band

Let `f` be a Morse function on a Hausdorff, finite-dimensional, boundaryless manifold `M` modelled
on `E`, with orientation data `𝔬 : TauCeti.MorseOrientation f X`, and write `M_a = {f ≤ a}`. Let
`a < c < b` be such that the band `f⁻¹[a, b]` is compact and every critical point of `f` in it lies
on the level `c`. This file gives the relative homology `Hₘ(M_b, M_a; ℤ)` a basis indexed by the
critical points of index `m` on the level `c`. The basis vector of `p` is the class of the cell of
`p`, read through the generator `TauCeti.diskFundamentalClass` of the disc pair, times the sign
`TauCeti.MorseOrientation.normalizedSign` of `𝔬` at `p`.

The construction depends on explicit choices, collected in
`TauCeti.MorseOrientation.BandCellChoice`: a width `0 < ε ≤ min (c - a) (b - c)` and, at
each critical point `p` on the level `c`, an open set `U p` to which the normalized Morse chart
`TauCeti.MorseChart.normalizedChart (𝔬.chart p)` is restricted, so that the restricted
charts of the level have pairwise disjoint sources and contain the closed ball of radius `√(2ε)`
in their targets. Such choices exist (`TauCeti.MorseOrientation.BandCellChoice.nonempty`): the
finitely many critical points of the level have disjoint open neighbourhoods, and a small `ε` fits
the ball into each chart. The characteristic map of the cell of `p`
(`OpenPartialHomeomorph.morseCharacteristicPairMap`), followed by the inclusion
`(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_{c-ε})`, sends the generator of `Hₘ(Dᵐ, ∂Dᵐ; ℤ)` to a class of
`Hₘ(M_b, M_{c-ε}; ℤ)`; since the inclusion `(M_b, M_a) ⟶ (M_b, M_{c-ε})` induces an isomorphism,
that class comes from a unique class of `Hₘ(M_b, M_a; ℤ)`, the class of the cell of `p`
(`TauCeti.MorseOrientation.bandCellClass`). Both isomorphisms are those of
`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_comp_inclusion` and
`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_lower_of_criticalValue`.

The isomorphism `Hₘ(M_b, M_a; ℤ) ≃ₗ[ℤ] (cells of index m →₀ ℤ)`
(`TauCeti.MorseOrientation.bandCellEquiv`) sends the class of the cell of `p`, multiplied by the
sign of `𝔬` at `p`, to `Finsupp.single p 1`
(`TauCeti.MorseOrientation.bandCellEquiv_symm_single`). The coproduct of copies of the
coefficients is identified with finitely supported functions by Tau Ceti's
`ModuleCat.coprodLinearEquivFinsupp`.

## Independence of the choices

The class of the cell of `p`, and so the isomorphism, does not depend on the choices
(`TauCeti.MorseOrientation.bandCellClass_eq`, `TauCeti.MorseOrientation.bandCellEquiv_eq`). The
restriction of the chart does not matter at all, since the restricted charts have the inverse of
the normalized chart (`TauCeti.MorseOrientation.BandCellChoice.coe_chart_symm`), and the
characteristic map only uses that inverse
(`OpenPartialHomeomorph.morseCharacteristicPairMap_congr_symm`), so the cell of `p` is the cell
of the normalized chart
(`TauCeti.MorseOrientation.bandCellCharacteristicMap_eq_morseCharacteristicPairMap`).
For two widths `ε' ≤ ε`, the cells cannot be compared in `(M_{c+ε}, M_{c-ε})`, but they can be
compared in `Hₘ(M_b, M_{c-ε'}; ℤ)`, which the inclusion `(M_b, M_a) ⟶ (M_b, M_{c-ε'})` identifies
with `Hₘ(M_b, M_a; ℤ)`. There the characteristic maps of one chart at the two widths are homotopic
(`OpenPartialHomeomorph.homotopic_morseCharacteristicPairMap_comp_sublevelPairInclusion`, in
`SymplecticGeometry/Geometry/Manifold/Morse/CellWidth.lean`), so the cells give the same map on
homology (`TauCeti.MorseOrientation.bandCellMap_comp_singularHomologyMap_sublevelPairInclusion`).

Homology is taken with coefficients in `ModuleCat.of ℤ (ULift.{u} ℤ)`, in the universe `u` of `M`,
since singular homology of spaces in `Type u` needs coproducts indexed by `Type u`.

## The orientation of the basis vectors

The sign `normalizedSign` compares `𝔬` with the coordinate orientation of the normalized chart,
and the characteristic map keeps the coordinates. But `TauCeti.diskFundamentalClass` is the
preimage of `1` under `TauCeti.singularHomologyDiskBoundaryPairIso`, which is
`(-1) ^ (m (m + 1) / 2)` times the coordinate disc class `TauCeti.uliftIntCoordinateDiskClass`
(`TauCeti.diskFundamentalClass_eq_smul_uliftIntCoordinateDiskClass`). So the basis vector of `p`
is the descending disc of `p` oriented by `𝔬` times that sign: the disc with the orientation of
`𝔬` for `m ≡ 0, 3 (mod 4)`, and with the opposite one for `m ≡ 1, 2 (mod 4)`, index `1` included.

Milnor (§7) takes the descending discs of the critical points, oriented, as a basis of the
relative homology of the band; here each basis vector is such a disc, oriented by `𝔬` up to the
sign `(-1) ^ (m (m + 1) / 2)` above. The identification of that homology with the cells across the
critical level is Milnor's Theorem 3.2 of *Morse Theory*.

## Main declarations

* `TauCeti.MorseOrientation.BandCellChoice`: a width and restrictions of the normalized Morse
  charts, with the charts `TauCeti.MorseOrientation.BandCellChoice.chart`, and
  `TauCeti.MorseOrientation.BandCellChoice.nonempty`.
* `TauCeti.MorseOrientation.bandCellCharacteristicMap` and `TauCeti.MorseOrientation.bandCellMap`:
  the characteristic map of the cell of `p` into `(M_{c+ε}, M_{c-ε})`, and the map it induces on
  homology followed by the inclusion `TauCeti.MorseOrientation.bandUpperInclusion` into
  `(M_b, M_{c-ε})`.
* `TauCeti.MorseOrientation.bandCellClass`: the class of the cell of `p` in `Hₘ(M_b, M_a; ℤ)`, with
  `TauCeti.MorseOrientation.singularHomologyMap_bandCellClass` and
  `TauCeti.MorseOrientation.eq_bandCellClass_iff`, which characterize it.
* `TauCeti.MorseOrientation.bandCellEquiv` and
  `TauCeti.MorseOrientation.bandCellEquiv_symm_single`: the oriented cell basis.
* `TauCeti.MorseOrientation.bandCellClass_eq` and `TauCeti.MorseOrientation.bandCellEquiv_eq`:
  the class of a cell and the oriented cell basis do not depend on the choices.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Annals of Mathematics Studies 51,
  Princeton University Press, 1963, Theorem 3.2.
* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
-/

public section

noncomputable section

open CategoryTheory Function Limits Set Metric Module
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [FiniteDimensional ℝ E] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseOrientation

variable (𝔬 : MorseOrientation f X) (a b c : ℝ)

/-- **Choices for the cells of a band.** For a band `f⁻¹[a, b]` whose critical points lie on the
level `c`: a width `0 < ε ≤ min (c - a) (b - c)` and, at each critical point `p` on the level
`c`, an open set `U p`, such that the normalized Morse charts of `𝔬` at these points, restricted to
`U p`, have pairwise disjoint sources, and each contains the closed ball of radius `√(2ε)` about
`0` in its target. -/
structure BandCellChoice where
  /-- The width of the narrow band `f⁻¹[c - ε, c + ε]`. -/
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ min (c - a) (b - c)
  /-- The open set to which the normalized Morse chart at `p` is restricted. -/
  U : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} → Set M
  isOpen_U : ∀ p, IsOpen (U p)
  pairwise_disjoint : Pairwise (Disjoint on
    fun p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} ↦ (𝔬.chart p).toChart.source ∩ U p)
  closedBall_subset : ∀ p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c},
    closedBall 0 √(2 * ε) ⊆
      (𝔬.chart p).normalizedChart.target ∩ (𝔬.chart p).normalizedChart.toPartialEquiv.symm ⁻¹' U p

variable {𝔬 a b c}

namespace BandCellChoice

variable (D : 𝔬.BandCellChoice a b c)

/-- The chart of a choice at `p`: the normalized Morse chart of `𝔬` at `p`, restricted to
`D.U p`. -/
def chart (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) M
      (EuclideanSpace ℝ (Fin (finrank ℝ E))) ∞ :=
  (𝔬.chart p).normalizedChart.restrOpen (D.U p) (D.isOpen_U p)

@[simp]
theorem chart_source (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) :
    (D.chart p).source = (𝔬.chart p).toChart.source ∩ D.U p := by
  rw [chart, PartialDiffeomorph.restrOpen_source, MorseChart.normalizedChart_source]

@[simp]
theorem chart_target (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) :
    (D.chart p).target = (𝔬.chart p).normalizedChart.target ∩
      (𝔬.chart p).normalizedChart.toPartialEquiv.symm ⁻¹' D.U p := by
  rw [chart, PartialDiffeomorph.restrOpen_target]

@[simp]
theorem coe_chart (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) :
    ⇑(D.chart p) = (𝔬.chart p).normalizedChart := by
  rw [chart, PartialDiffeomorph.coe_restrOpen]

/-- The chart of a choice at `p` has the inverse of the normalized Morse chart of `𝔬` at `p`:
restricting the chart does not change its inverse. -/
@[simp]
theorem coe_chart_symm (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) :
    ⇑(D.chart p).toPartialEquiv.symm = ⇑(𝔬.chart p).normalizedChart.toPartialEquiv.symm := by
  rw [chart]
  exact PartialDiffeomorph.coe_restrOpen_symm _ _

theorem sub_ε_le_add_ε : c - D.ε ≤ c + D.ε := by linarith [D.ε_pos]

theorem le_sub_ε : a ≤ c - D.ε := by linarith [D.ε_le, min_le_left (c - a) (b - c)]

theorem add_ε_le : c + D.ε ≤ b := by linarith [D.ε_le, min_le_right (c - a) (b - c)]

theorem sub_ε_le : c - D.ε ≤ b := by linarith [D.ε_pos, D.add_ε_le]

/-- The charts at the critical points on the level `c` have pairwise disjoint sources. -/
theorem pairwise_disjoint_chart_source :
    Pairwise (Disjoint on fun p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} ↦
      (D.chart p).source) := by
  simpa only [chart_source] using D.pairwise_disjoint

/-- The chart at a critical point on the level `c` contains the closed ball of radius `√(2ε)`
about `0` in its target. -/
theorem closedBall_subset_chart_target (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) :
    closedBall 0 √(2 * D.ε) ⊆ (D.chart p).target := by
  rw [chart_target]
  exact D.closedBall_subset p

/-- For a choice of width `ε`, the disc of radius `√ε` in the first `k` coordinates lies in the
target of the normalized Morse chart of `𝔬` at a critical point on the level `c`. -/
theorem closedBall_inter_subset_normalizedChart_target
    (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) (k : ℕ) :
    closedBall 0 √D.ε ∩ {y | ∀ j : Fin (finrank ℝ E), k ≤ j.val → y j = 0} ⊆
      (𝔬.chart p).normalizedChart.toOpenPartialHomeomorph.target :=
  closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
    ((D.closedBall_subset p).trans inter_subset_left)

/-- In the chart at a critical point `p` on the level `c`, `f` is `c` minus the sum of the squares
of the first `λ` coordinates plus the sum of the squares of the others, `λ` being the Morse index
of `f` at `p`. -/
theorem eq_quadratic (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) :
    ∀ y ∈ (D.chart p).source, f y = c + ∑ j,
      (if j.val < manifoldMorseIndex 𝓘(ℝ, E) f (p : M) then -1 else 1) * D.chart p y j ^ 2 := by
  intro y hy
  rw [chart_source] at hy
  rw [coe_chart, (𝔬.chart p).eq_quadratic_normalizedChart hy.1, p.property]

/-- The chart at a critical point `p` on the level `c` contains `p` in its source. -/
theorem mem_chart_source (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) :
    (p : M) ∈ (D.chart p).source := by
  have h0 := (D.closedBall_subset p (mem_closedBall_self (Real.sqrt_nonneg _))).2
  rw [mem_preimage, MorseChart.normalizedChart_symm_apply, map_zero,
    ← (𝔬.chart p).apply_self, (𝔬.chart p).toChart.left_inv (𝔬.chart p).mem_source] at h0
  rw [chart_source]
  exact ⟨(𝔬.chart p).mem_source, h0⟩

/-- The critical points on the level `c` lie in the sources of the charts. -/
theorem criticalPoints_inter_subset :
    criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c} ⊆
      ⋃ p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}, (D.chart p).source :=
  fun x hx ↦ mem_iUnion.2 ⟨⟨⟨x, hx.1⟩, hx.2⟩, D.mem_chart_source ⟨⟨x, hx.1⟩, hx.2⟩⟩

end BandCellChoice

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Choices for the cells of a band exist**, for a Morse function on a Hausdorff manifold whose
band `f⁻¹[a, b]` is compact, and a level `c` strictly between `a` and `b`. -/
theorem BandCellChoice.nonempty (hf : IsMorse 𝓘(ℝ, E) f) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hac : a < c) (hcb : c < b) : Nonempty (𝔬.BandCellChoice a b c) := by
  have := hf.finite_criticalPoints_level hcompact ⟨hac.le, hcb.le⟩
  -- Separate the finitely many critical points of the level by open sets `V`.
  obtain ⟨V, hV, hdisj⟩ := ((hf.finite_criticalPoints_inter hcompact).subset
    (inter_subset_inter_right _ (preimage_mono (singleton_subset_iff.2
      ⟨hac.le, hcb.le⟩)))).t2_separation
  -- In each normalized chart, the points sent into `V p` form a neighbourhood of `0`.
  have hW (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) :
      (𝔬.chart p).normalizedChart.target ∩
        (𝔬.chart p).normalizedChart.toPartialEquiv.symm ⁻¹' V p ∈ 𝓝 0 := by
    have hs : (p : M) ∈ (𝔬.chart p).normalizedChart.source := by
      rw [MorseChart.normalizedChart_source]
      exact (𝔬.chart p).mem_source
    have hp := (𝔬.chart p).normalizedChart.map_source hs
    rw [MorseChart.normalizedChart_apply_self] at hp
    have h0 : (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) ∈
        (𝔬.chart p).normalizedChart.toPartialEquiv.symm ⁻¹' V p := by
      rw [mem_preimage, MorseChart.normalizedChart_symm_apply, map_zero,
        ← (𝔬.chart p).apply_self, (𝔬.chart p).toChart.left_inv (𝔬.chart p).mem_source]
      exact (hV p).1
    exact ((𝔬.chart p).normalizedChart.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
      (hV p).2).mem_nhds ⟨hp, h0⟩
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.iInter_mem.2 hW)
  refine ⟨{ ε := min (min (c - a) (b - c)) (r ^ 2 / 2)
            ε_pos := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
            ε_le := min_le_left _ _
            U := fun p ↦ V p
            isOpen_U := fun p ↦ (hV p).2
            pairwise_disjoint := fun p q hpq ↦ ?_
            closedBall_subset := fun p ↦ ?_ }⟩
  · exact (hdisj ⟨p.val.property, p.property⟩ ⟨q.val.property, q.property⟩
      fun h ↦ hpq (Subtype.ext (Subtype.ext h))).mono inter_subset_right inter_subset_right
  · have hε : √(2 * min (min (c - a) (b - c)) (r ^ 2 / 2)) ≤ r := by
      rw [Real.sqrt_le_left hr.le]
      linarith [min_le_right (min (c - a) (b - c)) (r ^ 2 / 2)]
    exact ((closedBall_subset_closedBall hε).trans hsub).trans (iInter_subset _ p)

variable (D : 𝔬.BandCellChoice a b c) (m : ℕ)

/-- The characteristic map `(Dᵐ, ∂Dᵐ) ⟶ (M_{c+ε}, M_{c-ε})` of the cell of a critical point `p`
of index `m` on the level `c`, in the chart `D.chart p`. -/
def bandCellCharacteristicMap
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    diskBoundaryPair.{u} m ⟶ sublevelPair f D.sub_ε_le_add_ε :=
  (D.chart p.val).toOpenPartialHomeomorph.morseCharacteristicPairMap (k := m)
    (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
      (D.closedBall_subset_chart_target p.val))
    (by obtain ⟨p, rfl⟩ := p; exact D.eq_quadratic p)
    (by obtain ⟨p, rfl⟩ := p; exact manifoldMorseIndex_le_finrank)
    D.ε_pos.le

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem bandCellCharacteristicMap_def
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    bandCellCharacteristicMap D m p =
      (D.chart p.val).toOpenPartialHomeomorph.morseCharacteristicPairMap (k := m)
        (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
          (D.closedBall_subset_chart_target p.val))
        (by obtain ⟨p, rfl⟩ := p; exact D.eq_quadratic p)
        (by obtain ⟨p, rfl⟩ := p; exact manifoldMorseIndex_le_finrank)
        D.ε_pos.le :=
  (rfl)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- **The cell of a choice is the cell of the normalized Morse chart.** The characteristic map of
the cell of `p` in the restricted chart `D.chart p` is the characteristic map of the cell in the
normalized Morse chart of `𝔬` at `p`, since the two charts have the same inverse. -/
theorem bandCellCharacteristicMap_eq_morseCharacteristicPairMap
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m})
    (hdisc : closedBall 0 √D.ε ∩ {y | ∀ j : Fin (finrank ℝ E), m ≤ j.val → y j = 0} ⊆
      (𝔬.chart p.val).normalizedChart.toOpenPartialHomeomorph.target)
    (hf : ∀ y ∈ (𝔬.chart p.val).normalizedChart.toOpenPartialHomeomorph.source,
      f y = c + ∑ j, (if j.val < m then -1 else 1) *
        (𝔬.chart p.val).normalizedChart.toOpenPartialHomeomorph y j ^ 2)
    (hk : m ≤ finrank ℝ E) :
    bandCellCharacteristicMap D m p =
      (𝔬.chart p.val).normalizedChart.toOpenPartialHomeomorph.morseCharacteristicPairMap hdisc hf
        hk D.ε_pos.le := by
  rw [bandCellCharacteristicMap_def]
  -- The open partial homeomorphism of a chart has the inverse of its partial equivalence.
  have hψ : ⇑(D.chart p.val).toOpenPartialHomeomorph.symm =
      ⇑(𝔬.chart p.val).normalizedChart.toOpenPartialHomeomorph.symm :=
    D.coe_chart_symm p.val
  exact OpenPartialHomeomorph.morseCharacteristicPairMap_congr_symm _ _ hψ _ _ _ _

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- The characteristic map of the cell of `p` takes its values in the source of the chart
`D.chart p`. -/
theorem bandCellCharacteristicMap_fst_apply_mem_chart_source
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) (w : TopCat.disk.{u} m) :
    (TopPair.Hom.fst (bandCellCharacteristicMap D m p) w).val ∈
      (D.chart p.val).source := by
  rw [bandCellCharacteristicMap_def, OpenPartialHomeomorph.morseCharacteristicPairMap_fst,
    OpenPartialHomeomorph.coe_morseCharacteristicMap_apply]
  exact OpenPartialHomeomorph.morseCellMap_mem_source (ψ := (D.chart p.val).toOpenPartialHomeomorph)
    (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
      (D.closedBall_subset_chart_target p.val)) _ (mem_closedBall_zero_iff.1 w.down.property)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- In the chart `D.chart p`, the characteristic map of the cell of `p` sends a point `w` of the
unit disc to `√ε • (w, 0)`. -/
theorem chart_bandCellCharacteristicMap_fst_apply
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) (w : TopCat.disk.{u} m) :
    D.chart p.val (TopPair.Hom.fst (bandCellCharacteristicMap D m p) w).val =
      √D.ε • LinearIsometry.piLpExtendByZero 2 ℝ ℝ
        (Fin.castLEEmb (p.property ▸ manifoldMorseIndex_le_finrank))
        (w.down : EuclideanSpace ℝ (Fin m)) := by
  rw [bandCellCharacteristicMap_def, OpenPartialHomeomorph.morseCharacteristicPairMap_fst,
    OpenPartialHomeomorph.coe_morseCharacteristicMap_apply,
    ← PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  exact OpenPartialHomeomorph.apply_morseCellMap (ψ := (D.chart p.val).toOpenPartialHomeomorph)
    (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
      (D.closedBall_subset_chart_target p.val)) _ (mem_closedBall_zero_iff.1 w.down.property)

variable {D m} in
/-- The inclusion `(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_{c-ε})` of the narrow band into the band. -/
abbrev bandUpperInclusion (D : 𝔬.BandCellChoice a b c) :
    sublevelPair f D.sub_ε_le_add_ε ⟶ sublevelPair f D.sub_ε_le :=
  sublevelPairInclusion f _ _ le_rfl D.add_ε_le

/-- The map `Hₘ(Dᵐ, ∂Dᵐ; ℤ) ⟶ Hₘ(M_b, M_{c-ε}; ℤ)` of the cell of a critical point `p` of index
`m` on the level `c`: the characteristic map of its cell in the chart `D.chart p`, followed by the
inclusion `(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_{c-ε})`. -/
def bandCellMap
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    (diskBoundaryPair.{u} m).singularHomology (C := ModuleCat.{u} ℤ)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m ⟶
      (sublevelPair f D.sub_ε_le).singularHomology (C := ModuleCat.{u} ℤ)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m :=
  TopPair.singularHomologyMap (bandCellCharacteristicMap D m p) (ModuleCat.of ℤ (ULift.{u} ℤ)) m ≫
    TopPair.singularHomologyMap (bandUpperInclusion D) (ModuleCat.of ℤ (ULift.{u} ℤ)) m

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem bandCellMap_def
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    bandCellMap D m p =
      TopPair.singularHomologyMap (bandCellCharacteristicMap D m p)
          (ModuleCat.of ℤ (ULift.{u} ℤ)) m ≫
        TopPair.singularHomologyMap (bandUpperInclusion D) (ModuleCat.of ℤ (ULift.{u} ℤ)) m :=
  (rfl)

variable {D m} in
/-- The inclusion `(M_b, M_a) ⟶ (M_b, M_{c-ε})` of a band. -/
abbrev bandLowerInclusion (D : 𝔬.BandCellChoice a b c) :
    sublevelPair f (D.le_sub_ε.trans D.sub_ε_le) ⟶ sublevelPair f D.sub_ε_le :=
  sublevelPairInclusion f _ _ D.le_sub_ε le_rfl

/-- The inclusion `(M_b, M_a) ⟶ (M_b, M_{c-ε})` induces an isomorphism on homology, with any
coefficients, when `f` is smooth, its band `f⁻¹[a, b]` is compact, and its critical points in the
band lie on the level `c`
(`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_lower_of_criticalValue`). -/
theorem isIso_singularHomologyMap_bandLowerInclusion {A : Type*} [Category A] [Abelian A]
    [HasCoproducts.{u} A] (R : A) (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (bandLowerInclusion D) R n) :=
  isIso_singularHomologyMap_sublevelPairInclusion_lower_of_criticalValue hfs hcompact hcrit
    D.ε_pos D.ε_le R n

/-- The inclusion `(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_{c-ε})` induces an isomorphism on homology, with
any coefficients, when `f` is smooth, its band `f⁻¹[a, b]` is compact, and its critical points in
the band lie on the level `c`
(`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_upper_of_criticalValue`). -/
theorem isIso_singularHomologyMap_bandUpperInclusion {A : Type*} [Category A] [Abelian A]
    [HasCoproducts.{u} A] (R : A) (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (bandUpperInclusion D) R n) :=
  isIso_singularHomologyMap_sublevelPairInclusion_upper_of_criticalValue hfs hcompact hcrit D.ε_pos
    D.ε_le R n

/-- The maps of the cells of index `m` together give an isomorphism
`∐ Hₘ(Dᵐ, ∂Dᵐ; ℤ) ≅ Hₘ(M_b, M_{c-ε}; ℤ)`. -/
theorem isIso_sigmaDesc_bandCellMap (hf : IsMorse 𝓘(ℝ, E) f)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c) :
    IsIso (Sigma.desc (bandCellMap D m)) := by
  have := hf.finite_criticalPoints_level (c := c) hcompact
    ⟨by linarith [D.le_sub_ε, D.ε_pos], by linarith [D.add_ε_le, D.ε_pos]⟩
  exact isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_comp_inclusion
    hf.contMDiff hcompact hcrit D.ε_pos D.ε_le
    (fun p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} ↦ D.chart p) D.pairwise_disjoint_chart_source
    (k := fun p ↦ manifoldMorseIndex 𝓘(ℝ, E) f (p : M)) (fun _ ↦ manifoldMorseIndex_le_finrank)
    D.closedBall_subset_chart_target D.eq_quadratic
    D.criticalPoints_inter_subset _ m

/-- The **class of the cell** of a critical point `p` of index `m` on the level `c` in
`Hₘ(M_b, M_a; ℤ)`: the unique class whose image in `Hₘ(M_b, M_{c-ε}; ℤ)` is the image of the
fundamental class of `(Dᵐ, ∂Dᵐ)` under `TauCeti.MorseOrientation.bandCellMap`
(`TauCeti.MorseOrientation.eq_bandCellClass_iff`). -/
def bandCellClass (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c)
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m :=
  haveI := isIso_singularHomologyMap_bandLowerInclusion D (ModuleCat.of ℤ (ULift.{u} ℤ))
    hfs hcompact hcrit m
  (asIso (TopPair.singularHomologyMap (bandLowerInclusion D) (ModuleCat.of ℤ (ULift.{u} ℤ)) m)).inv
    (bandCellMap D m p (diskFundamentalClass.{u} m))

variable (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hcompact : IsCompact (f ⁻¹' Icc a b))
  (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c)

/-- The image of the class of the cell of `p` in `Hₘ(M_b, M_{c-ε}; ℤ)` is the image of the
fundamental class of `(Dᵐ, ∂Dᵐ)` under the characteristic map of the cell. -/
theorem singularHomologyMap_bandCellClass
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    TopPair.singularHomologyMap (bandLowerInclusion D) (ModuleCat.of ℤ (ULift.{u} ℤ)) m
        (bandCellClass D m hfs hcompact hcrit p) =
      bandCellMap D m p (diskFundamentalClass.{u} m) := by
  have := isIso_singularHomologyMap_bandLowerInclusion D (ModuleCat.of ℤ (ULift.{u} ℤ))
    hfs hcompact hcrit m
  rw [bandCellClass]
  exact Iso.inv_hom_id_apply
    (asIso (TopPair.singularHomologyMap (bandLowerInclusion D) (ModuleCat.of ℤ (ULift.{u} ℤ)) m)) _

/-- **The class of the cell is characterized by its image** in `Hₘ(M_b, M_{c-ε}; ℤ)`. -/
theorem eq_bandCellClass_iff
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m})
    (x : (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m) :
    x = bandCellClass D m hfs hcompact hcrit p ↔
      TopPair.singularHomologyMap (bandLowerInclusion D) (ModuleCat.of ℤ (ULift.{u} ℤ)) m x =
        bandCellMap D m p (diskFundamentalClass.{u} m) := by
  have := isIso_singularHomologyMap_bandLowerInclusion D (ModuleCat.of ℤ (ULift.{u} ℤ))
    hfs hcompact hcrit m
  rw [← singularHomologyMap_bandCellClass D m hfs hcompact hcrit p]
  exact ⟨congrArg _, fun h ↦ ((ModuleCat.mono_iff_injective _).1 inferInstance) h⟩

variable (hf : IsMorse 𝓘(ℝ, E) f)

/-- **The oriented cell basis of the homology of a band.** For a Morse function `f` whose band
`f⁻¹[a, b]` is compact, with its critical points in the band on the level `c`, and choices `D` of
a width and of restrictions of the normalized Morse charts of `𝔬`, the linear equivalence between
`Hₘ(M_b, M_a; ℤ)` and the finitely supported integer functions on the critical points of index `m`
on the level `c` that sends the sign `TauCeti.MorseOrientation.normalizedSign` of `𝔬` at `p`
times the class of the cell of `p` to `Finsupp.single p 1`
(`TauCeti.MorseOrientation.bandCellEquiv_symm_single`). The class of the cell is read through
the generator `TauCeti.diskFundamentalClass` of the disc pair, which is not the coordinate
orientation of the disc in every degree; see the module docstring. -/
def bandCellEquiv :
    (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m ≃ₗ[ℤ]
      ({p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
        manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m} →₀ ℤ) :=
  haveI := isIso_singularHomologyMap_bandLowerInclusion D (ModuleCat.of ℤ (ULift.{u} ℤ))
    hf.contMDiff hcompact hcrit m
  haveI := isIso_sigmaDesc_bandCellMap D m hf hcompact hcrit
  (asIso (TopPair.singularHomologyMap (bandLowerInclusion D) (ModuleCat.of ℤ (ULift.{u} ℤ)) m) ≪≫
    (asIso (Sigma.desc (bandCellMap D m))).symm ≪≫
    Sigma.mapIso fun p ↦ singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m ≪≫
      (LinearEquiv.smulOfUnit (𝔬.normalizedSign p.val.val)).toModuleIso).toLinearEquiv ≪≫ₗ
    ModuleCat.coprodLinearEquivFinsupp.{0, u, 0} _ _ ≪≫ₗ
    Finsupp.mapRange.linearEquiv ULift.moduleEquiv

/-- **The basis vector of a critical point.** The inverse of
`TauCeti.MorseOrientation.bandCellEquiv` sends `Finsupp.single p 1` to the sign of `𝔬` at `p`
times the class of the cell of `p`, the image of the generator `TauCeti.diskFundamentalClass`.
That generator is `(-1) ^ (m (m + 1) / 2)` times the coordinate disc class
(`TauCeti.diskFundamentalClass_eq_smul_uliftIntCoordinateDiskClass`), so this vector is the
descending disc of `p` oriented by `𝔬` only up to that sign. -/
theorem bandCellEquiv_symm_single
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    (bandCellEquiv D m hcompact hcrit hf).symm (Finsupp.single p 1) =
      ((𝔬.normalizedSign p.val.val : ℤˣ) : ℤ) •
        bandCellClass D m hf.contMDiff hcompact hcrit p := by
  simp only [bandCellEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Finsupp.mapRange.linearEquiv_symm, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
  rw [ULift.moduleEquiv_symm_apply, ULift.up_one]
  rw [ModuleCat.coprodLinearEquivFinsupp_symm_single]
  rw [Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, ← ConcreteCategory.comp_apply]
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, asIso_hom, asIso_inv, Category.assoc,
    Sigma.ι_mapIso_inv_assoc, Sigma.ι_comp_desc_assoc, ConcreteCategory.comp_apply]
  -- The inverse of multiplication by a unit is multiplication by its inverse.
  have h2 : ConcreteCategory.hom
      (LinearEquiv.smulOfUnit (𝔬.normalizedSign p.val.val)).toModuleIso.inv
      (1 : ULift.{u} ℤ) = ((𝔬.normalizedSign p.val.val)⁻¹ : ℤˣ) • 1 :=
    (rfl)
  rw [h2, Int.units_inv_eq_self, Units.smul_def, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.map_smul, bandCellClass, asIso_inv, diskFundamentalClass_def]
  -- The left side multiplies by the module structure, the right side by `zsmul`.
  exact int_smul_eq_zsmul _ _ _

/-! ### Independence of the choices -/

omit [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- **The map of a cell does not depend on the width.** For two choices `D` and `D'` with
`D'.ε ≤ D.ε`, the map of the cell of `p` for `D`, followed by the map induced by the inclusion
`(M_b, M_{c-ε}) ⟶ (M_b, M_{c-ε'})`, is the map of the cell of `p` for `D'`. -/
theorem bandCellMap_comp_singularHomologyMap_sublevelPairInclusion
    (D D' : 𝔬.BandCellChoice a b c) (hε : D'.ε ≤ D.ε)
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    bandCellMap D m p ≫ TopPair.singularHomologyMap
        (sublevelPairInclusion f D.sub_ε_le D'.sub_ε_le (by linarith) le_rfl)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m =
      bandCellMap D' m p := by
  obtain ⟨p, rfl⟩ := p
  have hdisc := closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
    (s := {y : EuclideanSpace ℝ (Fin (finrank ℝ E)) |
      ∀ j : Fin (finrank ℝ E), manifoldMorseIndex 𝓘(ℝ, E) f (p : M) ≤ j.val → y j = 0})
    (D.closedBall_subset_chart_target p)
  -- The width-`ε` cell of the chart of `D` is homotopic, in `(M_{c+ε}, M_{c-ε'})`, to its
  -- width-`ε'` cell, which is the width-`ε'` cell of the chart of `D'`.
  obtain ⟨G⟩ := TopPair.Homotopic.comp_right
    (OpenPartialHomeomorph.homotopic_morseCharacteristicPairMap_comp_sublevelPairInclusion
      (ψ := (D.chart p).toOpenPartialHomeomorph) hdisc (D.eq_quadratic p)
      manifoldMorseIndex_le_finrank D'.ε_pos.le hε)
    (sublevelPairInclusion f _ D'.sub_ε_le le_rfl D.add_ε_le)
  -- The open partial homeomorphism of a chart has the inverse of its partial equivalence.
  have hψ : ⇑(D.chart p).toOpenPartialHomeomorph.symm =
      ⇑(D'.chart p).toOpenPartialHomeomorph.symm :=
    (D.coe_chart_symm p).trans (D'.coe_chart_symm p).symm
  rw [bandCellMap_def, bandCellMap_def, bandCellCharacteristicMap_def,
    bandCellCharacteristicMap_def,
    Category.assoc, ← TopPair.singularHomologyMap_comp,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  convert G.congr_singularHomologyMap (ModuleCat.of ℤ (ULift.{u} ℤ))
    (manifoldMorseIndex 𝓘(ℝ, E) f (p : M)) using 2
  · simp only [Category.assoc, sublevelPairInclusion_comp_sublevelPairInclusion]
  · simp only [Category.assoc, sublevelPairInclusion_comp_sublevelPairInclusion]
    congr 1
    exact (OpenPartialHomeomorph.morseCharacteristicPairMap_congr_symm _ _ hψ
      (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
        (D'.closedBall_subset_chart_target p)) (D'.eq_quadratic p) _ _).symm

/-- The class of the cell of `p` for a choice of smaller width is the class for the larger one. -/
theorem bandCellClass_eq_of_ε_le (D D' : 𝔬.BandCellChoice a b c) (hε : D'.ε ≤ D.ε)
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    bandCellClass D' m hfs hcompact hcrit p = bandCellClass D m hfs hcompact hcrit p := by
  refine ((eq_bandCellClass_iff D' m hfs hcompact hcrit p _).2 ?_).symm
  have h : bandLowerInclusion D' = bandLowerInclusion D ≫
      sublevelPairInclusion f D.sub_ε_le D'.sub_ε_le (by linarith) le_rfl :=
    (sublevelPairInclusion_comp_sublevelPairInclusion _ _ _ _ _ _ _ _).symm
  rw [h, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply,
    singularHomologyMap_bandCellClass, ← ConcreteCategory.comp_apply,
    bandCellMap_comp_singularHomologyMap_sublevelPairInclusion m D D' hε p]

/-- **The class of a cell does not depend on the choices**: neither on the width nor on the
restrictions of the normalized Morse charts. -/
theorem bandCellClass_eq (D D' : 𝔬.BandCellChoice a b c)
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    bandCellClass D' m hfs hcompact hcrit p = bandCellClass D m hfs hcompact hcrit p := by
  rcases le_total D'.ε D.ε with h | h
  · exact bandCellClass_eq_of_ε_le m hfs hcompact hcrit D D' h p
  · exact (bandCellClass_eq_of_ε_le m hfs hcompact hcrit D' D h p).symm

/-- **The oriented cell basis does not depend on the choices**: the isomorphism
`TauCeti.MorseOrientation.bandCellEquiv` is the same for any two choices of a width and of
restrictions of the normalized Morse charts. -/
theorem bandCellEquiv_eq (D D' : 𝔬.BandCellChoice a b c) :
    bandCellEquiv D' m hcompact hcrit hf = bandCellEquiv D m hcompact hcrit hf := by
  refine LinearEquiv.symm_bijective.injective (LinearEquiv.toLinearMap_injective ?_)
  ext p
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, bandCellEquiv_symm_single, bandCellEquiv_symm_single,
    bandCellClass_eq m hf.contMDiff hcompact hcrit D D' p]

/-- **The oriented cell basis does not see how the lower cut value is written.** For two equal
lower cut values `a = a'` of a band and choices `D` and `D'` for the two bands, the transport
from the homology of the first sublevel pair to that of the second, followed by the cell basis of
`D'`, is the cell basis of `D`. -/
theorem bandCellEquiv_eqToHom_apply (hf : IsMorse 𝓘(ℝ, E) f) {a a' b c : ℝ} (h : a = a')
    (m : ℕ) (D : 𝔬.BandCellChoice a b c) (D' : 𝔬.BandCellChoice a' b c)
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (hcompact' : IsCompact (f ⁻¹' Icc a' b))
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c)
    (hcrit' : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a' b → f x = c)
    (hP : (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m =
      (sublevelPair f (D'.le_sub_ε.trans D'.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m)
    (x : (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology
        (C := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) m) :
    bandCellEquiv D' m hcompact' hcrit' hf ((eqToHom hP).hom x) =
      bandCellEquiv D m hcompact hcrit hf x := by
  subst h
  rw [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply, bandCellEquiv_eq]

end MorseOrientation

end TauCeti

end
