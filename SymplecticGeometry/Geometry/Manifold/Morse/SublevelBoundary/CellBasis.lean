/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Products
public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.BandCells
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.OrientationSign
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints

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
characteristic map only uses that inverse. For two widths `ε' ≤ ε`, the cells cannot be compared
in `(M_{c+ε}, M_{c-ε})`, but they can be compared in `Hₘ(M_b, M_{c-ε'}; ℤ)`, which the inclusion
`(M_b, M_a) ⟶ (M_b, M_{c-ε'})` identifies with `Hₘ(M_b, M_a; ℤ)`. There the cell of width `ε` is
`w ↦ ψ⁻¹(√ε • (w, 0))` and that of width `ε'` is the same map precomposed with the scaling by
`√(ε' / ε)` (`OpenPartialHomeomorph.morseCellMap_smul`). Shrinking the scaling factor from `1` to
`√(ε' / ε)` is a homotopy of maps of pairs into `(M_b, M_{c-ε'})`, since at the factor `s` the
boundary sphere lies on the level `c - ε s² ≤ c - ε'`
(`TauCeti.MorseOrientation.bandCellMap_comp_singularHomologyMap_sublevelPairInclusion`).
The homotopy of pairs is built as in Tau Ceti's `TauCeti.projectiveMomentCellPairHomotopy`, which
moves a Morse characteristic map by rescaling its disc.

Homology is taken with coefficients in `ModuleCat.of ℤ (ULift.{u} ℤ)`, in the universe `u` of `M`,
since singular homology of spaces in `Type u` needs coproducts indexed by `Type u`.

## The orientation of the basis vectors

The sign `normalizedSign` compares `𝔬` with the coordinate orientation of the normalized chart,
and the characteristic map keeps the coordinates. But `TauCeti.diskFundamentalClass` is the
preimage of `1` under `TauCeti.singularHomologyDiskBoundaryPairIso`, which, with the coefficients
`ℤ`, is `(-1) ^ (m (m + 1) / 2)` times the coordinate disc class
(`TauCeti.singularHomologyDiskBoundaryPairIso_inv_apply_one`). So the basis vector of `p` is the
descending disc of `p` oriented by `𝔬` times that sign: the disc with the orientation of `𝔬` for
`m ≡ 0, 3 (mod 4)`, and with the opposite one for `m ≡ 1, 2 (mod 4)`, index `1` included. This
file does not prove that comparison with the coefficients `ULift.{u} ℤ`.

Milnor (§7) takes the descending discs of the critical points, oriented, as a basis of the
relative homology of the band; here each basis vector is such a disc, oriented by `𝔬` up to the
sign `(-1) ^ (m (m + 1) / 2)` above. The identification of that homology with the cells across the
critical level is Milnor's Theorem 3.2 of *Morse Theory*.

## Main declarations

* `TauCeti.MorseOrientation.BandCellChoice`: a width and restrictions of the normalized Morse
  charts, with the charts `TauCeti.MorseOrientation.BandCellChoice.chart`, and
  `TauCeti.MorseOrientation.BandCellChoice.nonempty`.
* `TauCeti.MorseOrientation.bandCellClass`: the class of the cell of `p` in `Hₘ(M_b, M_a; ℤ)`, with
  `TauCeti.MorseOrientation.singularHomologyMap_bandCellClass` and
  `TauCeti.MorseOrientation.eq_bandCellClass_iff`, which characterize it.
* `TauCeti.MorseOrientation.bandCellEquiv` and
  `TauCeti.MorseOrientation.bandCellEquiv_symm_single`: the oriented cell basis.
* `TauCeti.MorseOrientation.bandCellClass_eq` and `TauCeti.MorseOrientation.bandCellEquiv_eq`:
  the class of a cell and the oriented cell basis do not depend on the choices.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2.
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §7.
-/

public section

noncomputable section

open CategoryTheory Function Limits Set Metric Module
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti

section SublevelPair

/-- For a map of pairs `φ` into the pair `(t, s)` of nested subsets `s ⊆ t` of `Y`, the image of a
point `x` of the second space of the source, as a point of `Y`, is the image of `x` in the first
space. -/
theorem _root_.TopPair.coe_hom_snd_apply_ofInclusion {P : TopPair.{u}} {Y : _root_.TopCat.{u}}
    {s t : Set Y} {hst : s ⊆ t} (φ : P ⟶ TopPair.ofInclusion hst) (x : P.snd) :
    (TopPair.Hom.snd φ x).val = (TopPair.Hom.fst φ (P.map x)).val :=
  congrArg Subtype.val (TopPair.Hom.w_apply φ x)

/-- Followed by an inclusion of sublevel pairs, a map of pairs into a sublevel pair takes the same
values. -/
theorem coe_hom_fst_comp_sublevelPairInclusion_apply {X : Type u} [TopologicalSpace X]
    {β : Type*} [Preorder β] {f : X → β} {P : TopPair.{u}} {a b a' b' : β} (h : a ≤ b)
    (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (φ : P ⟶ sublevelPair f h) (x : P.fst) :
    (TopPair.Hom.fst (φ ≫ sublevelPairInclusion f h h' ha hb) x).val =
      (TopPair.Hom.fst φ x).val := by
  rw [TopPair.Hom.fst_comp, sublevelPairInclusion_fst, ConcreteCategory.comp_apply]
  exact Set.coe_inclusion (sublevel_mono f hb) _

end SublevelPair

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
  TopPair.singularHomologyMap ((D.chart p.val).toOpenPartialHomeomorph.morseCharacteristicPairMap
      (k := m) (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
        (D.closedBall_subset_chart_target p.val))
      (by obtain ⟨p, rfl⟩ := p; exact D.eq_quadratic p)
      (by obtain ⟨p, rfl⟩ := p; exact manifoldMorseIndex_le_finrank)
      D.ε_pos.le) (ModuleCat.of ℤ (ULift.{u} ℤ)) m ≫
    TopPair.singularHomologyMap (sublevelPairInclusion f D.sub_ε_le_add_ε D.sub_ε_le le_rfl
      D.add_ε_le) (ModuleCat.of ℤ (ULift.{u} ℤ)) m

variable {D m} in
/-- The inclusion `(M_b, M_a) ⟶ (M_b, M_{c-ε})` of a band. -/
abbrev bandLowerInclusion (D : 𝔬.BandCellChoice a b c) :
    sublevelPair f (D.le_sub_ε.trans D.sub_ε_le) ⟶ sublevelPair f D.sub_ε_le :=
  sublevelPairInclusion f _ _ D.le_sub_ε le_rfl

/-- The inclusion `(M_b, M_a) ⟶ (M_b, M_{c-ε})` induces an isomorphism on homology, when `f` is
smooth, its band `f⁻¹[a, b]` is compact, and its critical points in the band lie on the level
`c`. -/
theorem isIso_singularHomologyMap_bandLowerInclusion (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c) :
    IsIso (TopPair.singularHomologyMap (bandLowerInclusion D) (ModuleCat.of ℤ (ULift.{u} ℤ)) m) :=
  isIso_singularHomologyMap_sublevelPairInclusion_lower_of_criticalValue hfs hcompact hcrit
    D.ε_pos D.ε_le _ m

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
  haveI := isIso_singularHomologyMap_bandLowerInclusion D m hfs hcompact hcrit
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
  have := isIso_singularHomologyMap_bandLowerInclusion D m hfs hcompact hcrit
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
  have := isIso_singularHomologyMap_bandLowerInclusion D m hfs hcompact hcrit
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
  haveI := isIso_singularHomologyMap_bandLowerInclusion D m hf.contMDiff hcompact hcrit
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
With the coefficients `ℤ`, that generator is `(-1) ^ (m (m + 1) / 2)` times the coordinate disc
class (`TauCeti.singularHomologyDiskBoundaryPairIso_inv_apply_one`), so this vector is the
descending disc of `p` oriented by `𝔬` only up to that sign. -/
theorem bandCellEquiv_symm_single
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    (bandCellEquiv D m hcompact hcrit hf).symm (Finsupp.single p 1) =
      ((𝔬.normalizedSign p.val.val : ℤˣ) : ℤ) •
        bandCellClass D m hf.contMDiff hcompact hcrit p := by
  simp only [bandCellEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Finsupp.mapRange.linearEquiv_symm, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
  rw [ULift.moduleEquiv_symm_apply]
  rw [ModuleCat.coprodLinearEquivFinsupp_symm_single]
  rw [Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, ← ConcreteCategory.comp_apply]
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, asIso_hom, asIso_inv, Category.assoc,
    Sigma.ι_mapIso_inv_assoc, Sigma.ι_comp_desc_assoc, ConcreteCategory.comp_apply]
  -- The inverse of multiplication by a unit is multiplication by its inverse.
  have h2 : ConcreteCategory.hom
      (LinearEquiv.smulOfUnit (𝔬.normalizedSign p.val.val)).toModuleIso.inv
      (ULift.up 1 : ULift.{u} ℤ) = ((𝔬.normalizedSign p.val.val)⁻¹ : ℤˣ) • ULift.up 1 :=
    (rfl)
  rw [h2, Int.units_inv_eq_self, Units.smul_def, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.map_smul, bandCellClass, asIso_inv, diskFundamentalClass_def]
  -- The left side multiplies by the module structure, the right side by `zsmul`.
  exact int_smul_eq_zsmul _ _ _

/-! ### Independence of the choices -/

/-- The scaling factor `1 - t (1 - √(ε' / ε))` of the radial homotopy from the cell of width `ε` to
the cell of width `ε'`: it runs from `1` at `t = 0` to `√(ε' / ε)` at `t = 1`. -/
private def bandCellScale (ε ε' : ℝ) (t : unitInterval) : ℝ :=
  1 - t * (1 - √(ε' / ε))

private theorem bandCellScale_mem {ε ε' : ℝ} (hε' : 0 ≤ ε') (hε : ε' ≤ ε) (t : unitInterval) :
    √(ε' / ε) ≤ bandCellScale ε ε' t ∧ bandCellScale ε ε' t ≤ 1 := by
  have hr : √(ε' / ε) ≤ 1 := Real.sqrt_le_one.2 (div_le_one_of_le₀ hε (hε'.trans hε))
  have ht0 := unitInterval.nonneg t
  have ht1 := unitInterval.le_one t
  constructor <;> simp only [bandCellScale] <;> nlinarith

private theorem le_mul_bandCellScale_sq {ε ε' : ℝ} (hε' : 0 < ε') (hε : ε' ≤ ε)
    (t : unitInterval) : ε' ≤ ε * bandCellScale ε ε' t ^ 2 := by
  have h := (bandCellScale_mem hε'.le hε t).1
  calc ε' = ε * √(ε' / ε) ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hε'.le (hε'.le.trans hε)),
          mul_div_cancel₀ _ (hε'.trans_le hε).ne']
    _ ≤ ε * bandCellScale ε ε' t ^ 2 := by
        gcongr
        exact (hε'.trans_le hε).le

variable {m}

/-- The radial homotopy between the cells of a critical point `p` for two choices `D` and `D'`
with `D'.ε ≤ D.ε`, as maps of pairs `(Dᵐ, ∂Dᵐ) → (M_b, M_{c-ε'})`: at time `t` it sends `w` to
`ψ⁻¹(√ε • (s w, 0))`, where `ψ` is the normalized Morse chart at `p` and `s` runs from `1` to
`√(ε' / ε)`. Its boundary spheres stay in `M_{c-ε'}`, since `f = c - ε s²` there. -/
private def bandCellHomotopy (D D' : 𝔬.BandCellChoice a b c) (hε : D'.ε ≤ D.ε)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c}) :
    TopPair.Homotopy
      ((D.chart p).toOpenPartialHomeomorph.morseCharacteristicPairMap
          (k := manifoldMorseIndex 𝓘(ℝ, E) f (p : M))
          (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
            (D.closedBall_subset_chart_target p)) (D.eq_quadratic p) manifoldMorseIndex_le_finrank
          D.ε_pos.le ≫
        sublevelPairInclusion f D.sub_ε_le_add_ε D.sub_ε_le le_rfl D.add_ε_le ≫
        sublevelPairInclusion f D.sub_ε_le D'.sub_ε_le (by linarith) le_rfl)
      ((D'.chart p).toOpenPartialHomeomorph.morseCharacteristicPairMap
          (k := manifoldMorseIndex 𝓘(ℝ, E) f (p : M))
          (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
            (D'.closedBall_subset_chart_target p)) (D'.eq_quadratic p)
          manifoldMorseIndex_le_finrank D'.ε_pos.le ≫
        sublevelPairInclusion f D'.sub_ε_le_add_ε D'.sub_ε_le le_rfl D'.add_ε_le) :=
  have hdisc := closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul
    (s := {y : EuclideanSpace ℝ (Fin (finrank ℝ E)) |
      ∀ j : Fin (finrank ℝ E), manifoldMorseIndex 𝓘(ℝ, E) f (p : M) ≤ j.val → y j = 0})
    (D.closedBall_subset_chart_target p)
  have hk : manifoldMorseIndex 𝓘(ℝ, E) f (p : M) ≤ finrank ℝ E := manifoldMorseIndex_le_finrank
  have hnorm (t : unitInterval) (w : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f
      (p : M)))) (hw : ‖w‖ ≤ 1) : ‖bandCellScale D.ε D'.ε t • w‖ ≤ 1 := by
    have h := bandCellScale_mem D'.ε_pos.le hε t
    rw [norm_smul, Real.norm_of_nonneg ((Real.sqrt_nonneg _).trans h.1)]
    nlinarith [norm_nonneg w, (Real.sqrt_nonneg _).trans h.1]
  have hcont : Continuous fun q : unitInterval × TopCat.disk.{u}
      (manifoldMorseIndex 𝓘(ℝ, E) f (p : M)) ↦
      (D.chart p).toOpenPartialHomeomorph.morseCellMap hk D.ε
        (bandCellScale D.ε D'.ε q.1 • q.2.down.val) :=
    (OpenPartialHomeomorph.continuousOn_morseCellMap hdisc hk).comp_continuous
      (by unfold bandCellScale; fun_prop)
      fun q ↦ mem_closedBall_zero_iff.2 (hnorm q.1 _ (mem_closedBall_zero_iff.1 q.2.down.property))
  have hcont' : Continuous fun q : unitInterval × TopCat.diskBoundary.{u}
      (manifoldMorseIndex 𝓘(ℝ, E) f (p : M)) ↦
      (D.chart p).toOpenPartialHomeomorph.morseCellMap hk D.ε
        (bandCellScale D.ε D'.ε q.1 • q.2.down.val) :=
    (OpenPartialHomeomorph.continuousOn_morseCellMap hdisc hk).comp_continuous
      (by unfold bandCellScale; fun_prop) fun q ↦ mem_closedBall_zero_iff.2
        (hnorm q.1 _ (mem_sphere_zero_iff_norm.1 q.2.down.property).le)
  have hend (w : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f (p : M)))) :
      (D.chart p).toOpenPartialHomeomorph.morseCellMap hk D.ε
          (bandCellScale D.ε D'.ε 1 • w) =
        (D'.chart p).toOpenPartialHomeomorph.morseCellMap hk D'.ε w := by
    have hr : bandCellScale D.ε D'.ε 1 = √(D'.ε / D.ε) := by simp [bandCellScale]
    rw [hr, OpenPartialHomeomorph.morseCellMap_smul hk (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg D'.ε_pos.le D.ε_pos.le), mul_div_cancel₀ _ D.ε_pos.ne',
      OpenPartialHomeomorph.morseCellMap_def, OpenPartialHomeomorph.morseCellMap_def]
    -- The open partial homeomorphism of a chart has the inverse of its partial equivalence.
    exact congrFun ((D.coe_chart_symm p).trans (D'.coe_chart_symm p).symm) _
  have hsnd (q : unitInterval × TopCat.diskBoundary.{u}
      (manifoldMorseIndex 𝓘(ℝ, E) f (p : M))) :
      (D.chart p).toOpenPartialHomeomorph.morseCellMap hk D.ε
        (bandCellScale D.ε D'.ε q.1 • q.2.down.val) ∈ {x | f x ≤ c - D'.ε} := by
    have h := bandCellScale_mem D'.ε_pos.le hε q.1
    have hw : ‖bandCellScale D.ε D'.ε q.1 • q.2.down.val‖ = bandCellScale D.ε D'.ε q.1 := by
      rw [norm_smul, Real.norm_of_nonneg ((Real.sqrt_nonneg _).trans h.1),
        mem_sphere_zero_iff_norm.1 q.2.down.property, mul_one]
    rw [mem_ofPred_eq, OpenPartialHomeomorph.apply_morseCellMap_eq_sub_mul_norm_sq
      (ψ := (D.chart p).toOpenPartialHomeomorph) hdisc (D.eq_quadratic p)
      hk D.ε_pos.le (hw.le.trans h.2), hw]
    linarith [le_mul_bandCellScale_sq D'.ε_pos hε q.1]
  { fst :=
      { toFun q := ⟨(D.chart p).toOpenPartialHomeomorph.morseCellMap hk D.ε
            (bandCellScale D.ε D'.ε q.1 • q.2.down.val),
          (OpenPartialHomeomorph.apply_morseCellMap_le hdisc (D.eq_quadratic p) hk
            (hnorm q.1 _ (mem_closedBall_zero_iff.1 q.2.down.property))).trans
            (by linarith [D.add_ε_le, D.ε_pos])⟩
        continuous_toFun := hcont.subtype_mk _
        map_zero_left w := by
          apply Subtype.ext
          rw [sublevelPairInclusion_comp_sublevelPairInclusion,
            coe_hom_fst_comp_sublevelPairInclusion_apply]
          refine Eq.trans ?_ ((congrArg Subtype.val (ConcreteCategory.congr_hom
            (OpenPartialHomeomorph.morseCharacteristicPairMap_fst _ _ _ _) _)).trans
            (OpenPartialHomeomorph.coe_morseCharacteristicMap_apply _ _ _ _ _)).symm
          simp only [bandCellScale, Set.Icc.coe_zero, zero_mul, sub_zero, one_smul]
        map_one_left w := by
          apply Subtype.ext
          rw [coe_hom_fst_comp_sublevelPairInclusion_apply]
          exact (hend _).trans ((congrArg Subtype.val (ConcreteCategory.congr_hom
            (OpenPartialHomeomorph.morseCharacteristicPairMap_fst _ _ _ _) _)).trans
            (OpenPartialHomeomorph.coe_morseCharacteristicMap_apply _ _ _ _ _)).symm }
    snd :=
      { toFun q := ⟨(D.chart p).toOpenPartialHomeomorph.morseCellMap hk D.ε
            (bandCellScale D.ε D'.ε q.1 • q.2.down.val), hsnd q⟩
        continuous_toFun := hcont'.subtype_mk hsnd
        map_zero_left w := by
          apply Subtype.ext
          rw [TopPair.coe_hom_snd_apply_ofInclusion,
            sublevelPairInclusion_comp_sublevelPairInclusion,
            coe_hom_fst_comp_sublevelPairInclusion_apply]
          refine Eq.trans ?_ ((congrArg Subtype.val (ConcreteCategory.congr_hom
            (OpenPartialHomeomorph.morseCharacteristicPairMap_fst _ _ _ _) _)).trans
            (OpenPartialHomeomorph.coe_morseCharacteristicMap_apply _ _ _ _ _)).symm
          simp only [bandCellScale, Set.Icc.coe_zero, zero_mul, sub_zero, one_smul]
          exact congrArg (OpenPartialHomeomorph.morseCellMap _ _ D.ε)
            (TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down _ w).symm
        map_one_left w := by
          apply Subtype.ext
          rw [TopPair.coe_hom_snd_apply_ofInclusion, coe_hom_fst_comp_sublevelPairInclusion_apply]
          refine Eq.trans ?_ ((congrArg Subtype.val (ConcreteCategory.congr_hom
            (OpenPartialHomeomorph.morseCharacteristicPairMap_fst _ _ _ _) _)).trans
            (OpenPartialHomeomorph.coe_morseCharacteristicMap_apply _ _ _ _ _)).symm
          exact (hend _).trans (congrArg (OpenPartialHomeomorph.morseCellMap _ _ D'.ε)
            (TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down _ w).symm) }
    w := by
      ext x
      exact Subtype.ext (congrArg ((fun (t : unitInterval) (v : EuclideanSpace ℝ
        (Fin (manifoldMorseIndex 𝓘(ℝ, E) f (p : M)))) ↦
          (D.chart p).toOpenPartialHomeomorph.morseCellMap hk D.ε (bandCellScale D.ε D'.ε t • v)) _)
        (TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down _ x.1)) }

variable (m)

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
  rw [bandCellMap, bandCellMap, Category.assoc, ← TopPair.singularHomologyMap_comp,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  exact (bandCellHomotopy D D' hε p).congr_singularHomologyMap _ _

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

end MorseOrientation

end TauCeti

end
