/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Products
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.BandCells
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.OrientationSign

/-!
# The oriented cell basis of the homology of a band

Let `f` be a Morse function on a Hausdorff, finite-dimensional, boundaryless manifold `M` modelled
on `E`, with orientation data `𝔬 : TauCeti.MorseOrientation f X`, and write `M_a = {f ≤ a}`. Let
`a < c < b` be such that the band `f⁻¹[a, b]` is compact and every critical point of `f` in it lies
on the level `c`. This file gives the relative homology `Hₘ(M_b, M_a; ℤ)` a basis indexed by the
critical points of index `m` on the level `c`, with the sign of each basis vector fixed by `𝔬`.

The construction depends on explicit choices, collected in
`TauCeti.MorseOrientation.BandCellChoice`: a width `0 < ε ≤ min (c - a) (b - c)` and, at
each critical point `p`, an open set `U p` to which the normalized Morse chart
`TauCeti.MorseChart.normalizedChart (𝔬.chart p)` is restricted, so that the restricted
charts of the level have pairwise disjoint sources and contain the closed ball of radius `√(2ε)`
in their targets. The characteristic map of the cell of `p`
(`OpenPartialHomeomorph.morseCharacteristicPairMap`), followed by the inclusion
`(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_{c-ε})`, sends the fundamental class of `(Dᵐ, ∂Dᵐ)`
(`TauCeti.diskFundamentalClass`) to a class of `Hₘ(M_b, M_{c-ε}; ℤ)`; since the inclusion
`(M_b, M_a) ⟶ (M_b, M_{c-ε})` induces an isomorphism, that class comes from a unique class of
`Hₘ(M_b, M_a; ℤ)`, the class of the cell of `p` (`TauCeti.MorseOrientation.bandCellClass`).
Both isomorphisms are those of
`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_comp_inclusion` and
`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_lower_of_criticalValue`.

The isomorphism `Hₘ(M_b, M_a; ℤ) ≃ₗ[ℤ] (cells of index m →₀ ℤ)`
(`TauCeti.MorseOrientation.bandCellEquiv`) sends the class of the cell of `p`, multiplied by the
sign `TauCeti.MorseOrientation.normalizedSign` of `𝔬` at `p`, to `Finsupp.single p 1`
(`TauCeti.MorseOrientation.bandCellEquiv_symm_single`). The coproduct of copies of the
coefficients is identified with finitely supported functions by Tau Ceti's
`ModuleCat.coprodLinearEquivFinsupp`.

Homology is taken with coefficients in `ModuleCat.of ℤ (ULift.{u} ℤ)`, in the universe `u` of `M`,
since singular homology of spaces in `Type u` needs coproducts indexed by `Type u`.

Milnor (§7) takes the oriented descending discs of the critical points as a basis of the relative
homology of the band, as here; the identification of that homology with the cells across the
critical level is Milnor's Theorem 3.2 of *Morse Theory*.

## Main declarations

* `TauCeti.diskFundamentalClass`: the generator of `Hₘ(Dᵐ, ∂Dᵐ; ℤ)` that Tau Ceti's
  `TauCeti.singularHomologyDiskBoundaryPairIso` sends to `1`.
* `TauCeti.MorseOrientation.BandCellChoice`: a width and restrictions of the normalized Morse
  charts, with the charts `TauCeti.MorseOrientation.BandCellChoice.chart`.
* `TauCeti.MorseOrientation.bandCellClass`: the class of the cell of `p` in `Hₘ(M_b, M_a; ℤ)`, with
  `TauCeti.MorseOrientation.singularHomologyMap_bandCellClass` and
  `TauCeti.MorseOrientation.eq_bandCellClass_iff`, which characterize it.
* `TauCeti.MorseOrientation.bandCellEquiv` and
  `TauCeti.MorseOrientation.bandCellEquiv_symm_single`: the oriented cell basis.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2.
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §7.
-/

public section

noncomputable section

open CategoryTheory Function Limits Set Metric Module
open scoped ContDiff Manifold

universe u

namespace TauCeti

/-- The **fundamental class of the disc pair** `(Dᵐ, ∂Dᵐ)` with integer coefficients: the class that
Tau Ceti's identification `TauCeti.singularHomologyDiskBoundaryPairIso` of `Hₘ(Dᵐ, ∂Dᵐ; ℤ)` with
`ℤ` sends to `1`. For `m = 0` it is the class of the point; for `m = k + 1` its image under the
connecting map is Tau Ceti's standard generator of the reduced homology of the sphere `Sᵏ`
(`TauCeti.reducedSingularHomologyTopCatSphereIso`). -/
def diskFundamentalClass (m : ℕ) :
    (diskBoundaryPair.{u} m).singularHomology (C := ModuleCat.{u} ℤ)
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m :=
  (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).inv (ULift.up 1)

/-- `TauCeti.singularHomologyDiskBoundaryPairIso` sends the fundamental class to `1`. -/
@[simp]
theorem singularHomologyDiskBoundaryPairIso_hom_diskFundamentalClass (m : ℕ) :
    (singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{u} ℤ)) m).hom
      (diskFundamentalClass.{u} m) = ULift.up 1 := by
  rw [diskFundamentalClass, Iso.inv_hom_id_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [FiniteDimensional ℝ E] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseOrientation

variable (𝔬 : MorseOrientation f X) (a b c : ℝ)

/-- **Choices for the cells of a band.** For a band `f⁻¹[a, b]` whose critical points lie on the
level `c`: a width `0 < ε ≤ min (c - a) (b - c)` and open sets `U p`, such that the normalized
Morse charts of `𝔬` at the critical points `p` on the level `c`, restricted to `U p`, have pairwise
disjoint sources, and each contains the closed ball of radius `√(2ε)` about `0` in its target. -/
structure BandCellChoice where
  /-- The width of the narrow band `f⁻¹[c - ε, c + ε]`. -/
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ min (c - a) (b - c)
  /-- The open set to which the normalized Morse chart at `p` is restricted. -/
  U : criticalPoints 𝓘(ℝ, E) f → Set M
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
def chart (p : criticalPoints 𝓘(ℝ, E) f) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) M
      (EuclideanSpace ℝ (Fin (finrank ℝ E))) ∞ :=
  (𝔬.chart p).normalizedChart.restrOpen (D.U p) (D.isOpen_U p)

@[simp]
theorem chart_source (p : criticalPoints 𝓘(ℝ, E) f) :
    (D.chart p).source = (𝔬.chart p).toChart.source ∩ D.U p := by
  rw [chart, PartialDiffeomorph.restrOpen_source, MorseChart.normalizedChart_source]

@[simp]
theorem chart_target (p : criticalPoints 𝓘(ℝ, E) f) :
    (D.chart p).target = (𝔬.chart p).normalizedChart.target ∩
      (𝔬.chart p).normalizedChart.toPartialEquiv.symm ⁻¹' D.U p := by
  rw [chart, PartialDiffeomorph.restrOpen_target]

@[simp]
theorem coe_chart (p : criticalPoints 𝓘(ℝ, E) f) :
    ⇑(D.chart p) = (𝔬.chart p).normalizedChart := by
  rw [chart, PartialDiffeomorph.coe_restrOpen]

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

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A Morse function whose band `f⁻¹[a, b]` is compact has finitely many critical points on a level
`c` strictly between `a` and `b`. -/
theorem _root_.TauCeti.IsMorse.finite_criticalPoints_level (hf : IsMorse 𝓘(ℝ, E) f)
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (hac : a < c) (hcb : c < b) :
    Finite {p : criticalPoints 𝓘(ℝ, E) f // f p = c} := by
  have h := (hf.finite_criticalPoints_inter_level (c := c) (δ := min (c - a) (b - c))
    (le_min (by linarith) (by linarith))
    (Icc_subset_and_isCompact_preimage_Icc hf.contMDiff.continuous hcompact le_rfl).2).to_subtype
  refine Finite.of_injective (fun p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} ↦
    (⟨p, p.val.property, p.property⟩ : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c}))) fun p q h ↦ ?_
  have h' := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h')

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
  have := hf.finite_criticalPoints_level (c := c) hcompact (by linarith [D.le_sub_ε, D.ε_pos])
    (by linarith [D.add_ε_le, D.ε_pos])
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
(`TauCeti.MorseOrientation.bandCellEquiv_symm_single`). -/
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

/-- **The basis vector of a critical point is its signed cell.** The inverse of
`TauCeti.MorseOrientation.bandCellEquiv` sends `Finsupp.single p 1` to the sign of `𝔬` at `p`
times the class of the cell of `p`. -/
theorem bandCellEquiv_symm_single
    (p : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
      manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m}) :
    (bandCellEquiv D m hcompact hcrit hf).symm (Finsupp.single p 1) =
      ((𝔬.normalizedSign p.val.val : ℤˣ) : ℤ) •
        bandCellClass D m hf.contMDiff hcompact hcrit p := by
  simp only [bandCellEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Finsupp.mapRange.linearEquiv_symm, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
  have h1 : (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm (1 : ℤ) = ULift.up 1 := rfl
  rw [h1]
  erw [ModuleCat.coprodLinearEquivFinsupp_symm_single]
  rw [Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, ← ConcreteCategory.comp_apply]
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, asIso_hom, asIso_inv, Category.assoc,
    Sigma.ι_mapIso_inv_assoc, Sigma.ι_comp_desc_assoc, ConcreteCategory.comp_apply]
  -- The inverse of multiplication by a unit is multiplication by its inverse.
  have h2 : ConcreteCategory.hom
      (LinearEquiv.smulOfUnit (𝔬.normalizedSign p.val.val)).toModuleIso.inv
      (ULift.up 1 : ULift.{u} ℤ) = ((𝔬.normalizedSign p.val.val)⁻¹ : ℤˣ) • ULift.up 1 :=
    (rfl)
  rw [h2, Int.units_inv_eq_self, Units.smul_def, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.map_smul, bandCellClass, asIso_inv, diskFundamentalClass]
  -- The left side multiplies by the module structure, the right side by `zsmul`.
  exact int_smul_eq_zsmul _ _ _

end MorseOrientation

end TauCeti

end
