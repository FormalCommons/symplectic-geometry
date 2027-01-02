/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice.Basic
public import SymplecticGeometry.LinearAlgebra.Pi
public import TauCeti.Topology.OpenPartialHomeomorph.ZeroSlice
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.Category.TopPair
import SymplecticGeometry.Topology.OpenPartialHomeomorph.ZeroSlice
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Constructions.Pi

/-!
# The homotopy of slices along an arrow

Let `𝒜` be an implicit atlas with boundary and `I ⊆ I' ⊆ J' ⊆ J ⊆ B` finite sets of indices. The
slice `E_(B ∖ I) × Y_IJ → D_(I,J,B)` at `t = 1_I` (`deformationSlice`), followed by the
comparison map `D_(I,J,B) → D_(I',J',B)` (Tau Ceti's `deformationMap`), lands in the face
`t_(I' ∖ I) = 0` of `D_(I',J',B)`. This file moves it, near a point of the slice, to the slice of
`D_(I',J',B)` at `t = 1_(I')`, by pushing the parameters `t_(I' ∖ I)` from `0` to `1`.

The normal direction is read in a chart. Write `C = ψ_(I'J')⁻¹(Y_(II'))` for the points of the
slice `Y_(I'J')` over the slice `Y_(II')`: these are the points of `Y_(IJ')` inside `Y_(I'J')`
(`preimage_regLocusSliceFootprint_regLocusSlice`). Let `e : Y_(I'J') ⇀ E_(I' ∖ I) × H` be an
open partial homeomorphism that cuts out `C` by the vanishing of its first coordinate, and whose
first coordinate is the obstruction `s_(I' ∖ I) ∘ ψ_(I'J')`: a normal slice chart of the normal
coordinate of `isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint`, through
`SymplecticGeometry.IsNormalSliceChart.fst_eq` and
`SymplecticGeometry.IsNormalSliceChart.mem_iff_fst_eq_zero`. Tau Ceti's chart
`n = e.zeroSliceProdChart hC`, `n(v, c) = e⁻¹(v, (e c).2)`, then moves a point `c` of `C` in the
normal direction `v ∈ E_(I' ∖ I)`, with `s_(I' ∖ I)(n(v, c)) = v` and `n(0, c) = c`.

For `x ∈ Y_IJ`, the point `ψ_(J'J)(x)` lies in `C`: it is `regLocusSliceFootprintRestrict`
followed by `regLocusSlicePreimageHomeomorph`. Split
`f ∈ F = E_(B ∖ I)` as `(f|_(B ∖ I'), f_(I' ∖ I))` by `LinearEquiv.piFinsetSdiffSdiff`, and put
`y_λ = n(λ f_(I' ∖ I), ψ_(J'J)(x))` for `λ ∈ [0, 1]`.

* `deformationArrowSliceDomain`: the set `N_e` of the `(f, x) ∈ F × Y_IJ` for which
  `(λ f_(I' ∖ I), ψ_(J'J)(x))` lies in the source of `n` for every `λ ∈ [0, 1]`. It is open
  (`isOpen_deformationArrowSliceDomain`, by Tau Ceti's tube lemma `isOpen_forall_prodMk_mem`,
  since `[0, 1]` is compact) and contains `(0, x)` exactly when `ψ_(J'J)(x)` lies in the source
  of `e` (`mk_zero_mem_deformationArrowSliceDomain_iff`).
  The source of `n` need not be star-shaped in its first factor, so asking for the whole segment
  is needed.
* `deformationArrowSliceHomotopy : C(unitInterval × N_e, D_(I',J',B))`,
  `(λ, f, x) ↦ (f + s_I(y_λ), 1_I + λ 1_(I' ∖ I), y_λ)`, with `f` extended by zero on `I`
  (`val_deformationArrowSliceHomotopy_apply`). It lies in `D_(I',J',B)` since
  `s_α(y_λ) = λ f_α` for `α ∈ I' ∖ I` (`kuranishi_deformationArrowSliceHomotopy`), and `y_λ` lies
  over `X_(I')^reg`, or over `X_I^reg` when `λ = 0`, where `y_0 = ψ_(J'J)(x)`
  (`val_deformationArrowSliceHomotopy_zero_snd_snd`).
  The proofs use the facts about Tau Ceti's chart `n` in
  `SymplecticGeometry.Topology.OpenPartialHomeomorph.ZeroSlice`: on its source, `n` lands in the
  source of `e` and keeps the first coordinate of `e`.
* `deformationArrowSliceChart : C(N_e, E_(B ∖ I') × Y_(I'J'))`,
  `(f, x) ↦ (f|_(B ∖ I'), n(f_(I' ∖ I), ψ_(J'J)(x)))`.
* `deformationArrowSliceHomotopy_zero`: at `λ = 0` the homotopy is the comparison map after the
  slice of `(I, J)`, since `y_0 = ψ_(J'J)(x)` and `s_I ∘ ψ_(J'J) = s_I` on the domain of
  `ψ_(J'J)`.
* `deformationArrowSliceHomotopy_one`: at `λ = 1` it is the slice of `(I', J')` after
  `deformationArrowSliceChart`.
* `mem_deformationSupport_deformationArrowSliceHomotopy_iff`: for `K ⊆ X`, at every time `λ` the
  homotopy meets the support `Z_K ⊆ D_(I',J',B)` exactly over `{0} × L_K`, where `L_K ⊆ Y_IJ` is
  the set of `preimage_deformationSlice_deformationSupport` for `(I, J)`. For `f ≠ 0` a
  coordinate `f_α`, `α ∈ B ∖ I`, of the point is nonzero; for `f = 0` the point `y_λ` does not
  move, and the case `λ = 0` is that of the comparison map after the slice.
* `mem_deformationSupport_deformationArrowSliceHomotopy_iff_deformationSlice`: hence at every
  time the homotopy meets `Z_K` exactly where the slice of `(I, J)` meets the support of `K` in
  `D_(I,J,B)`; at `λ = 1` this gives
  `deformationSlice_deformationArrowSliceChart_mem_deformationSupport_iff`.
* `deformationArrowSlicePairHomotopy`: hence the homotopy is a homotopy of maps of pairs
  `(N_e, N_e ∖ {0} × L_K) → (D_(I',J',B), D_(I',J',B) ∖ Z_K)` between its two ends, built with
  Tau Ceti's `TopPair.ofSubsetHomotopy`, to which Tau Ceti's
  `TopPair.Homotopy.singularChainComplexMap` applies.

The same holds on the boundary, read in the boundary atlas `𝒜.boundaryAtlas`, for a chart `e`
whose chart `n` maps the pairs of its source whose second coordinate lies in the boundary
`∂Y_(I'J')`, the range of `regLocusSliceBoundaryAtlasInclusion`, into `∂Y_(I'J')` (the hypothesis
`hbd`, a `Set.MapsTo`; `SymplecticGeometry.IsNormalSliceChart.isImage_boundary` gives it for a
normal slice chart, with the manifold boundary of the slice in place of that range). Write
`ι` for `regLocusSliceBoundaryAtlasInclusion`; the footprint map `ψ_(J'J)` keeps the boundary
(`mapsTo_regLocusSliceFootprintRestrict_range_regLocusSliceBoundaryAtlasInclusion`).

* `deformationArrowSliceBoundaryDomain`: the open set of the pairs `(f, x')` of `E_(B ∖ I)` times
  the slice of the boundary atlas at `(I, J)` with `(f, ι x') ∈ N_e`, and its map
  `deformationArrowSliceBoundaryDomainInclusion` to `N_e`.
* `deformationArrowSliceBoundaryHomotopy`, with values in the deformation space of the boundary
  atlas at `(I', J', B)`: Tau Ceti's homeomorphism `deformationBoundaryHomeomorph` sends its value
  at `(λ, f, x')` to that of `deformationArrowSliceHomotopy` at `(λ, f, ι x')`
  (`coe_deformationBoundaryHomeomorph_deformationArrowSliceBoundaryHomotopy`), which lies in the
  physical boundary `∂ₓD_(I',J',B)`.
* `deformationArrowSliceBoundaryChart`, with values in `E_(B ∖ I')` times the slice of the boundary
  atlas at `(I', J')`: the homeomorphism `deformationSliceBoundaryHomeomorph = id × ι` onto the
  boundary slice sends it to `deformationArrowSliceChart` at `(f, ι x')`
  (`coe_deformationSliceBoundaryHomeomorph_deformationArrowSliceBoundaryChart`), so its first
  component is that of `deformationArrowSliceChart` at `(f, ι x')`
  (`deformationArrowSliceBoundaryChart_fst`), and `ι` sends its second component to that of
  `deformationArrowSliceChart` at `(f, ι x')`
  (`regLocusSliceBoundaryAtlasInclusion_deformationArrowSliceBoundaryChart_snd`).
* `deformationArrowSliceBoundaryHomotopy_zero`, `deformationArrowSliceBoundaryHomotopy_one` and
  `mem_deformationSupport_deformationArrowSliceBoundaryHomotopy_iff`: the ends and the support of
  the homotopy on the boundary, in the boundary atlas: at `λ = 0` the comparison map of the
  boundary atlas after its slice of `(I, J)`, at `λ = 1` its slice of `(I', J')` after
  `deformationArrowSliceBoundaryChart`, and the support of `K ∩ ∂X` is met exactly over
  `{0} × L_(K ∩ ∂X)`. They follow from the lemmas for `𝒜` through the injectivity of
  `deformationBoundaryHomeomorph`, Tau Ceti's `deformationBoundaryInclusion_deformationMap` and
  `preimage_deformationBoundaryHomeomorph_deformationSupport`.
* `deformationArrowSliceBoundaryPairHomotopy`: hence a homotopy of maps of pairs between the two
  ends, as `deformationArrowSlicePairHomotopy` is for `𝒜`.
* `deformationArrowSliceHomotopy_mem_deformationBoundary_of_mem` and
  `deformationArrowSliceChart_mem_deformationSliceBoundary_of_mem`: read back in `𝒜`, the homotopy
  sends the points of `N_e` over the boundary slice `deformationSliceBoundary` of `(I, J)` into
  `∂ₓD_(I',J',B)` at every time, and `deformationArrowSliceChart` sends them into the boundary
  slice of `(I', J')`, since each such point is `(f, ι x')` for a point `(f, x')` of the part of
  `N_e` over the boundary.

The homotopy is not equivariant. It serves to compare the local homology of the slices of
`(I, J)` and of `(I', J')` along the comparison map, before invariants are taken.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1
  (the deformation spaces and their comparison maps).
-/

public section

noncomputable section

open Set Topology

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  {I I' J' J B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)

variable {H : Type*} [TopologicalSpace H]
  (e : OpenPartialHomeomorph (𝒜.regLocusSlice hI'J') (((α : ↥(I' \ I)) → E α) × H))
  (hC : ∀ y ∈ e.source, y ∈ 𝒜.regLocusSliceFootprint hI'J' ⁻¹' 𝒜.regLocusSlice hII' ↔
    (e y).1 = 0)
  [Nonempty (𝒜.regLocusSliceFootprint hI'J' ⁻¹' 𝒜.regLocusSlice hII')]

/-- The set `N_e ⊆ E_(B ∖ I) × Y_IJ` of the pairs `(f, x)` for which the chart
`n = e.zeroSliceProdChart hC` is defined at `(λ f_(I' ∖ I), ψ_(J'J)(x))` for every `λ ∈ [0, 1]`,
where `f_(I' ∖ I)` is the second component of the splitting of `f` by
`LinearEquiv.piFinsetSdiffSdiff`. -/
def deformationArrowSliceDomain :
    Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice (hII'.trans (hI'J'.trans hJ'J))) :=
  {p | ∀ t : unitInterval, ((t : ℝ) • (LinearEquiv.piFinsetSdiffSdiff ℝ E hII'
      (hI'J'.trans (hJ'J.trans hJB)) p.1).2, 𝒜.regLocusSlicePreimageHomeomorph hII' hI'J'
        (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J p.2)) ∈
    (e.zeroSliceProdChart hC).source}

variable {𝒜 hII' hI'J' hJ'J hJB e hC}

theorem mem_deformationArrowSliceDomain
    {p : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice (hII'.trans (hI'J'.trans hJ'J))} :
    p ∈ 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC ↔
      ∀ t : unitInterval, ((t : ℝ) • (LinearEquiv.piFinsetSdiffSdiff ℝ E hII'
        (hI'J'.trans (hJ'J.trans hJB)) p.1).2, 𝒜.regLocusSlicePreimageHomeomorph hII' hI'J'
          (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J p.2)) ∈
      (e.zeroSliceProdChart hC).source :=
  Iff.rfl

omit [Nonempty (𝒜.regLocusSliceFootprint hI'J' ⁻¹' 𝒜.regLocusSlice hII')] in
variable (𝒜 hII' hI'J' hJ'J hJB) in
/-- The map `((f, x), λ) ↦ (λ f_(I' ∖ I), ψ_(J'J)(x))`, whose values at `N_e × [0, 1]` lie in the
source of the chart, is continuous. -/
private theorem continuous_arrowSliceChartArg :
    Continuous fun q : (((α : ↥(B \ I)) → E α) ×
        𝒜.regLocusSlice (hII'.trans (hI'J'.trans hJ'J))) × unitInterval ↦
      ((q.2 : ℝ) • (LinearEquiv.piFinsetSdiffSdiff ℝ E hII' (hI'J'.trans (hJ'J.trans hJB))
        q.1.1).2, 𝒜.regLocusSlicePreimageHomeomorph hII' hI'J'
          (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J q.1.2)) :=
  ((continuous_subtypeVal.comp continuous_snd).smul
    ((LinearMap.continuous_of_finiteDimensional (LinearEquiv.piFinsetSdiffSdiff ℝ E hII'
      (hI'J'.trans (hJ'J.trans hJB))).toLinearMap).snd.comp continuous_fst.fst)).prodMk
    ((𝒜.regLocusSlicePreimageHomeomorph hII' hI'J').continuous.comp
      ((𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J).continuous.comp
        continuous_fst.snd))

variable (𝒜 hII' hI'J' hJ'J hJB e hC) in
/-- The set `N_e` is open: the pairs `((f, x), λ)` with `(λ f_(I' ∖ I), ψ_(J'J)(x))` in the
source of the chart form an open set, and `[0, 1]` is compact. -/
theorem isOpen_deformationArrowSliceDomain :
    IsOpen (𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :=
  isOpen_forall_prodMk_mem (ι := id) continuous_id
    ((e.zeroSliceProdChart hC).open_source.preimage
      (continuous_arrowSliceChartArg 𝒜 hII' hI'J' hJ'J hJB))

/-- The set `N_e` contains `(0, x)` exactly when `ψ_(J'J)(x)` lies in the source of `e`. -/
theorem mk_zero_mem_deformationArrowSliceDomain_iff
    {x : 𝒜.regLocusSlice (hII'.trans (hI'J'.trans hJ'J))} :
    (0, x) ∈ 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC ↔
      (𝒜.regLocusSlicePreimageHomeomorph hII' hI'J'
        (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J x) : 𝒜.regLocusSlice hI'J') ∈
        e.source := by
  simp only [mem_deformationArrowSliceDomain, map_zero, Prod.snd_zero, smul_zero]
  exact ⟨fun h ↦ ((e.mem_zeroSliceProdChart_source hC).1 (h 0)).1,
    fun h _ ↦ e.mk_zero_mem_zeroSliceProdChart_source hC h⟩

/-- The point of the slice `Y_(I'J')` of the homotopy at `(λ, (f, x))`:
`y_λ = n(λ f_(I' ∖ I), ψ_(J'J)(x))`. -/
private def arrowSlicePoint
    (q : unitInterval × 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.regLocusSlice hI'J' :=
  e.zeroSliceProdChart hC ((q.1 : ℝ) • (LinearEquiv.piFinsetSdiffSdiff ℝ E hII'
    (hI'J'.trans (hJ'J.trans hJB)) q.2.val.1).2,
    𝒜.regLocusSlicePreimageHomeomorph hII' hI'J'
      (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J q.2.val.2))

private theorem continuous_arrowSlicePoint :
    Continuous (arrowSlicePoint (𝒜 := 𝒜) (hII' := hII') (hI'J' := hI'J') (hJ'J := hJ'J)
      (hJB := hJB) (e := e) (hC := hC)) :=
  (e.zeroSliceProdChart hC).continuousOn.comp_continuous
    ((continuous_arrowSliceChartArg 𝒜 hII' hI'J' hJ'J hJB).comp
      ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst))
    fun q ↦ q.2.property q.1

/-- At `λ = 0`, `y_0 = ψ_(J'J)(x)`. -/
private theorem arrowSlicePoint_zero
    (p : 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    arrowSlicePoint (0, p) = 𝒜.regLocusSlicePreimageHomeomorph hII' hI'J'
      (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J p.val.2) := by
  have h := p.property 0
  rw [Set.Icc.coe_zero, zero_smul] at h
  rw [arrowSlicePoint, Set.Icc.coe_zero, zero_smul]
  exact e.zeroSliceProdChart_mk_zero hC ((e.mem_zeroSliceProdChart_source hC).1 h).1

variable (hfst : ∀ y ∈ e.source,
  (e y).1 = kuranishiSdiff 𝒜.kuranishi I I' (𝒜.regLocusSliceFootprint hI'J' y))
include hfst

/-- At `α ∈ I' ∖ I`, the obstruction of `y_λ` is `λ f_α`. -/
private theorem kuranishi_arrowSlicePoint
    (q : unitInterval × 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) (α : J')
    (hαI' : α.val ∈ I') (hαI : α.val ∉ I) :
    𝒜.kuranishi J' α (arrowSlicePoint q : T J') =
      (q.1 : ℝ) • q.2.val.1 ⟨α, Finset.mem_sdiff.2 ⟨hJB (hJ'J α.property), hαI⟩⟩ := by
  have hq := q.2.property q.1
  have h := congrFun ((e.apply_zeroSliceProdChart_fst hC hq).symm.trans
    (hfst _ (e.zeroSliceProdChart_apply_mem_source hC hq))) ⟨α, Finset.mem_sdiff.2 ⟨hαI', hαI⟩⟩
  simp only [Pi.smul_apply, LinearEquiv.snd_piFinsetSdiffSdiff_apply, kuranishiSdiff_apply,
    coe_regLocusSliceFootprint_apply, 𝒜.kuranishi_footprintMap] at h
  exact h.symm
/-- The point `(f + s_I(y_λ), 1_I + λ 1_(I' ∖ I), y_λ)` lies in `D_(I',J',B)`. -/
private theorem arrowSliceTriple_mem_deformationSpace
    (q : unitInterval × 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    ((fun α : B ↦ if h : α.val ∈ I then
          𝒜.kuranishi J' ⟨α, hI'J' (hII' h)⟩ (arrowSlicePoint q : T J')
        else q.2.val.1 ⟨α, Finset.mem_sdiff.2 ⟨α.property, h⟩⟩),
      Finset.extendByZero₂ (π := fun _ ↦ ℝ) B
        (fun α : I' ↦ if α.val ∈ I then (1 : ℝ) else (q.1 : ℝ)),
      (arrowSlicePoint q : T J')) ∈ 𝒜.deformationSpace I' (hJ'J.trans hJB) := by
  obtain ⟨hzero, hreg⟩ := 𝒜.mem_regLocusSlice.1 (arrowSlicePoint q).property
  have ht : ∀ α : I', 0 ≤ if α.val ∈ I then (1 : ℝ) else (q.1 : ℝ) := fun α ↦ by
    split_ifs
    · exact zero_le_one
    · exact q.1.property.1
  have hs : ∀ α : J', 𝒜.kuranishi J' α (arrowSlicePoint q : T J') =
      Finset.extendByZero₂ (π := fun _ ↦ ℝ) B
        (fun α : I' ↦ if α.val ∈ I then (1 : ℝ) else (q.1 : ℝ)) ⟨α, hJ'J.trans hJB α.property⟩ •
      (if h : α.val ∈ I then 𝒜.kuranishi J' ⟨α, hI'J' (hII' h)⟩ (arrowSlicePoint q : T J')
        else q.2.val.1 ⟨α, Finset.mem_sdiff.2 ⟨hJB (hJ'J α.property), h⟩⟩) := fun α ↦ by
    by_cases hαI' : α.val ∈ I'
    · rw [Finset.extendByZero₂_of_mem (π := fun _ ↦ ℝ) (i := ⟨α.val, hJB (hJ'J α.property)⟩) _ hαI']
      by_cases hαI : α.val ∈ I
      · simp [hαI]
      · simp only [hαI, ↓reduceIte, ↓reduceDIte]
        exact kuranishi_arrowSlicePoint hfst q α hαI' hαI
    · rw [Finset.extendByZero₂_of_notMem (π := fun _ ↦ ℝ)
        (i := ⟨α.val, hJB (hJ'J α.property)⟩) _ hαI', zero_smul]
      exact mem_kuranishiZeroSet.1 hzero α hαI'
  refine mem_deformationSpace_of_footprintMap_mem hI'J' (hJ'J.trans hJB)
    (fun α ↦ Finset.extendByZero₂_nonneg (π := fun _ ↦ ℝ) ht α)
    (fun α h ↦ Finset.extendByZero₂_of_notMem _ _ h) hs ?_
  rcases eq_or_lt_of_le q.1.property.1 with h0 | hpos
  · -- At `λ = 0` the positive indices are `I`, and `y_0 = ψ_(J'J)(x)` lies over `X_I^reg`.
    have hS : positiveIndices (Finset.extendByZero₂ (π := fun _ ↦ ℝ) B
        (fun α : I' ↦ if α.val ∈ I then (1 : ℝ) else (q.1 : ℝ))) = I := by
      ext α
      simp only [mem_positiveIndices, Finset.extendByZero₂_pos_iff (π := fun _ ↦ ℝ), ← h0]
      refine ⟨fun ⟨_, h, hα⟩ ↦ ?_, fun h ↦ ⟨hJB (hJ'J (hI'J' (hII' h))), hII' h, by simp [h]⟩⟩
      by_contra hαI
      simp [hαI] at hα
    have hy0 := arrowSlicePoint_zero q.2
    rw [show ((0 : unitInterval), q.2) = q from Prod.ext (Subtype.ext h0) rfl] at hy0
    have hmem : (arrowSlicePoint q : 𝒜.regLocus J') ∈ 𝒜.regLocusSlice (hII'.trans hI'J') := by
      rw [hy0, coe_regLocusSlicePreimageHomeomorph_apply, coe_inclusion]
      exact (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J q.2.val.2).property
    obtain ⟨hIJ', hregI⟩ := 𝒜.mem_regLocusSlice.1 hmem
    exact (𝒜.footprintMap_mem_regLocus_congr _ (hII'.trans hI'J') _ hIJ' hS).2 hregI
  · -- For `λ > 0` the positive indices are `I'`, and `y_λ` lies in the slice over `X_(I')^reg`.
    have hS : positiveIndices (Finset.extendByZero₂ (π := fun _ ↦ ℝ) B
        (fun α : I' ↦ if α.val ∈ I then (1 : ℝ) else (q.1 : ℝ))) = I' := by
      ext α
      simp only [mem_positiveIndices, Finset.extendByZero₂_pos_iff (π := fun _ ↦ ℝ)]
      refine ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨hJB (hJ'J (hI'J' h)), h, ?_⟩⟩
      split_ifs
      · exact one_pos
      · exact hpos
    exact (𝒜.footprintMap_mem_regLocus_congr _ hI'J' _ hzero hS).2 hreg

variable (𝒜 hII' hI'J' hJ'J hJB e hC) in
/-- **The homotopy of slices along an arrow.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B` and a chart `e` of
`Y_(I'J')` that cuts out `C = ψ_(I'J')⁻¹(Y_(II'))` by its first coordinate
`s_(I' ∖ I) ∘ ψ_(I'J')`, the continuous map `[0, 1] × N_e → D_(I',J',B)`,
`(λ, f, x) ↦ (f + s_I(y_λ), 1_I + λ 1_(I' ∖ I), y_λ)` with
`y_λ = n(λ f_(I' ∖ I), ψ_(J'J)(x))`, `n = e.zeroSliceProdChart hC`, and `f` extended by zero on
`I`. -/
def deformationArrowSliceHomotopy :
    C(unitInterval × 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC,
      𝒜.deformationSpace I' (hJ'J.trans hJB)) where
  toFun q := ⟨_, arrowSliceTriple_mem_deformationSpace hfst q⟩
  continuous_toFun := by
    have hy : Continuous fun q : unitInterval ×
        𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC ↦ (arrowSlicePoint q : T J') :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_arrowSlicePoint)
    refine (Continuous.prodMk (continuous_pi fun α ↦ ?_) (((Finset.continuous_extendByZero₂
      (π := fun _ ↦ ℝ) B).comp (continuous_pi fun α ↦ ?_)).prodMk hy)).subtype_mk _
    · by_cases hα : α.val ∈ I
      · simp only [hα, ↓reduceDIte]
        exact (𝒜.continuous_kuranishi J' _).comp hy
      · simp only [hα, ↓reduceDIte]
        exact (continuous_apply _).comp (continuous_subtypeVal.comp continuous_snd).fst
    · by_cases hα : α.val ∈ I
      · simp only [hα, ↓reduceIte]
        exact continuous_const
      · simp only [hα, ↓reduceIte]
        exact continuous_subtypeVal.comp continuous_fst


/-- The homotopy of slices along an arrow sends `(λ, f, x)` to the point `(e, t, y_λ)` of
`D_(I',J',B)` with `e_α = s_α(y_λ)` for `α ∈ I`, `e_α = f_α` for `α ∈ B ∖ I`, and `t` equal to
`1` on `I`, to `λ` on `I' ∖ I` and to `0` off `I'`, where
`y_λ = n(λ f_(I' ∖ I), ψ_(J'J)(x))`. -/
theorem val_deformationArrowSliceHomotopy_apply
    (q : unitInterval × 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    (𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst q).val =
      (fun α : B ↦ if h : α.val ∈ I then
          𝒜.kuranishi J' ⟨α, hI'J' (hII' h)⟩ (e.zeroSliceProdChart hC ((q.1 : ℝ) •
            (LinearEquiv.piFinsetSdiffSdiff ℝ E hII' (hI'J'.trans (hJ'J.trans hJB)) q.2.val.1).2,
            𝒜.regLocusSlicePreimageHomeomorph hII' hI'J'
              (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J q.2.val.2)) : T J')
        else q.2.val.1 ⟨α, Finset.mem_sdiff.2 ⟨α.property, h⟩⟩,
        Finset.extendByZero₂ (π := fun _ ↦ ℝ) B
          (fun α : I' ↦ if α.val ∈ I then (1 : ℝ) else (q.1 : ℝ)),
        (e.zeroSliceProdChart hC ((q.1 : ℝ) •
            (LinearEquiv.piFinsetSdiffSdiff ℝ E hII' (hI'J'.trans (hJ'J.trans hJB)) q.2.val.1).2,
            𝒜.regLocusSlicePreimageHomeomorph hII' hI'J'
              (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J q.2.val.2)) : T J')) :=
  (rfl)

/-- For `α ∈ I' ∖ I`, the obstruction `s_α` of the point `y_λ` of the homotopy of slices along an
arrow at `(λ, f, x)` is `λ f_α`. -/
theorem kuranishi_deformationArrowSliceHomotopy
    (q : unitInterval × 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) (α : J')
    (hαI' : α.val ∈ I') (hαI : α.val ∉ I) :
    𝒜.kuranishi J' α (𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst q).val.2.2 =
      (q.1 : ℝ) • q.2.val.1 ⟨α, Finset.mem_sdiff.2 ⟨hJB (hJ'J α.property), hαI⟩⟩ :=
  kuranishi_arrowSlicePoint hfst q α hαI' hαI

/-- At `λ = 0`, the point `y_0` of the homotopy of slices along an arrow at `(f, x)` is
`ψ_(J'J)(x)`. -/
theorem val_deformationArrowSliceHomotopy_zero_snd_snd
    (p : 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    (𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst (0, p)).val.2.2 =
      ((𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J p.val.2 : 𝒜.regLocus J') :
        T J') := by
  have h := congrArg (fun y : 𝒜.regLocusSlice hI'J' ↦ (y : T J')) (arrowSlicePoint_zero p)
  simp only [arrowSlicePoint, coe_regLocusSlicePreimageHomeomorph_apply, coe_inclusion] at h
  rw [val_deformationArrowSliceHomotopy_apply]
  exact h

omit hfst in
variable (𝒜 hII' hI'J' hJ'J hJB e hC) in
/-- The map `N_e → E_(B ∖ I') × Y_(I'J')`, `(f, x) ↦ (f|_(B ∖ I'), n(f_(I' ∖ I), ψ_(J'J)(x)))`,
with `f` split by `LinearEquiv.piFinsetSdiffSdiff` and `n = e.zeroSliceProdChart hC`. -/
def deformationArrowSliceChart :
    C(𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC,
      ((α : ↥(B \ I')) → E α) × 𝒜.regLocusSlice hI'J') where
  toFun p := ((LinearEquiv.piFinsetSdiffSdiff ℝ E hII' (hI'J'.trans (hJ'J.trans hJB)) p.val.1).1,
    arrowSlicePoint (1, p))
  continuous_toFun :=
    ((LinearMap.continuous_of_finiteDimensional (LinearEquiv.piFinsetSdiffSdiff ℝ E hII'
      (hI'J'.trans (hJ'J.trans hJB))).toLinearMap).fst.comp continuous_subtypeVal.fst).prodMk
      (continuous_arrowSlicePoint.comp (continuous_const.prodMk continuous_id))

omit hfst in
theorem deformationArrowSliceChart_apply
    (p : 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC p =
      ((LinearEquiv.piFinsetSdiffSdiff ℝ E hII' (hI'J'.trans (hJ'J.trans hJB)) p.val.1).1,
        e.zeroSliceProdChart hC
          ((LinearEquiv.piFinsetSdiffSdiff ℝ E hII' (hI'J'.trans (hJ'J.trans hJB)) p.val.1).2,
          𝒜.regLocusSlicePreimageHomeomorph hII' hI'J'
            (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J p.val.2))) := by
  rw [deformationArrowSliceChart, ContinuousMap.coe_mk, arrowSlicePoint, Set.Icc.coe_one,
    one_smul]

/-- **The homotopy starts at the arrow.** At `λ = 0`, the homotopy of slices along an arrow is
the comparison map `D_(I,J,B) → D_(I',J',B)` (Tau Ceti's `deformationMap`, with `B' = B`) after
the slice `deformationSlice` of `(I, J)`. -/
theorem deformationArrowSliceHomotopy_zero
    (p : 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst (0, p) =
      𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl
        (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB p.val) 0 := by
  have hy := val_deformationArrowSliceHomotopy_zero_snd_snd hfst p
  simp only [val_deformationArrowSliceHomotopy_apply, coe_regLocusSliceFootprintRestrict_apply,
    coe_regLocusSliceFootprint_apply] at hy
  refine Subtype.ext (Prod.ext (funext fun α ↦ ?_) (Prod.ext (funext fun α ↦ ?_) ?_))
  · rw [val_deformationArrowSliceHomotopy_apply, val_deformationMap_fst_of_mem _ _ α α.property,
      val_deformationSlice_apply]
    by_cases hα : α.val ∈ I
    · simp only [hα, ↓reduceDIte, hy, 𝒜.kuranishi_footprintMap]
    · simp [hα]
  · rw [val_deformationMap_snd_fst_of_mem _ _ α α.property, val_deformationSlice_apply]
    by_cases hα : α.val ∈ I
    · simp [val_deformationArrowSliceHomotopy_apply, hα, hII' hα]
    · simp only [val_deformationArrowSliceHomotopy_apply, Icc.coe_zero, zero_smul,
        OpenPartialHomeomorph.zeroSliceProdChart_apply, Subtype.coe_eta, hα, not_false_eq_true,
        Finset.extendByZero₂_of_notMem]
      exact Finset.extendByZero₂_eq_zero_of_forall (u := I) (fun β hβ ↦ by simp [hβ]) hα
  · rw [val_deformationMap_snd_snd, val_deformationArrowSliceHomotopy_apply]
    exact hy.trans (congrArg (𝒜.footprintMap hJ'J) (Subtype.ext
      (by simp [val_deformationSlice_apply])))

/-- **The homotopy ends at the slice of `(I', J')`.** At `λ = 1`, the homotopy of slices along an
arrow is the slice `deformationSlice` of `(I', J')` after `deformationArrowSliceChart`. -/
theorem deformationArrowSliceHomotopy_one
    (p : 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst (1, p) =
      𝒜.deformationSlice hI'J' (hJ'J.trans hJB)
        (𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC p) := by
  refine Subtype.ext (Prod.ext (funext fun α ↦ ?_) (Prod.ext (funext fun α ↦ ?_) ?_))
  · rw [val_deformationArrowSliceHomotopy_apply, val_deformationSlice_apply,
      deformationArrowSliceChart_apply]
    by_cases hα : α.val ∈ I
    · simp [hα, hII' hα]
    · by_cases hα' : α.val ∈ I'
      · have h := kuranishi_deformationArrowSliceHomotopy hfst (1, p) ⟨α, hI'J' hα'⟩ hα' hα
        simp only [val_deformationArrowSliceHomotopy_apply, Set.Icc.coe_one, one_smul] at h
        simp only [hα, hα', ↓reduceDIte, h]
      · simp [hα, hα']
  · rw [val_deformationSlice_apply]
    by_cases hα : α.val ∈ I'
    · simp [val_deformationArrowSliceHomotopy_apply, hα]
    · simp [val_deformationArrowSliceHomotopy_apply, hα]
  · rw [val_deformationSlice_apply, val_deformationArrowSliceHomotopy_apply,
      deformationArrowSliceChart_apply, Set.Icc.coe_one, one_smul]

/-- **The homotopy meets the support only over `{0} × L_K`.** For `K ⊆ X` and every `λ ∈ [0, 1]`,
the point of the homotopy of slices along an arrow at `(λ, f, x)` lies in the support
`Z_K ⊆ D_(I',J',B)` if and only if `f = 0` and `x ∈ L_K`, where `L_K ⊆ Y_IJ` is the image of the
points of `W_IJ = regZeroSetSlice` whose footprint in `X` lies in `K`, as in
`preimage_deformationSlice_deformationSupport` for `(I, J)`. -/
theorem mem_deformationSupport_deformationArrowSliceHomotopy_iff {K : Set X}
    (q : unitInterval × 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst q ∈
        𝒜.deformationSupport I' (hJ'J.trans hJB) K ↔
      q.2.val.1 = 0 ∧ q.2.val.2 ∈ 𝒜.regZeroSetSliceInclusion (hII'.trans (hI'J'.trans hJ'J)) ''
        ((fun z : 𝒜.regZeroSetSlice (hII'.trans (hI'J'.trans hJ'J)) ↦
          (𝒜.regZeroSetFootprint J z.val : X)) ⁻¹' K) := by
  obtain ⟨t, p⟩ := q
  -- At `λ = 0` the homotopy is the arrow after the slice, whose support is known.
  have h0 : 𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst (0, p) ∈
      𝒜.deformationSupport I' (hJ'J.trans hJB) K ↔
        p.val ∈ 𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB ⁻¹'
          𝒜.deformationSupport I hJB K := by
    rw [deformationArrowSliceHomotopy_zero, deformationMap_mem_deformationSupport_iff,
      and_iff_left rfl, mem_preimage]
  rw [preimage_deformationSlice_deformationSupport, mem_prod, mem_singleton_iff] at h0
  -- On the support, the coordinates `f_α`, `α ∈ B ∖ I`, vanish.
  have hf : ∀ s : unitInterval,
      𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst (s, p) ∈
        𝒜.deformationSupport I' (hJ'J.trans hJB) K → p.val.1 = 0 := fun s h ↦ funext fun α ↦ by
    have hα := congrFun (mem_deformationSupport.1 h).1 ⟨α, Finset.sdiff_subset α.property⟩
    simpa [val_deformationArrowSliceHomotopy_apply, (Finset.mem_sdiff.1 α.property).2] using hα
  by_cases hp : p.val.1 = 0
  · -- For `f = 0` the point `y_λ` and the obstruction coordinate do not depend on `λ`.
    refine Iff.trans ?_ h0
    simp only [mem_deformationSupport, val_deformationArrowSliceHomotopy_apply, hp, map_zero,
      Prod.snd_zero, smul_zero]
  · exact iff_of_false (fun h ↦ hp (hf t h)) fun h ↦ hp h.1

/-- **The homotopy meets the support where the slice of `(I, J)` does.** For `K ⊆ X` and every
`λ ∈ [0, 1]`, the point of the homotopy of slices along an arrow at `(λ, p)` lies in the support
`Z_K ⊆ D_(I',J',B)` if and only if the slice of `(I, J)` sends `p` into the support
`Z_K ⊆ D_(I,J,B)`. -/
theorem mem_deformationSupport_deformationArrowSliceHomotopy_iff_deformationSlice {K : Set X}
    (q : unitInterval × 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst q ∈
        𝒜.deformationSupport I' (hJ'J.trans hJB) K ↔
      𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB q.2.val ∈
        𝒜.deformationSupport I hJB K := by
  rw [mem_deformationSupport_deformationArrowSliceHomotopy_iff hfst q,
    ← mem_deformationSupport_deformationArrowSliceHomotopy_iff hfst (0, q.2),
    deformationArrowSliceHomotopy_zero hfst, deformationMap_mem_deformationSupport_iff,
    and_iff_left rfl]

/-- **The two slices of a point of `N_e` meet the supports together.** For `K ⊆ X` and
`p ∈ N_e`, the slice of `(I', J')` sends `deformationArrowSliceChart p` into the support
`Z_K ⊆ D_(I',J',B)` if and only if the slice of `(I, J)` sends `p` into the support
`Z_K ⊆ D_(I,J,B)`. -/
theorem deformationSlice_deformationArrowSliceChart_mem_deformationSupport_iff {K : Set X}
    (p : 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationSlice hI'J' (hJ'J.trans hJB)
        (𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC p) ∈
        𝒜.deformationSupport I' (hJ'J.trans hJB) K ↔
      𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB p.val ∈
        𝒜.deformationSupport I hJB K := by
  rw [← deformationArrowSliceHomotopy_one hfst,
    mem_deformationSupport_deformationArrowSliceHomotopy_iff_deformationSlice hfst]

variable (𝒜 hII' hI'J' hJ'J hJB e hC) (K : Set X) in
/-- **The homotopy of slices along an arrow as a homotopy of pairs.** For `K ⊆ X`, the homotopy
of slices along an arrow is a homotopy between the maps of pairs
`(N_e, N_e ∖ {0} × L_K) → (D_(I',J',B), D_(I',J',B) ∖ Z_K)` given by its two ends: the
comparison map `D_(I,J,B) → D_(I',J',B)` after the slice of `(I, J)`
(`deformationArrowSliceHomotopy_zero`), and the slice of `(I', J')` after
`deformationArrowSliceChart` (`deformationArrowSliceHomotopy_one`). Here `L_K ⊆ Y_IJ` is the set
of `preimage_deformationSlice_deformationSupport` for `(I, J)`, and the homotopy keeps
`N_e ∖ {0} × L_K` off `Z_K` at every time by
`mem_deformationSupport_deformationArrowSliceHomotopy_iff`. -/
def deformationArrowSlicePairHomotopy :
    TopPair.Homotopy
      (TopPair.ofSubsetMap
        (B := (Subtype.val ⁻¹' ({0} ×ˢ (𝒜.regZeroSetSliceInclusion
          (hII'.trans (hI'J'.trans hJ'J)) '' ((fun z : 𝒜.regZeroSetSlice
            (hII'.trans (hI'J'.trans hJ'J)) ↦ (𝒜.regZeroSetFootprint J z.val : X)) ⁻¹' K))) :
          Set (TopCat.of (𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC)))ᶜ)
        (B' := ((𝒜.deformationSupport I' (hJ'J.trans hJB) K)ᶜ :
          Set (TopCat.of (𝒜.deformationSpace I' (hJ'J.trans hJB)))))
        (TopCat.ofHom ⟨fun p ↦ 𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl
            (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB p.val) 0,
          𝒜.continuous_deformationMap.comp
            (((𝒜.deformationSlice _ hJB).continuous.comp continuous_subtypeVal).prodMk
              continuous_const)⟩)
        fun p hp h ↦ hp ((mem_deformationSupport_deformationArrowSliceHomotopy_iff hfst
          (0, p)).1 (by
            rwa [TopCat.ofHom_apply, ContinuousMap.coe_mk,
              ← deformationArrowSliceHomotopy_zero hfst] at h)))
      (TopPair.ofSubsetMap (TopCat.ofHom ((𝒜.deformationSlice hI'J' (hJ'J.trans hJB)).comp
          (𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC)))
        fun p hp h ↦ hp ((mem_deformationSupport_deformationArrowSliceHomotopy_iff hfst
          (1, p)).1 (by
            rwa [TopCat.ofHom_apply, ContinuousMap.comp_apply,
              ← deformationArrowSliceHomotopy_one hfst] at h))) :=
  TopPair.ofSubsetHomotopy
    { toContinuousMap := 𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst
      map_zero_left p := by
        rw [TopCat.hom_ofHom, ContinuousMap.coe_mk, ContinuousMap.toFun_eq_coe,
          deformationArrowSliceHomotopy_zero hfst]
      map_one_left p := by
        rw [TopCat.hom_ofHom, ContinuousMap.comp_apply, ContinuousMap.toFun_eq_coe,
          deformationArrowSliceHomotopy_one hfst] }
    fun s p hp h ↦ (mem_compl_iff _ _).1 hp
      ((mem_deformationSupport_deformationArrowSliceHomotopy_iff hfst (s, p)).1 h)

/-- The homotopy of ambient spaces of `deformationArrowSlicePairHomotopy` is the homotopy of
slices along an arrow. -/
@[simp]
theorem deformationArrowSlicePairHomotopy_fst_apply (K : Set X)
    (q : unitInterval × 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    (𝒜.deformationArrowSlicePairHomotopy hII' hI'J' hJ'J hJB e hC hfst K).fst q =
      𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst q := by
  rw [deformationArrowSlicePairHomotopy, TopPair.ofSubsetHomotopy_fst_apply,
    ← ContinuousMap.Homotopy.coe_toContinuousMap]

/-! ### The homotopy on the boundary, read in the boundary atlas -/

section Boundary

omit hfst in
variable (𝒜 hII' hI'J' hJ'J hJB e hC) in
/-- The part of `N_e` over the boundary `∂Y_IJ`, read in the boundary atlas: the set of the pairs
`(f, x')` of `E_(B ∖ I)` times the slice of `𝒜.boundaryAtlas` at `(I, J)` for which `(f, ι x')`
lies in `N_e = deformationArrowSliceDomain`, where `ι` is `regLocusSliceBoundaryAtlasInclusion`.
So `(λ f_(I' ∖ I), ψ_(J'J)(ι x'))` lies in the source of `n = e.zeroSliceProdChart hC` for every
`λ ∈ [0, 1]`. -/
def deformationArrowSliceBoundaryDomain :
    Set (((α : ↥(B \ I)) → E α) ×
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice (hII'.trans (hI'J'.trans hJ'J))) :=
  Prod.map id (𝒜.regLocusSliceBoundaryAtlasInclusion (hII'.trans (hI'J'.trans hJ'J))) ⁻¹'
    𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC

omit hfst in
theorem mem_deformationArrowSliceBoundaryDomain
    {p : ((α : ↥(B \ I)) → E α) ×
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice (hII'.trans (hI'J'.trans hJ'J))} :
    p ∈ 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC ↔
      (p.1, 𝒜.regLocusSliceBoundaryAtlasInclusion _ p.2) ∈
        𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC :=
  Iff.rfl

omit hfst in
variable (𝒜 hII' hI'J' hJ'J hJB e hC) in
/-- The part of `N_e` over the boundary is open, as the preimage of the open set `N_e`. -/
theorem isOpen_deformationArrowSliceBoundaryDomain :
    IsOpen (𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :=
  (isOpen_deformationArrowSliceDomain 𝒜 hII' hI'J' hJ'J hJB e hC).preimage
    (continuous_id.prodMap (ContinuousMap.continuous _))

omit hfst in
variable (𝒜 hII' hI'J' hJ'J hJB e hC) in
/-- The map `(f, x') ↦ (f, ι x')` from the part of `N_e` over the boundary, read in the boundary
atlas, to `N_e`, with `ι = regLocusSliceBoundaryAtlasInclusion`: the restriction of `id × ι` to
the preimage of `N_e`. -/
def deformationArrowSliceBoundaryDomainInclusion :
    C(𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC,
      𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :=
  ((ContinuousMap.id _).prodMap
      (𝒜.regLocusSliceBoundaryAtlasInclusion (hII'.trans (hI'J'.trans hJ'J)))).restrictPreimage
    (𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC)

omit hfst in
@[simp]
theorem coe_deformationArrowSliceBoundaryDomainInclusion_apply
    (p : 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    (𝒜.deformationArrowSliceBoundaryDomainInclusion hII' hI'J' hJ'J hJB e hC p :
        ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice (hII'.trans (hI'J'.trans hJ'J))) =
      (p.val.1, 𝒜.regLocusSliceBoundaryAtlasInclusion _ p.val.2) :=
  (rfl)

variable (hbd : MapsTo (e.zeroSliceProdChart hC)
  ((e.zeroSliceProdChart hC).source ∩
    Prod.snd ⁻¹' (Subtype.val ⁻¹' range (𝒜.regLocusSliceBoundaryAtlasInclusion hI'J')))
  (range (𝒜.regLocusSliceBoundaryAtlasInclusion hI'J')))

omit hfst in
include hbd in
/-- On the part of `N_e` over the boundary, the chart `n` sends `(λ f_(I' ∖ I), ψ_(J'J)(ι x'))`
to the boundary of `Y_(I'J')`, the range of `regLocusSliceBoundaryAtlasInclusion`. -/
private theorem zeroSliceProdChart_mem_range_regLocusSliceBoundaryAtlasInclusion
    (p : 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) (t : unitInterval) :
    e.zeroSliceProdChart hC ((t : ℝ) • (LinearEquiv.piFinsetSdiffSdiff ℝ E hII'
      (hI'J'.trans (hJ'J.trans hJB)) p.val.1).2, 𝒜.regLocusSlicePreimageHomeomorph hII' hI'J'
        (𝒜.regLocusSliceFootprintRestrict (hII'.trans hI'J') hJ'J
          (𝒜.regLocusSliceBoundaryAtlasInclusion _ p.val.2))) ∈
      range (𝒜.regLocusSliceBoundaryAtlasInclusion hI'J') := by
  refine hbd ⟨p.property t, ?_⟩
  have h := 𝒜.mapsTo_regLocusSliceFootprintRestrict_range_regLocusSliceBoundaryAtlasInclusion
    (hII'.trans hI'J') hJ'J (mem_range_self p.val.2)
  rw [range_regLocusSliceBoundaryAtlasInclusion, mem_preimage] at h
  rwa [mem_preimage, mem_preimage, range_regLocusSliceBoundaryAtlasInclusion, mem_preimage,
    coe_regLocusSlicePreimageHomeomorph_apply, coe_inclusion]

include hbd in
/-- The homotopy of slices along an arrow sends the points of `N_e` over the boundary to the
physical boundary `∂ₓD_(I',J',B)`. -/
private theorem deformationArrowSliceHomotopy_mem_deformationBoundary
    (q : unitInterval × 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst
        (q.1, 𝒜.deformationArrowSliceBoundaryDomainInclusion hII' hI'J' hJ'J hJB e hC q.2) ∈
      𝒜.deformationBoundary I' (hJ'J.trans hJB) := by
  obtain ⟨y, hy⟩ := zeroSliceProdChart_mem_range_regLocusSliceBoundaryAtlasInclusion hbd q.2 q.1
  rw [mem_deformationBoundary, val_deformationArrowSliceHomotopy_apply,
    coe_deformationArrowSliceBoundaryDomainInclusion_apply, ← hy,
    coe_regLocusSliceBoundaryAtlasInclusion_apply, coe_regLocusBoundaryAtlasInclusion_apply]
  exact (y.val : 𝒜.boundary J').property

variable (𝒜 hII' hI'J' hJ'J hJB e hC) in
/-- **The homotopy of slices along an arrow on the boundary.** For a chart `e` as in
`deformationArrowSliceHomotopy` whose chart `n = e.zeroSliceProdChart hC` keeps the boundary of
`Y_(I'J')`, the continuous map from `[0, 1]` times the part of `N_e` over the boundary to the
deformation space of `𝒜.boundaryAtlas` at `(I', J', B)` that Tau Ceti's homeomorphism
`deformationBoundaryHomeomorph` sends to the homotopy of slices along an arrow at `(λ, f, ι x')`
(`coe_deformationBoundaryHomeomorph_deformationArrowSliceBoundaryHomotopy`). -/
def deformationArrowSliceBoundaryHomotopy :
    C(unitInterval × 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC,
      𝒜.boundaryAtlas.deformationSpace I' (hJ'J.trans hJB)) where
  toFun q := (𝒜.deformationBoundaryHomeomorph I' (hJ'J.trans hJB)).symm
    ⟨_, deformationArrowSliceHomotopy_mem_deformationBoundary hfst hbd q⟩
  continuous_toFun := (Homeomorph.continuous _).comp
    (((𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst).continuous.comp
      (continuous_fst.prodMk ((ContinuousMap.continuous _).comp continuous_snd))).subtype_mk _)

/-- **The homotopy on the boundary is the restriction of the homotopy.** Tau Ceti's
homeomorphism `deformationBoundaryHomeomorph` onto the physical boundary sends the homotopy of
slices along an arrow on the boundary at `(λ, f, x')`, read in `D_(I',J',B)`, to the homotopy of
slices along an arrow at `(λ, f, ι x')`, with `ι = regLocusSliceBoundaryAtlasInclusion`. -/
theorem coe_deformationBoundaryHomeomorph_deformationArrowSliceBoundaryHomotopy
    (q : unitInterval × 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    (𝒜.deformationBoundaryHomeomorph I' (hJ'J.trans hJB)
        (𝒜.deformationArrowSliceBoundaryHomotopy hII' hI'J' hJ'J hJB e hC hfst hbd q) :
        𝒜.deformationSpace I' (hJ'J.trans hJB)) =
      𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst
        (q.1, 𝒜.deformationArrowSliceBoundaryDomainInclusion hII' hI'J' hJ'J hJB e hC q.2) := by
  rw [deformationArrowSliceBoundaryHomotopy, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]

omit hfst in
include hbd in
/-- `deformationArrowSliceChart` sends the image under `id × ι` of a point of the part of `N_e`
over the boundary into the boundary slice `deformationSliceBoundary` of `(I', J', B)`. -/
private theorem deformationArrowSliceChart_mem_deformationSliceBoundary
    (p : 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC
        (𝒜.deformationArrowSliceBoundaryDomainInclusion hII' hI'J' hJ'J hJB e hC p) ∈
      𝒜.deformationSliceBoundary hI'J' (hJ'J.trans hJB) := by
  have h := zeroSliceProdChart_mem_range_regLocusSliceBoundaryAtlasInclusion hbd p 1
  rw [Set.Icc.coe_one, one_smul] at h
  rw [← 𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hI'J' (hJ'J.trans hJB)]
  refine ⟨mem_univ _, ?_⟩
  rwa [deformationArrowSliceChart_apply, coe_deformationArrowSliceBoundaryDomainInclusion_apply]

omit hfst in
variable (𝒜 hII' hI'J' hJ'J hJB e hC) in
/-- **The chart on the boundary.** The map from the part of `N_e` over the boundary to
`E_(B ∖ I')` times the slice of `𝒜.boundaryAtlas` at `(I', J')` that
`deformationSliceBoundaryHomeomorph`, the homeomorphism `id × ι` onto the boundary slice of
`(I', J', B)`, sends to `deformationArrowSliceChart` at `(f, ι x')`
(`coe_deformationSliceBoundaryHomeomorph_deformationArrowSliceBoundaryChart`). -/
def deformationArrowSliceBoundaryChart :
    C(𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC,
      ((α : ↥(B \ I')) → E α) × 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hI'J') :=
  (𝒜.deformationSliceBoundaryHomeomorph hI'J' (hJ'J.trans hJB)).symm.toContinuousMap.comp
    (((𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC).comp
      (𝒜.deformationArrowSliceBoundaryDomainInclusion hII' hI'J' hJ'J hJB e hC)).codRestrict _
        (deformationArrowSliceChart_mem_deformationSliceBoundary hbd))

omit hfst in
/-- The homeomorphism `deformationSliceBoundaryHomeomorph` onto the boundary slice sends the chart
on the boundary at `p` to `deformationArrowSliceChart` at `ι p`. -/
theorem coe_deformationSliceBoundaryHomeomorph_deformationArrowSliceBoundaryChart
    (p : 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    (𝒜.deformationSliceBoundaryHomeomorph hI'J' (hJ'J.trans hJB)
        (𝒜.deformationArrowSliceBoundaryChart hII' hI'J' hJ'J hJB e hC hbd p) :
        ((α : ↥(B \ I')) → E α) × 𝒜.regLocusSlice hI'J') =
      𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC
        (𝒜.deformationArrowSliceBoundaryDomainInclusion hII' hI'J' hJ'J hJB e hC p) := by
  rw [deformationArrowSliceBoundaryChart, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, Homeomorph.apply_symm_apply,
    ContinuousMap.coe_codRestrict_apply, ContinuousMap.comp_apply]

omit hfst in
/-- The first component of the chart on the boundary at `p` is that of
`deformationArrowSliceChart` at `ι p`. -/
@[simp]
theorem deformationArrowSliceBoundaryChart_fst
    (p : 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    (𝒜.deformationArrowSliceBoundaryChart hII' hI'J' hJ'J hJB e hC hbd p).1 =
      (𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC
        (𝒜.deformationArrowSliceBoundaryDomainInclusion hII' hI'J' hJ'J hJB e hC p)).1 := by
  rw [← coe_deformationSliceBoundaryHomeomorph_deformationArrowSliceBoundaryChart,
    coe_deformationSliceBoundaryHomeomorph_apply]

omit hfst in
/-- The inclusion `regLocusSliceBoundaryAtlasInclusion` sends the second component of the chart on
the boundary at `p` to the second component of `deformationArrowSliceChart` at `ι p`. -/
@[simp]
theorem regLocusSliceBoundaryAtlasInclusion_deformationArrowSliceBoundaryChart_snd
    (p : 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.regLocusSliceBoundaryAtlasInclusion hI'J'
        (𝒜.deformationArrowSliceBoundaryChart hII' hI'J' hJ'J hJB e hC hbd p).2 =
      (𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC
        (𝒜.deformationArrowSliceBoundaryDomainInclusion hII' hI'J' hJ'J hJB e hC p)).2 := by
  rw [← coe_deformationSliceBoundaryHomeomorph_deformationArrowSliceBoundaryChart,
    coe_deformationSliceBoundaryHomeomorph_apply]

/-- **The homotopy on the boundary starts at the arrow.** At `λ = 0`, the homotopy of slices along
an arrow on the boundary is the comparison map of the boundary atlas (Tau Ceti's
`deformationMap`, with `B' = B`) after the slice `deformationSlice` of the boundary atlas for
`(I, J)`. -/
theorem deformationArrowSliceBoundaryHomotopy_zero
    (p : 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationArrowSliceBoundaryHomotopy hII' hI'J' hJ'J hJB e hC hfst hbd (0, p) =
      𝒜.boundaryAtlas.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl
        (𝒜.boundaryAtlas.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB p.val) 0 := by
  refine (𝒜.deformationBoundaryHomeomorph I' (hJ'J.trans hJB)).injective (Subtype.ext ?_)
  rw [coe_deformationBoundaryHomeomorph_deformationArrowSliceBoundaryHomotopy,
    deformationArrowSliceHomotopy_zero hfst, val_deformationBoundaryHomeomorph,
    deformationBoundaryInclusion_deformationMap, ← val_deformationBoundaryHomeomorph,
    coe_deformationBoundaryHomeomorph_boundaryAtlas_deformationSlice,
    coe_deformationArrowSliceBoundaryDomainInclusion_apply]

/-- **The homotopy on the boundary ends at the slice of `(I', J')`.** At `λ = 1`, the homotopy of
slices along an arrow on the boundary is the slice `deformationSlice` of the boundary atlas for
`(I', J')` after the chart on the boundary `deformationArrowSliceBoundaryChart`. -/
theorem deformationArrowSliceBoundaryHomotopy_one
    (p : 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationArrowSliceBoundaryHomotopy hII' hI'J' hJ'J hJB e hC hfst hbd (1, p) =
      𝒜.boundaryAtlas.deformationSlice hI'J' (hJ'J.trans hJB)
        (𝒜.deformationArrowSliceBoundaryChart hII' hI'J' hJ'J hJB e hC hbd p) := by
  refine (𝒜.deformationBoundaryHomeomorph I' (hJ'J.trans hJB)).injective (Subtype.ext ?_)
  rw [coe_deformationBoundaryHomeomorph_deformationArrowSliceBoundaryHomotopy,
    deformationArrowSliceHomotopy_one hfst,
    coe_deformationBoundaryHomeomorph_boundaryAtlas_deformationSlice,
    deformationArrowSliceBoundaryChart_fst,
    regLocusSliceBoundaryAtlasInclusion_deformationArrowSliceBoundaryChart_snd]

/-- **The homotopy on the boundary meets the support only over `{0} × L_(K ∩ ∂X)`.** For `K ⊆ X`
and every `λ ∈ [0, 1]`, the point of the homotopy of slices along an arrow on the boundary at
`(λ, f, x')` lies in the support of `K ∩ ∂X` in the deformation space of the boundary atlas at
`(I', J', B)` if and only if `f = 0` and `x'` lies in the set `L_(K ∩ ∂X)` of the slice of the
boundary atlas at `(I, J)`: the image of the points of its `regZeroSetSlice` whose footprint in
`∂X` lies in `K`, as in `preimage_deformationSlice_deformationSupport` for the boundary atlas. -/
theorem mem_deformationSupport_deformationArrowSliceBoundaryHomotopy_iff {K : Set X}
    (q : unitInterval × 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    𝒜.deformationArrowSliceBoundaryHomotopy hII' hI'J' hJ'J hJB e hC hfst hbd q ∈
        𝒜.boundaryAtlas.deformationSupport I' (hJ'J.trans hJB) (Subtype.val ⁻¹' K) ↔
      q.2.val.1 = 0 ∧ q.2.val.2 ∈
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceInclusion
          (hII'.trans (hI'J'.trans hJ'J)) ''
          ((fun z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice
              (hII'.trans (hI'J'.trans hJ'J)) ↦
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint J z.val : bd)) ⁻¹'
            (Subtype.val ⁻¹' K)) := by
  rw [← preimage_deformationBoundaryHomeomorph_deformationSupport, mem_preimage, mem_preimage,
    coe_deformationBoundaryHomeomorph_deformationArrowSliceBoundaryHomotopy,
    mem_deformationSupport_deformationArrowSliceHomotopy_iff hfst,
    coe_deformationArrowSliceBoundaryDomainInclusion_apply,
    regLocusSliceBoundaryAtlasInclusion_mem_image_regZeroSetSliceInclusion_iff]

omit hfst in
/-- A point of `N_e` over the boundary slice `deformationSliceBoundary` of `(I, J)` is the image
under `deformationArrowSliceBoundaryDomainInclusion` of a point of the part of `N_e` over the
boundary. -/
private theorem exists_deformationArrowSliceBoundaryDomainInclusion_eq
    {p : 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC}
    (hp : p.val ∈ 𝒜.deformationSliceBoundary (hII'.trans (hI'J'.trans hJ'J)) hJB) :
    ∃ q, 𝒜.deformationArrowSliceBoundaryDomainInclusion hII' hI'J' hJ'J hJB e hC q = p := by
  rw [← 𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion _ hJB] at hp
  obtain ⟨x', hx'⟩ := hp.2
  have hq : (p.val.1, x') ∈ 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC := by
    rw [mem_deformationArrowSliceBoundaryDomain, hx']
    exact p.property
  refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
  rw [coe_deformationArrowSliceBoundaryDomainInclusion_apply, hx']

include hbd in
/-- **The homotopy keeps the boundary.** At every time `λ`, the homotopy of slices along an arrow
sends a point of `N_e` over the boundary slice `deformationSliceBoundary` of `(I, J)` into the
physical boundary `∂ₓD_(I',J',B)`. -/
theorem deformationArrowSliceHomotopy_mem_deformationBoundary_of_mem
    (τ : unitInterval) {p : 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC}
    (hp : p.val ∈ 𝒜.deformationSliceBoundary (hII'.trans (hI'J'.trans hJ'J)) hJB) :
    𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst (τ, p) ∈
      𝒜.deformationBoundary I' (hJ'J.trans hJB) := by
  obtain ⟨q, rfl⟩ := exists_deformationArrowSliceBoundaryDomainInclusion_eq hp
  rw [← coe_deformationBoundaryHomeomorph_deformationArrowSliceBoundaryHomotopy hfst hbd (τ, q)]
  exact Subtype.property _

omit hfst in
include hbd in
/-- **The chart keeps the boundary.** `deformationArrowSliceChart` sends a point of `N_e` over the
boundary slice `deformationSliceBoundary` of `(I, J)` into the boundary slice of `(I', J')`. -/
theorem deformationArrowSliceChart_mem_deformationSliceBoundary_of_mem
    {p : 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC}
    (hp : p.val ∈ 𝒜.deformationSliceBoundary (hII'.trans (hI'J'.trans hJ'J)) hJB) :
    𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC p ∈
      𝒜.deformationSliceBoundary hI'J' (hJ'J.trans hJB) := by
  obtain ⟨q, rfl⟩ := exists_deformationArrowSliceBoundaryDomainInclusion_eq hp
  rw [← coe_deformationSliceBoundaryHomeomorph_deformationArrowSliceBoundaryChart hbd q]
  exact Subtype.property _

variable (𝒜 hII' hI'J' hJ'J hJB e hC) (K : Set X) in
/-- **The homotopy on the boundary as a homotopy of pairs.** For `K ⊆ X`, the homotopy of slices
along an arrow on the boundary is a homotopy between the maps of pairs
`(N_e^∂, N_e^∂ ∖ {0} × L_(K ∩ ∂X)) → (D^∂', D^∂' ∖ Z_(K ∩ ∂X))` given by its two ends, where
`N_e^∂` is the part of `N_e` over the boundary and `D^∂'` the deformation space of the boundary
atlas at `(I', J', B)`: the comparison map of the boundary atlas after its slice of `(I, J)`
(`deformationArrowSliceBoundaryHomotopy_zero`), and the slice of the boundary atlas of `(I', J')`
after `deformationArrowSliceBoundaryChart` (`deformationArrowSliceBoundaryHomotopy_one`). It keeps
`N_e^∂ ∖ {0} × L_(K ∩ ∂X)` off `Z_(K ∩ ∂X)` at every time by
`mem_deformationSupport_deformationArrowSliceBoundaryHomotopy_iff`. -/
def deformationArrowSliceBoundaryPairHomotopy :
    TopPair.Homotopy
      (TopPair.ofSubsetMap
        (B := (Subtype.val ⁻¹' ({0} ×ˢ
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSliceInclusion
            (hII'.trans (hI'J'.trans hJ'J)) ''
            ((fun z : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetSlice
                (hII'.trans (hI'J'.trans hJ'J)) ↦
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regZeroSetFootprint J z.val : bd)) ⁻¹'
              (Subtype.val ⁻¹' K)))) :
          Set (TopCat.of (𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC)))ᶜ)
        (B' := ((𝒜.boundaryAtlas.deformationSupport I' (hJ'J.trans hJB) (Subtype.val ⁻¹' K))ᶜ :
          Set (TopCat.of (𝒜.boundaryAtlas.deformationSpace I' (hJ'J.trans hJB)))))
        (TopCat.ofHom ⟨fun p ↦ 𝒜.boundaryAtlas.deformationMap hII' (hII'.trans hI'J') hJ'J hJB
            subset_rfl (𝒜.boundaryAtlas.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB
              p.val) 0,
          𝒜.boundaryAtlas.continuous_deformationMap.comp
            (((𝒜.boundaryAtlas.deformationSlice _ hJB).continuous.comp
              continuous_subtypeVal).prodMk continuous_const)⟩)
        fun p hp h ↦ hp ((mem_deformationSupport_deformationArrowSliceBoundaryHomotopy_iff hfst hbd
          (0, p)).1 (by
            rwa [TopCat.ofHom_apply, ContinuousMap.coe_mk,
              ← deformationArrowSliceBoundaryHomotopy_zero hfst hbd] at h)))
      (TopPair.ofSubsetMap (TopCat.ofHom
          ((𝒜.boundaryAtlas.deformationSlice hI'J' (hJ'J.trans hJB)).comp
            (𝒜.deformationArrowSliceBoundaryChart hII' hI'J' hJ'J hJB e hC hbd)))
        fun p hp h ↦ hp ((mem_deformationSupport_deformationArrowSliceBoundaryHomotopy_iff hfst hbd
          (1, p)).1 (by
            rwa [TopCat.ofHom_apply, ContinuousMap.comp_apply,
              ← deformationArrowSliceBoundaryHomotopy_one hfst hbd] at h))) :=
  TopPair.ofSubsetHomotopy
    { toContinuousMap := 𝒜.deformationArrowSliceBoundaryHomotopy hII' hI'J' hJ'J hJB e hC hfst hbd
      map_zero_left p := by
        rw [TopCat.hom_ofHom, ContinuousMap.coe_mk, ContinuousMap.toFun_eq_coe,
          deformationArrowSliceBoundaryHomotopy_zero hfst hbd]
      map_one_left p := by
        rw [TopCat.hom_ofHom, ContinuousMap.comp_apply, ContinuousMap.toFun_eq_coe,
          deformationArrowSliceBoundaryHomotopy_one hfst hbd] }
    fun s p hp h ↦ (mem_compl_iff _ _).1 hp
      ((mem_deformationSupport_deformationArrowSliceBoundaryHomotopy_iff hfst hbd (s, p)).1 h)

/-- The homotopy of ambient spaces of `deformationArrowSliceBoundaryPairHomotopy` is the homotopy
of slices along an arrow on the boundary. -/
@[simp]
theorem deformationArrowSliceBoundaryPairHomotopy_fst_apply (K : Set X)
    (q : unitInterval × 𝒜.deformationArrowSliceBoundaryDomain hII' hI'J' hJ'J hJB e hC) :
    (𝒜.deformationArrowSliceBoundaryPairHomotopy hII' hI'J' hJ'J hJB e hC hfst hbd K).fst q =
      𝒜.deformationArrowSliceBoundaryHomotopy hII' hI'J' hJ'J hJB e hC hfst hbd q := by
  rw [deformationArrowSliceBoundaryPairHomotopy, TopPair.ofSubsetHomotopy_fst_apply,
    ← ContinuousMap.Homotopy.coe_toContinuousMap]

end Boundary

end TauCeti.ImplicitAtlasWithBoundary
