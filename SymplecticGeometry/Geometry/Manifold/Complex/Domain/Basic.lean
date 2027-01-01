/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Geometry.Manifold.Corners.TransverseCut
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Topology.Closure

/-!
# Domains with boundary and with corners

A domain of a boundaryless manifold `M` is a closed set `V : Set M`, seen through its germ in `M`.
This file defines two kinds of domains:

* `SymplecticGeometry.IsDomainWithBoundary I V`: near each frontier point, `V` is the sublevel
  `{g ≤ 0}` of a smooth function `g` vanishing there with nonzero differential;
* `SymplecticGeometry.IsDomainWithCorners I V`: near each frontier point, `V` is cut out by
  finitely many inequalities `g i ≤ 0` between smooth functions vanishing there with linearly
  independent differentials.

Nothing here is complex: a complex manifold enters through its underlying real model.

## Main results

* `SymplecticGeometry.IsDomainWithBoundary.isDomainWithCorners`: a domain with boundary is a
  domain with corners, with one function.
* `SymplecticGeometry.IsDomainWithBoundary.interior_eq` and
  `SymplecticGeometry.IsDomainWithBoundary.frontier_eq`: near a frontier point, the interior of a
  domain with boundary is `{g < 0}` and its frontier is `{g = 0}`.
* `SymplecticGeometry.IsDomainWithBoundary.closure_interior` and
  `SymplecticGeometry.IsDomainWithCorners.closure_interior`: a domain is the closure of its
  interior.
* `SymplecticGeometry.isDomainWithBoundary_preimage_Iic`: a regular sublevel is a domain with
  boundary.
* `SymplecticGeometry.isDomainWithCorners_transverseCut`: a set cut out by finitely many
  inequalities whose active differentials are independent is a domain with corners.
* `SymplecticGeometry.IsDomainWithBoundary.of_finrank_eq_zero`: in dimension zero every set is a
  domain with boundary.

The local description of the interior and frontier follows Tau Ceti's
`TauCeti.IsRegularValue.interior_setOfPred_le` and `TauCeti.IsRegularValue.frontier_setOfPred_le`
(a regular point of the level is not a local maximum) in a neighbourhood of a frontier point. The
density of the interior of a domain with corners uses Tau Ceti's chart
`TauCeti.exists_transverseCutChart` for the functions `-g i`, in which the constraints are
coordinates.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Proposition 5.47 and Chapter 16.
-/

public section

open Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- `V` is a *domain with boundary*: it is closed, and near each of its frontier points it is the
sublevel `{g ≤ 0}` of a smooth function `g` that vanishes there with nonzero differential. -/
structure IsDomainWithBoundary (V : Set M) : Prop where
  isClosed : IsClosed V
  exists_nhds : ∀ x ∈ frontier V, ∃ U ∈ 𝓝 x, ∃ g : M → ℝ,
    ContMDiffOn I 𝓘(ℝ) ∞ g U ∧ IsRegularPoint I 𝓘(ℝ) g x ∧ g x = 0 ∧
      U ∩ V = U ∩ g ⁻¹' Iic 0

/-- `V` is a *domain with corners*: it is closed, and near each of its frontier points it is cut
out by finitely many inequalities `g i ≤ 0` between smooth functions that vanish there with
linearly independent differentials. -/
structure IsDomainWithCorners (V : Set M) : Prop where
  isClosed : IsClosed V
  exists_nhds : ∀ x ∈ frontier V, ∃ U ∈ 𝓝 x, ∃ (k : ℕ) (g : Fin k → M → ℝ),
    (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (g i) U ∧ g i x = 0) ∧
      LinearIndependent ℝ (fun i ↦ mvfderiv I (g i) x) ∧
      U ∩ V = U ∩ {y | ∀ i, g i y ≤ 0}

variable {I} {V : Set M}

/-- Unfolds `SymplecticGeometry.IsDomainWithBoundary`. -/
theorem isDomainWithBoundary_iff : IsDomainWithBoundary I V ↔ IsClosed V ∧
    ∀ x ∈ frontier V, ∃ U ∈ 𝓝 x, ∃ g : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ g U ∧ IsRegularPoint I 𝓘(ℝ) g x ∧ g x = 0 ∧
        U ∩ V = U ∩ g ⁻¹' Iic 0 :=
  ⟨fun h ↦ ⟨h.isClosed, h.exists_nhds⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Unfolds `SymplecticGeometry.IsDomainWithCorners`. -/
theorem isDomainWithCorners_iff : IsDomainWithCorners I V ↔ IsClosed V ∧
    ∀ x ∈ frontier V, ∃ U ∈ 𝓝 x, ∃ (k : ℕ) (g : Fin k → M → ℝ),
      (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (g i) U ∧ g i x = 0) ∧
        LinearIndependent ℝ (fun i ↦ mvfderiv I (g i) x) ∧
        U ∩ V = U ∩ {y | ∀ i, g i y ≤ 0} :=
  ⟨fun h ↦ ⟨h.isClosed, h.exists_nhds⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A domain with boundary is a domain with corners, cut out near each frontier point by one
function. -/
theorem IsDomainWithBoundary.isDomainWithCorners (hV : IsDomainWithBoundary I V) :
    IsDomainWithCorners I V := by
  refine ⟨hV.isClosed, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, g, hg, hreg, hgx, hUV⟩ := hV.exists_nhds x hx
  refine ⟨U, hU, 1, fun _ ↦ g, fun _ ↦ ⟨hg, hgx⟩, ?_, ?_⟩
  · exact linearIndependent_unique_iff.2 (isRegularPoint_iff_mvfderiv_ne_zero.1 hreg)
  · simpa [Set.ext_iff] using hUV

/-- If `V` is, in a neighbourhood `U` of `y`, cut out by inequalities `g i ≤ 0` between functions
continuous at `y`, and `g i y < 0` for every `i`, then `y` is an interior point of `V`. -/
theorem mem_interior_of_inter_eq_setOf_forall_le {ι : Type*} [Finite ι] {U : Set M}
    {g : ι → M → ℝ} (hUV : U ∩ V = U ∩ {y | ∀ i, g i y ≤ 0}) {y : M} (hU : U ∈ 𝓝 y)
    (hg : ∀ i, ContinuousAt (g i) y) (hy : ∀ i, g i y < 0) : y ∈ interior V := by
  rw [mem_interior_iff_mem_nhds]
  have hlt : ∀ᶠ z in 𝓝 y, ∀ i, g i z < 0 :=
    eventually_all.2 fun i ↦ (hg i).eventually (gt_mem_nhds (hy i))
  filter_upwards [hU, hlt] with z hzU hz
  have : z ∈ U ∩ V := hUV ▸ ⟨hzU, fun i ↦ (hz i).le⟩
  exact this.2

section Local

variable [I.Boundaryless] {U : Set M} {g : M → ℝ}

/-- If, on an open set `U`, `V` is the sublevel `{g ≤ 0}` of a function `g` continuous on `U`
that is regular at each zero in `U`, then the interior of `V` is `{g < 0}` on `U`. -/
theorem inter_interior_eq_of_inter_eq_preimage_Iic (hU : IsOpen U) (hg : ContinuousOn g U)
    (hreg : ∀ y ∈ U, g y = 0 → IsRegularPoint I 𝓘(ℝ) g y) (hUV : U ∩ V = U ∩ g ⁻¹' Iic 0) :
    U ∩ interior V = U ∩ g ⁻¹' Iio 0 := by
  have key : ∀ z ∈ U, z ∈ V ↔ g z ≤ 0 := fun z hz ↦ by
    simpa [hz] using congrArg (z ∈ ·) hUV
  ext y
  refine ⟨fun ⟨hyU, hyV⟩ ↦ ⟨hyU, ?_⟩, fun ⟨hyU, hy⟩ ↦ ⟨hyU, ?_⟩⟩
  · have hle : g y ≤ 0 := (key y hyU).1 (interior_subset hyV)
    refine lt_of_le_of_ne hle fun h0 ↦ (hreg y hyU h0).not_isLocalMax
      BoundarylessManifold.isInteriorPoint ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 hyV, hU.mem_nhds hyU] with z hzV hzU
    exact h0 ▸ (key z hzU).1 hzV
  · exact mem_interior_of_inter_eq_setOf_forall_le (ι := Unit) (g := fun _ ↦ g)
      (by simpa [Set.ext_iff] using hUV) (hU.mem_nhds hyU)
      (fun _ ↦ hg.continuousAt (hU.mem_nhds hyU)) fun _ ↦ hy

/-- If, on an open set `U`, a closed set `V` is the sublevel `{g ≤ 0}` of a function `g`
continuous on `U` that is regular at each zero in `U`, then the frontier of `V` is the level
`{g = 0}` on `U`. -/
theorem inter_frontier_eq_of_inter_eq_preimage_Iic (hV : IsClosed V) (hU : IsOpen U)
    (hg : ContinuousOn g U) (hreg : ∀ y ∈ U, g y = 0 → IsRegularPoint I 𝓘(ℝ) g y)
    (hUV : U ∩ V = U ∩ g ⁻¹' Iic 0) : U ∩ frontier V = U ∩ g ⁻¹' {0} := by
  have hint := inter_interior_eq_of_inter_eq_preimage_Iic hU hg hreg hUV
  rw [hV.frontier_eq]
  ext y
  have h₁ := congrArg (y ∈ ·) hUV
  have h₂ := congrArg (y ∈ ·) hint
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Iio, eq_iff_iff] at h₁ h₂
  simp only [mem_inter_iff, Set.mem_sdiff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hyU, hyV, hyi⟩
    exact ⟨hyU, le_antisymm ((h₁.1 ⟨hyU, hyV⟩).2) (not_lt.1 fun h ↦ hyi (h₂.2 ⟨hyU, h⟩).2)⟩
  · rintro ⟨hyU, hy⟩
    exact ⟨hyU, (h₁.2 ⟨hyU, hy.le⟩).2, fun hyi ↦ (h₂.1 ⟨hyU, hyi⟩).2.ne hy⟩

variable [IsManifold I ∞ M]

omit [I.Boundaryless] in
/-- Near a frontier point, a domain with boundary is the sublevel `{g ≤ 0}` of a smooth function
on an open set `U` that is regular at each of its zeros in `U`. -/
theorem IsDomainWithBoundary.exists_isOpen_forall_isRegularPoint (hV : IsDomainWithBoundary I V)
    {x : M} (hx : x ∈ frontier V) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ g U ∧ g x = 0 ∧ (∀ y ∈ U, g y = 0 → IsRegularPoint I 𝓘(ℝ) g y) ∧
        U ∩ V = U ∩ g ⁻¹' Iic 0 := by
  obtain ⟨U, hU, g, hg, hreg, hgx, hUV⟩ := hV.exists_nhds x hx
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.1
    (inter_mem hU (hreg.eventually_isRegularPoint (hg.contMDiffAt hU) (by simp)))
  refine ⟨W, hWo, hxW, g, hg.mono fun y hy ↦ (hWU hy).1, hgx, fun y hy _ ↦ (hWU hy).2, ?_⟩
  ext y
  have := congrArg (y ∈ ·) hUV
  simp only [mem_inter_iff, eq_iff_iff] at this
  exact ⟨fun ⟨hyW, hyV⟩ ↦ ⟨hyW, (this.1 ⟨(hWU hyW).1, hyV⟩).2⟩,
    fun ⟨hyW, hy⟩ ↦ ⟨hyW, (this.2 ⟨(hWU hyW).1, hy⟩).2⟩⟩

/-- Near a frontier point, the interior of a domain with boundary is the strict sublevel
`{g < 0}` of its local function. -/
theorem IsDomainWithBoundary.interior_eq (hV : IsDomainWithBoundary I V) {x : M}
    (hx : x ∈ frontier V) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g U ∧
      g x = 0 ∧ U ∩ V = U ∩ g ⁻¹' Iic 0 ∧ U ∩ interior V = U ∩ g ⁻¹' Iio 0 := by
  obtain ⟨U, hU, hxU, g, hg, hgx, hreg, hUV⟩ := hV.exists_isOpen_forall_isRegularPoint hx
  exact ⟨U, hU, hxU, g, hg, hgx, hUV,
    inter_interior_eq_of_inter_eq_preimage_Iic hU hg.continuousOn hreg hUV⟩

/-- Near a frontier point, the frontier of a domain with boundary is the zero level `{g = 0}` of
its local function. -/
theorem IsDomainWithBoundary.frontier_eq (hV : IsDomainWithBoundary I V) {x : M}
    (hx : x ∈ frontier V) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g U ∧
      g x = 0 ∧ U ∩ V = U ∩ g ⁻¹' Iic 0 ∧ U ∩ frontier V = U ∩ g ⁻¹' {0} := by
  obtain ⟨U, hU, hxU, g, hg, hgx, hreg, hUV⟩ := hV.exists_isOpen_forall_isRegularPoint hx
  exact ⟨U, hU, hxU, g, hg, hgx, hUV,
    inter_frontier_eq_of_inter_eq_preimage_Iic hV.isClosed hU hg.continuousOn hreg hUV⟩

end Local

/-- A domain with boundary is the closure of its interior. -/
theorem IsDomainWithBoundary.closure_interior [I.Boundaryless] (hV : IsDomainWithBoundary I V) :
    closure (interior V) = V := by
  refine hV.isClosed.closure_interior_eq_of_frontier_subset fun x hx ↦ ?_
  obtain ⟨U, hU, g, hg, hreg, hgx, hUV⟩ := hV.exists_nhds x hx
  have hmin := hreg.not_isLocalMin BoundarylessManifold.isInteriorPoint
  rw [IsLocalMin, IsMinFilter, not_eventually] at hmin
  rw [mem_closure_iff_frequently]
  have hU' : interior U ∈ 𝓝 x := interior_mem_nhds.2 hU
  refine (hmin.and_eventually hU').mono fun y ⟨hy, hyU⟩ ↦ ?_
  rw [hgx, not_le] at hy
  exact mem_interior_of_inter_eq_setOf_forall_le (ι := Unit) (g := fun _ ↦ g) (U := U)
    (by simpa [Set.ext_iff] using hUV) (mem_of_superset (isOpen_interior.mem_nhds hyU)
      interior_subset)
    (fun _ ↦ hg.continuousOn.continuousAt (mem_of_superset (isOpen_interior.mem_nhds hyU)
      interior_subset)) fun _ ↦ hy

/-- A domain with corners of a finite-dimensional boundaryless manifold is the closure of its
interior. -/
theorem IsDomainWithCorners.closure_interior [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] (hV : IsDomainWithCorners I V) : closure (interior V) = V := by
  refine hV.isClosed.closure_interior_eq_of_frontier_subset fun x hx ↦ ?_
  obtain ⟨U, hU, k, g, hg, hlin, hUV⟩ := hV.exists_nhds x hx
  have hUo : interior U ∈ 𝓝 x := interior_mem_nhds.2 hU
  have hlin' : LinearIndependent ℝ fun i : {i // (fun i y ↦ -g i y) i x = 0} ↦
      mvfderiv I ((fun i y ↦ -g i y) i) x := by
    have := (hlin.comp (Subtype.val : {i // -g i x = 0} → Fin k) Subtype.val_injective).neg
    convert this using 1
    ext i : 1
    exact mvfderiv_neg (g := g i)
  obtain ⟨e, he⟩ := exists_transverseCutChart (f := fun i y ↦ -g i y) (I := I) (m := ∞)
    (by simp) rfl isOpen_interior (fun i ↦ ((hg i).1.mono interior_subset).neg)
    (mem_of_mem_nhds hUo) (fun i ↦ by simp [(hg i).2]) hlin'
  obtain ⟨σ, -, hσ⟩ := he.exists_apply_eq
  -- In the chart, the constraints `-g i` are coordinates: moving every coordinate up by `t > 0`
  -- gives points near `x` where each `g i` is negative.
  let w : EuclideanSpace ℝ (Fin (finrank ℝ E)) := WithLp.toLp 2 fun _ ↦ 1
  let c : ℝ → M := fun t ↦ e.symm (e x + t • w)
  have hlim : Tendsto (fun t : ℝ ↦ e x + t • w) (𝓝[>] 0) (𝓝 (e x)) := by
    have : Tendsto (fun t : ℝ ↦ e x + t • w) (𝓝 0) (𝓝 (e x + (0 : ℝ) • w)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have htarget : ∀ᶠ t in 𝓝[>] (0 : ℝ), e x + t • w ∈ e.target :=
    hlim.eventually (e.open_target.mem_nhds (e.map_source he.mem_source))
  have hc : Tendsto c (𝓝[>] 0) (𝓝 x) := by
    have := (e.continuousAt_symm (e.map_source he.mem_source)).tendsto.comp hlim
    rwa [Function.comp_def, e.left_inv he.mem_source] at this
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [htarget, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
  have hsrc : c t ∈ e.source := e.map_target ht
  have hcU : c t ∈ interior U := he.source_subset hsrc
  have hUc : U ∈ 𝓝 (c t) := mem_of_superset (isOpen_interior.mem_nhds hcU) interior_subset
  refine mem_interior_of_inter_eq_setOf_forall_le hUV hUc
    (fun i ↦ (hg i).1.continuousOn.continuousAt hUc) fun i ↦ ?_
  have hi : (fun i y ↦ -g i y) i x = 0 := by simp [(hg i).2]
  have := ((hσ (c t) hsrc).1 ⟨i, hi⟩).symm
  simp only [c, e.right_inv ht, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one] at this
  have hx' := ((hσ x he.mem_source).1 ⟨i, hi⟩)
  simp only [(hg i).2, neg_zero] at hx'
  linarith

/-- The sublevel `{ρ ≤ 0}` of a smooth function `ρ` with regular value `0` is a domain with
boundary. -/
theorem isDomainWithBoundary_preimage_Iic {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hreg : IsRegularValue I 𝓘(ℝ) ρ 0) : IsDomainWithBoundary I (ρ ⁻¹' Iic 0) := by
  refine ⟨isClosed_Iic.preimage hρ.continuous, fun x hx ↦ ?_⟩
  have hx0 : ρ x = 0 :=
    frontier_le_subset_eq hρ.continuous continuous_const hx
  exact ⟨univ, univ_mem, ρ, hρ.contMDiffOn, hreg.isRegularPoint hx0, hx0, rfl⟩

/-- The set `{x | ∀ i, g i x ≤ 0}` cut out by a finite family of smooth functions is a domain with
corners if, at each of its points, the differentials of the functions vanishing there are linearly
independent. With Tau Ceti's sign, this set is the transverse cut `{x | ∀ i, 0 ≤ -g i x}` of
`TauCeti.isManifold_transverseCut`. -/
theorem isDomainWithCorners_transverseCut {ι : Type*} [Finite ι] {g : ι → M → ℝ}
    (hg : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (g i))
    (hreg : ∀ x, (∀ i, g i x ≤ 0) →
      LinearIndependent ℝ fun i : {i // g i x = 0} ↦ mvfderiv I (g i) x) :
    IsDomainWithCorners I {x | ∀ i, g i x ≤ 0} := by
  have hcl : IsClosed {x | ∀ i, g i x ≤ 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (hg i).continuous continuous_const
  refine ⟨hcl, fun x hx ↦ ?_⟩
  have hxV : ∀ i, g i x ≤ 0 := hcl.frontier_subset hx
  obtain ⟨k, ⟨eq⟩⟩ := Finite.exists_equiv_fin {i // g i x = 0}
  let U : Set M := {y | ∀ i, g i x ≠ 0 → g i y < 0}
  have hU : U ∈ 𝓝 x := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : g i x = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hi h
    · filter_upwards [(hg i).continuous.continuousAt.eventually
        (gt_mem_nhds (lt_of_le_of_ne (hxV i) hi))] with y hy _ using hy
  refine ⟨U, hU, k, fun j ↦ g (eq.symm j), fun j ↦ ⟨(hg _).contMDiffOn, (eq.symm j).property⟩,
    (hreg x hxV).comp eq.symm eq.symm.injective, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hyU, hy⟩ ↦ ⟨hyU, fun j ↦ hy _⟩, fun ⟨hyU, hy⟩ ↦ ⟨hyU, fun i ↦ ?_⟩⟩
  by_cases hi : g i x = 0
  · simpa using hy (eq ⟨i, hi⟩)
  · exact (hyU i hi).le

/-- In dimension zero, every set is a domain with boundary: the manifold is discrete, so every set
is closed and has empty frontier. -/
theorem IsDomainWithBoundary.of_finrank_eq_zero [FiniteDimensional ℝ E] (hE : finrank ℝ E = 0)
    (V : Set M) : IsDomainWithBoundary I V := by
  have : Subsingleton E := finrank_zero_iff.1 hE
  have : Subsingleton H := I.injective.subsingleton
  have : DiscreteTopology M := ChartedSpace.discreteTopology H M
  refine ⟨isClosed_discrete V, fun x hx ↦ ?_⟩
  rw [frontier, (isOpen_discrete V).interior_eq, (isClosed_discrete V).closure_eq, sdiff_self] at hx
  exact absurd hx (notMem_empty x)

end SymplecticGeometry

end
