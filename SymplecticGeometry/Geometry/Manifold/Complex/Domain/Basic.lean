/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.Corners.TransverseCut
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.PartitionOfUnity.MVFDeriv
import TauCeti.LinearAlgebra.Dual.Lemmas
import SymplecticGeometry.Topology.Closure
import SymplecticGeometry.Topology.Order.Sublevel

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
* `SymplecticGeometry.IsDomainWithBoundary.exists_isOpen_inter_interior_eq` and
  `SymplecticGeometry.IsDomainWithBoundary.exists_isOpen_inter_frontier_eq`: near a frontier
  point, the interior of a domain with boundary is `{g < 0}` and its frontier is `{g = 0}`.
* `SymplecticGeometry.IsDomainWithBoundary.closure_interior` and
  `SymplecticGeometry.IsDomainWithCorners.closure_interior`: a domain is the closure of its
  interior.
* `SymplecticGeometry.isDomainWithBoundary_preimage_Iic`: a regular sublevel is a domain with
  boundary.
* `SymplecticGeometry.isDomainWithCorners_transverseCut`: a set cut out by finitely many
  inequalities whose active differentials are independent is a domain with corners.
* `SymplecticGeometry.IsDomainWithBoundary.of_finrank_eq_zero`: in dimension zero every set is a
  domain with boundary.
* `SymplecticGeometry.IsDomainWithBoundary.exists_isRegularValue_preimage_Iic_eq`: on a
  Hausdorff σ-compact manifold, a domain with boundary is the sublevel `{ρ ≤ 0}` of a smooth
  function `ρ` with regular value `0`.
* `SymplecticGeometry.mvfderiv_apply_pos_of_eventually_pos_imp_pos`: if near a point `g₂` is
  positive wherever `g₁` is, with `g₁ ≥ 0 ≥ g₂` there and `g₂` regular there, then the
  differential of `g₂` is positive on each vector on which that of `g₁` is.

The local description of the interior and frontier follows Tau Ceti's
`TauCeti.IsRegularValue.interior_setOfPred_le` and `TauCeti.IsRegularValue.frontier_setOfPred_le`
in a neighbourhood of a frontier point: a regular point of the level is not a local maximum, so
the topological `inter_interior_eq_of_inter_eq_preimage_Iic` and
`inter_frontier_eq_of_inter_eq_preimage_Iic` apply. The
density of the interior of a domain with corners uses Tau Ceti's chart
`TauCeti.exists_transverseCutChart` for the functions `-g i`, in which the constraints are
coordinates.

The global function glues local defining functions at frontier points with the constants `-1`
on the interior and `1` off the domain, by a smooth partition of unity. This adapts Tau Ceti's
`TauCeti.isBoundaryDefiningFunctionOn_finsum_smul` to domains of a boundaryless manifold: as there,
`SmoothPartitionOfUnity.mvfderiv_finsum_smul_pos` shows that the glued differential is positive
on one vector at each frontier point. That vector is any one on which a single local function
increases; the other local functions increase on it too, by
`SymplecticGeometry.mvfderiv_apply_pos_of_eventually_pos_imp_pos`, which is proved on the line
through the point in a chart.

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

section Local

variable [IsManifold I ∞ M]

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

variable [I.Boundaryless]

/-- Near a frontier point, the interior of a domain with boundary is the strict sublevel
`{g < 0}` of its local function. -/
theorem IsDomainWithBoundary.exists_isOpen_inter_interior_eq (hV : IsDomainWithBoundary I V) {x : M}
    (hx : x ∈ frontier V) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g U ∧
      g x = 0 ∧ U ∩ V = U ∩ g ⁻¹' Iic 0 ∧ U ∩ interior V = U ∩ g ⁻¹' Iio 0 := by
  obtain ⟨U, hU, hxU, g, hg, hgx, hreg, hUV⟩ := hV.exists_isOpen_forall_isRegularPoint hx
  exact ⟨U, hU, hxU, g, hg, hgx, hUV,
    inter_interior_eq_of_inter_eq_preimage_Iic hU hg.continuousOn
      (fun y hy h0 ↦ (hreg y hy h0).not_isLocalMax BoundarylessManifold.isInteriorPoint) hUV⟩

/-- Near a frontier point, the frontier of a domain with boundary is the zero level `{g = 0}` of
its local function. -/
theorem IsDomainWithBoundary.exists_isOpen_inter_frontier_eq (hV : IsDomainWithBoundary I V) {x : M}
    (hx : x ∈ frontier V) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g U ∧
      g x = 0 ∧ U ∩ V = U ∩ g ⁻¹' Iic 0 ∧ U ∩ frontier V = U ∩ g ⁻¹' {0} := by
  obtain ⟨U, hU, hxU, g, hg, hgx, hreg, hUV⟩ := hV.exists_isOpen_forall_isRegularPoint hx
  exact ⟨U, hU, hxU, g, hg, hgx, hUV,
    inter_frontier_eq_of_inter_eq_preimage_Iic hV.isClosed hU hg.continuousOn
      (fun y hy h0 ↦ (hreg y hy h0).not_isLocalMax BoundarylessManifold.isInteriorPoint) hUV⟩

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
  have := I.discreteTopology M
  exact ⟨isClosed_discrete V, by simp⟩

/-- Let `g₁` and `g₂` be real functions on a boundaryless manifold, differentiable at `x`, with
`g₁ x ≥ 0 ≥ g₂ x`, and such that near `x`, `g₂` is positive wherever `g₁` is. Then the
differential of `g₂` at `x` is nonnegative on every vector on which that of `g₁` is positive. -/
theorem mvfderiv_apply_nonneg_of_eventually_pos_imp_pos [I.Boundaryless] {x : M}
    {g₁ g₂ : M → ℝ} (h₁ : MDifferentiableAt I 𝓘(ℝ) g₁ x) (h₂ : MDifferentiableAt I 𝓘(ℝ) g₂ x)
    (hx₁ : 0 ≤ g₁ x) (hx₂ : g₂ x ≤ 0) (h : ∀ᶠ y in 𝓝 x, 0 < g₁ y → 0 < g₂ y)
    {v : TangentSpace I x} (hv : 0 < mvfderiv I g₁ x v) : 0 ≤ mvfderiv I g₂ x v := by
  obtain ⟨e₀, he₀, hxe₀⟩ : ∃ e₀, (extChartAt I x).symm e₀ = x ∧ extChartAt I x x = e₀ :=
    ⟨_, extChartAt_to_inv x, rfl⟩
  let w : E := v
  -- In the chart at `x`, restrict both functions to the line through `x` in the direction `v`.
  let c : ℝ → M := fun t ↦ (extChartAt I x).symm (e₀ + t • w)
  have hline : HasDerivAt (fun t : ℝ ↦ e₀ + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add e₀
  have hderiv {g : M → ℝ} (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
      HasDerivAt (g ∘ c) (mvfderiv I g x v) 0 := by
    have hd := hg.differentiableWithinAt_writtenInExtChartAt
    rw [I.range_eq_univ, differentiableWithinAt_univ, hxe₀] at hd
    rw [hg.mvfderiv, I.range_eq_univ, fderivWithin_univ, hxe₀]
    have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    convert this using 1
    simp [c, writtenInExtChartAt, Function.comp_def]
  have hc : Tendsto c (𝓝 0) (𝓝 x) := by
    have h0 : Tendsto (fun t : ℝ ↦ e₀ + t • w) (𝓝 0) (𝓝 e₀) := by
      simpa using hline.continuousAt.tendsto
    have hs : ContinuousAt (extChartAt I x).symm e₀ := hxe₀ ▸ continuousAt_extChartAt_symm x
    have := hs.tendsto.comp h0
    rwa [he₀] at this
  have hc0 : c 0 = x := by
    simp only [c, zero_smul, add_zero, he₀]
  have hpos₁ := ((hderiv h₁).hasDerivWithinAt (s := Ioi 0)).eventually_nhdsGT_lt_of_pos hv
  have hmin : IsLocalMinOn (g₂ ∘ c) (Ici 0) 0 := by
    have hev := (hc.eventually h).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), (g₂ ∘ c) 0 ≤ (g₂ ∘ c) t := by
      filter_upwards [hpos₁, hev] with t ht1 ht2
      simp only [Function.comp_apply, hc0] at ht1 ⊢
      exact hx₂.trans (ht2 (hx₁.trans_lt ht1)).le
    rw [IsLocalMinOn, IsMinFilter, ← insert_Ioi]
    exact mem_nhdsWithin_insert.2 ⟨by simp, this⟩
  exact hmin.hasDerivWithinAt_Ici_nonneg (hderiv h₂).hasDerivWithinAt

/-- Let `g₁` and `g₂` be real functions on a boundaryless manifold, differentiable at `x`, with
`g₁ x ≥ 0 ≥ g₂ x`, and such that near `x`, `g₂` is positive wherever `g₁` is. If `g₂` is regular
at `x`, then its differential at `x` is positive on every vector on which that of `g₁` is
positive. -/
theorem mvfderiv_apply_pos_of_eventually_pos_imp_pos [I.Boundaryless] {x : M}
    {g₁ g₂ : M → ℝ} (h₁ : MDifferentiableAt I 𝓘(ℝ) g₁ x) (h₂ : MDifferentiableAt I 𝓘(ℝ) g₂ x)
    (hx₁ : 0 ≤ g₁ x) (hx₂ : g₂ x ≤ 0) (hreg : IsRegularPoint I 𝓘(ℝ) g₂ x)
    (h : ∀ᶠ y in 𝓝 x, 0 < g₁ y → 0 < g₂ y) {v : TangentSpace I x}
    (hv : 0 < mvfderiv I g₁ x v) : 0 < mvfderiv I g₂ x v := by
  have hne : (mvfderiv I g₁ x).toLinearMap ≠ 0 := fun h0 ↦ by
    have := congrArg (· v) h0
    simp only [ContinuousLinearMap.coe_coe, LinearMap.zero_apply] at this
    exact hv.ne this.symm
  -- The differential of `g₂` is a nonnegative multiple of that of `g₁`.
  obtain ⟨c, hc, hcb⟩ := Module.Dual.exists_nonpos_smul_eq_of_max_nonneg
    (φ := (mvfderiv I g₁ x).toLinearMap)
    (ψ := -(mvfderiv I g₂ x).toLinearMap) hne fun y ↦ by
      rcases le_or_gt 0 (mvfderiv I g₁ x y) with hy | hy
      · exact le_max_of_le_left hy
      · refine le_max_of_le_right ?_
        have := mvfderiv_apply_nonneg_of_eventually_pos_imp_pos h₁ h₂ hx₁ hx₂ h
          (v := -y) (by simpa using hy)
        simpa using this
  have hb := congrArg (· v) hcb
  simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, LinearMap.smul_apply,
    smul_eq_mul] at hb
  rcases hc.lt_or_eq with hc | rfl
  · nlinarith
  · refine absurd ?_ (isRegularPoint_iff_mvfderiv_ne_zero.1 hreg)
    ext y
    have := congrArg (· y) hcb
    simpa using this

/-- Around every point of a domain with boundary there is a smooth function on an open set
whose sublevel and strict sublevel are the domain and its interior there, and which is regular at
each of its zeros: a local defining function near a frontier point, and a constant elsewhere. -/
private theorem IsDomainWithBoundary.exists_isOpen_localDefiningFunction [IsManifold I ∞ M]
    [I.Boundaryless] (hV : IsDomainWithBoundary I V) (x : M) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g U ∧
      (∀ y ∈ U, g y = 0 → IsRegularPoint I 𝓘(ℝ) g y) ∧
      U ∩ V = U ∩ g ⁻¹' Iic 0 ∧ U ∩ interior V = U ∩ g ⁻¹' Iio 0 := by
  by_cases hx : x ∈ frontier V
  · obtain ⟨U, hU, hxU, g, hg, -, hreg, hUV⟩ := hV.exists_isOpen_forall_isRegularPoint hx
    exact ⟨U, hU, hxU, g, hg, hreg, hUV,
      inter_interior_eq_of_inter_eq_preimage_Iic hU hg.continuousOn
        (fun y hy h0 ↦ (hreg y hy h0).not_isLocalMax BoundarylessManifold.isInteriorPoint) hUV⟩
  by_cases hxV : x ∈ V
  · have hxi : x ∈ interior V := by
      rw [hV.isClosed.frontier_eq] at hx
      by_contra h
      exact hx ⟨hxV, h⟩
    refine ⟨interior V, isOpen_interior, hxi, fun _ ↦ -1, contMDiffOn_const, by simp, ?_, ?_⟩
    · simp [inter_eq_left.2 interior_subset]
    · simp
  · refine ⟨Vᶜ, hV.isClosed.isOpen_compl, hxV, fun _ ↦ 1, contMDiffOn_const, by simp, ?_, ?_⟩
    · simp
    · simp [(disjoint_compl_left.mono_right interior_subset).inter_eq]

/-- A domain with boundary of a Hausdorff, σ-compact, finite-dimensional boundaryless manifold is
the sublevel `{ρ ≤ 0}` of a smooth function `ρ` with regular value `0`. -/
theorem IsDomainWithBoundary.exists_isRegularValue_preimage_Iic_eq [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (hV : IsDomainWithBoundary I V) :
    ∃ ρ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ρ ∧ IsRegularValue I 𝓘(ℝ) ρ 0 ∧ ρ ⁻¹' Iic 0 = V := by
  choose U hU hxU g hg hreg hUV hUi using hV.exists_isOpen_localDefiningFunction
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ U hU
    fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩
  have key {i y : M} (hy : y ∈ U i) : (y ∈ V ↔ g i y ≤ 0) ∧ (y ∈ interior V ↔ g i y < 0) := by
    have h1 := congrArg (y ∈ ·) (hUV i)
    have h2 := congrArg (y ∈ ·) (hUi i)
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Iio, hy, true_and, eq_iff_iff] at h1 h2
    exact ⟨h1, h2⟩
  have hmem {i y : M} (h : φ i y ≠ 0) : y ∈ U i := hφ i (subset_tsupport _ h)
  refine ⟨fun y ↦ ∑ᶠ i, φ i y • g i y, hφ.contMDiff_finsum_smul hU hg, ?_, ?_⟩
  · rw [isRegularValue_iff]
    intro x hx
    have hxV : x ∈ V := by
      by_contra hxV
      have := φ.finsum_smul_mem_convex (g := g) (t := Ioi 0) (mem_univ x)
        (fun i hi ↦ not_le.1 fun h ↦ hxV ((key (hmem hi)).1.2 h)) (convex_Ioi 0)
      exact (ne_of_gt this) hx
    have hxi : x ∉ interior V := fun hxi ↦ by
      have := φ.finsum_smul_mem_convex (g := g) (t := Iio 0) (mem_univ x)
        (fun i hi ↦ (key (hmem hi)).2.1 hxi) (convex_Iio 0)
      exact (ne_of_lt this) hx
    have hzero {i : M} (hi : x ∈ U i) : g i x = 0 :=
      le_antisymm ((key hi).1.1 hxV) (not_lt.1 fun h ↦ hxi ((key hi).2.2 h))
    have hd {i : M} (hi : x ∈ U i) : MDifferentiableAt I 𝓘(ℝ) (g i) x :=
      ((hg i).contMDiffAt ((hU i).mem_nhds hi)).mdifferentiableAt (by simp)
    -- A direction in which the function of the cover at `x` increases; every other function of
    -- the cover at `x` increases in it too.
    obtain ⟨v, hv⟩ : ∃ v, 0 < mvfderiv I (g x) x v := by
      obtain ⟨w, hw⟩ := DFunLike.ne_iff.1
        (isRegularPoint_iff_mvfderiv_ne_zero.1 (hreg x x (hxU x) (hzero (hxU x))))
      rcases lt_or_gt_of_ne hw with hw | hw
      · exact ⟨-w, by simpa using hw⟩
      · exact ⟨w, hw⟩
    have hpos := φ.mvfderiv_finsum_smul_pos hφ (mem_univ x) (v := v) (fun i hi ↦ hd hi)
      (fun i hi ↦ hzero hi) fun i hi ↦ by
        refine mvfderiv_apply_pos_of_eventually_pos_imp_pos (hd (hxU x)) (hd hi)
          (hzero (hxU x)).ge (hzero hi).le (hreg i x hi (hzero hi)) ?_ hv
        filter_upwards [(hU x).mem_nhds (hxU x), (hU i).mem_nhds hi] with y hyx hyi hy
        exact not_le.1 fun h ↦ (not_le.2 hy) ((key hyx).1.1 ((key hyi).1.2 h))
    refine isRegularPoint_iff_mvfderiv_ne_zero.2 fun h ↦ hpos.ne' ?_
    simpa [smul_eq_mul] using congrArg (· v) h
  · ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · by_contra hyV
      have := φ.finsum_smul_mem_convex (g := g) (t := Ioi 0) (mem_univ y)
        (fun i hi ↦ not_le.1 fun h ↦ hyV ((key (hmem hi)).1.2 h)) (convex_Ioi 0)
      exact not_le.2 this (mem_Iic.1 (mem_preimage.1 hy))
    · exact φ.finsum_smul_mem_convex (g := g) (t := Iic 0) (mem_univ y)
        (fun i hi ↦ (key (hmem hi)).1.1 hy) (convex_Iic 0)

end SymplecticGeometry

end
