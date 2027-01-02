/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.ContMDiff.Near
public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
public import SymplecticGeometry.Geometry.Manifold.Domain.Basic
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningFunction
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm

/-!
# Stein domains

A domain of a boundaryless complex manifold `M` is a closed set `V : Set M`, seen through its
germ in `M` (see `SymplecticGeometry.Geometry.Manifold.Domain.Basic`). This file defines

* `SymplecticGeometry.IsSteinDomainFunction E V φ`: `V` is a compact domain with boundary, and
  `φ : M → ℝ` is smooth near `V`, strictly plurisubharmonic at each point of `V`, nonpositive on
  `V`, vanishes on `V` exactly at the frontier of `V`, and is regular there;
* `SymplecticGeometry.IsSteinDomain E V`: `V` is a Stein domain, that is, some function exhibits
  it as one.

Functions on `V` are functions on `M`, smooth near `V` (`SymplecticGeometry.ContMDiffNear`);
their values off `V` play no role.

## Main results

* `SymplecticGeometry.IsSteinDomainFunction.congr`: only the germ of `φ` along `V` matters.
* `SymplecticGeometry.IsSteinDomainFunction.comp`: post-composing `φ` with a smooth `h` with
  `h 0 = 0`, `h' > 0` and `h'' ≥ 0` on `(-∞, 0]` gives another function for the same domain. The
  plurisubharmonicity step is Tau Ceti's `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.scalar_comp`.
* `SymplecticGeometry.IsSteinDomainFunction.exists_isOpen`: an open neighbourhood `U` of `V` on
  which `φ` is smooth and strictly plurisubharmonic, with `U ∩ {φ ≤ 0} = V` and only regular zeros
  of `φ`. Near a frontier point, `V` is `{φ ≤ 0}` by
  `SymplecticGeometry.IsDomainWithBoundary.eventually_mem_iff_le_zero`.
* `SymplecticGeometry.IsSteinDomainFunction.exists_definingFunction`: on a Hausdorff σ-compact
  manifold, `V` is the sublevel `{ρ ≤ 0}` of a smooth function `ρ` on `M` with regular value `0`
  that equals `φ` near `V`, by Tau Ceti's `TauCeti.exists_contMDiffMap_regular_definingFunction`.
  With Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace`, the sublevel is a manifold
  with boundary, whose inclusion into `M` is a smooth embedding
  (`TauCeti.isSmoothEmbedding_subtypeVal_scalarRegularSublevel`).
* `SymplecticGeometry.IsSteinFunction.isSteinDomainFunction_preimage_Iic`: the sublevel
  `{φ ≤ 0}` of a Stein function `φ` with regular value `0` is a Stein domain, with the function
  `φ`. This is the example that follows Definition 1.3 of [GirouxPardon2017].
* `SymplecticGeometry.isSteinDomain_iff_finite`: in complex dimension zero, the Stein domains are
  the finite sets. The manifold is discrete there, so every set is a domain with empty frontier
  (`SymplecticGeometry.IsDomainWithBoundary.of_finrank_eq_zero`), the compact sets are the finite
  ones, and strict plurisubharmonicity asks nothing; the constant `-1` is a function for a finite
  set.

The definition follows Giroux–Pardon's Definition 1.3, with the function asked to be nonpositive
on `V`, and the form of strict plurisubharmonicity of the library
(`TauCeti.IsManifoldStrictlyPlurisubharmonicAt`).

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Geom. Topol. 21 (2017), Definition 1.3.
-/

public section

open Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable (E) in
/-- The function `φ` exhibits `V` as a **Stein domain** of the complex manifold `M`: `V` is a
compact domain with boundary, and `φ` is smooth near `V`, strictly plurisubharmonic at each point
of `V`, nonpositive on `V`, zero on `V` exactly along the frontier of `V`, and regular there.
The frontier of `V` in `M` is its boundary as a manifold with boundary
(`SymplecticGeometry.IsDomainWithBoundary.exists_isOpen_inter_frontier_eq`). -/
structure IsSteinDomainFunction (V : Set M) (φ : M → ℝ) : Prop where
  /-- A Stein domain is compact. -/
  isCompact : IsCompact V
  /-- A Stein domain is a domain with boundary of the underlying real manifold. -/
  isDomainWithBoundary : IsDomainWithBoundary 𝓘(ℝ, E) V
  /-- The function is smooth on a neighbourhood of the domain. -/
  contMDiffNear : ContMDiffNear 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ V
  /-- The function is strictly plurisubharmonic at each point of the domain. -/
  isStrictlyPlurisubharmonic : ∀ x ∈ V, IsManifoldStrictlyPlurisubharmonicAt E φ x
  /-- The function is nonpositive on the domain. -/
  le_zero : ∀ x ∈ V, φ x ≤ 0
  /-- The frontier of the domain is the zero set of the function in the domain. -/
  frontier_eq : frontier V = V ∩ φ ⁻¹' {0}
  /-- The function is regular along the frontier of the domain. -/
  isRegularPoint : ∀ x ∈ frontier V, IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) φ x

variable (E) in
/-- `V` is a **Stein domain** of the complex manifold `M`: a compact domain with boundary that
carries a smooth strictly plurisubharmonic function, nonpositive on `V`, whose zeros in `V` form
the frontier of `V`, and which is regular there (`SymplecticGeometry.IsSteinDomainFunction`).
The deformation relation of Stein domains and the Weinstein domain of a Stein domain are defined
in other files.

Milestone: *Stein domain* (`WRB03`, `GDV1F@1`), the definition of a Stein domain. -/
def IsSteinDomain (V : Set M) : Prop :=
  ∃ φ, IsSteinDomainFunction E V φ

variable {V : Set M} {φ ψ : M → ℝ}

/-- Unfolds `SymplecticGeometry.IsSteinDomainFunction`. -/
theorem isSteinDomainFunction_iff : IsSteinDomainFunction E V φ ↔
    IsCompact V ∧ IsDomainWithBoundary 𝓘(ℝ, E) V ∧ ContMDiffNear 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ V ∧
      (∀ x ∈ V, IsManifoldStrictlyPlurisubharmonicAt E φ x) ∧ (∀ x ∈ V, φ x ≤ 0) ∧
      frontier V = V ∩ φ ⁻¹' {0} ∧ ∀ x ∈ frontier V, IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) φ x :=
  ⟨fun h ↦ ⟨h.isCompact, h.isDomainWithBoundary, h.contMDiffNear, h.isStrictlyPlurisubharmonic,
    h.le_zero, h.frontier_eq, h.isRegularPoint⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- Unfolds `SymplecticGeometry.IsSteinDomain`. -/
theorem isSteinDomain_def : IsSteinDomain E V ↔ ∃ φ, IsSteinDomainFunction E V φ :=
  Iff.rfl

/-- A function that exhibits `V` as a Stein domain makes it a Stein domain. -/
theorem IsSteinDomainFunction.isSteinDomain (h : IsSteinDomainFunction E V φ) :
    IsSteinDomain E V :=
  ⟨φ, h⟩

/-- A Stein domain is compact. -/
theorem IsSteinDomain.isCompact (h : IsSteinDomain E V) : IsCompact V :=
  let ⟨_, hφ⟩ := h
  hφ.isCompact

/-- A Stein domain is a domain with boundary of the underlying real manifold. -/
theorem IsSteinDomain.isDomainWithBoundary (h : IsSteinDomain E V) :
    IsDomainWithBoundary 𝓘(ℝ, E) V :=
  let ⟨_, hφ⟩ := h
  hφ.isDomainWithBoundary

namespace IsSteinDomainFunction

/-- The function of a Stein domain vanishes on its frontier. -/
theorem eq_zero_of_mem_frontier (h : IsSteinDomainFunction E V φ) {x : M}
    (hx : x ∈ frontier V) : φ x = 0 := by
  rw [h.frontier_eq] at hx
  exact mem_singleton_iff.1 hx.2

/-- Only the germ of the function along `V` matters: a function equal near `V` to one that
exhibits `V` as a Stein domain exhibits it too. -/
theorem congr (h : IsSteinDomainFunction E V φ) (hψ : ψ =ᶠ[𝓝ˢ V] φ) :
    IsSteinDomainFunction E V ψ := by
  have hV : ∀ x ∈ V, ψ x = φ x := fun x hx ↦ hψ.self_of_nhdsSet hx
  refine ⟨h.isCompact, h.isDomainWithBoundary, h.contMDiffNear.congr hψ.symm,
    fun x hx ↦ (h.isStrictlyPlurisubharmonic x hx).congr_of_eventuallyEq
      (hψ.filter_mono (nhds_le_nhdsSet hx)),
    fun x hx ↦ hV x hx ▸ h.le_zero x hx, ?_,
    fun x hx ↦ (h.isRegularPoint x hx).congr_of_eventuallyEq
      (hψ.filter_mono (nhds_le_nhdsSet (h.isDomainWithBoundary.isClosed.frontier_subset hx)))⟩
  rw [h.frontier_eq]
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact and_congr_right fun hx ↦ by rw [hV x hx]

/-- Post-composing the function of a Stein domain with a smooth `h : ℝ → ℝ` that vanishes at `0`
and has `h' > 0` and `h'' ≥ 0` on `(-∞, 0]` gives a function that exhibits the same Stein
domain. -/
theorem comp (hφ : IsSteinDomainFunction E V φ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (h₀ : h 0 = 0) (hh₁ : ∀ t ≤ 0, 0 < deriv h t) (hh₂ : ∀ t ≤ 0, 0 ≤ iteratedDeriv 2 h t) :
    IsSteinDomainFunction E V (h ∘ φ) := by
  have hmono : StrictMonoOn h (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) hh.continuous.continuousOn fun t ht ↦
      hh₁ t (interior_subset ht)
  obtain ⟨U, hU, hVU, hφU⟩ := contMDiffNear_iff.1 hφ.contMDiffNear
  refine ⟨hφ.isCompact, hφ.isDomainWithBoundary,
    hh.contMDiff.comp_contMDiffNear hφ.contMDiffNear, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_,
    fun x hx ↦ ?_⟩
  · exact (hφ.isStrictlyPlurisubharmonic x hx).scalar_comp (hh.contDiffAt.of_le (by simp))
      ((hφU.contMDiffAt (hU.mem_nhds (hVU hx))).of_le (by simp)) (hh₁ _ (hφ.le_zero x hx))
      (hh₂ _ (hφ.le_zero x hx))
  · rw [comp_apply, ← h₀]
    exact hmono.monotoneOn (hφ.le_zero x hx) self_mem_Iic (hφ.le_zero x hx)
  · rw [hφ.frontier_eq]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, comp_apply]
    refine and_congr_right fun hx ↦ ?_
    rw [← hmono.injOn.eq_iff (hφ.le_zero x hx) self_mem_Iic, h₀]
  · have hx0 := hφ.eq_zero_of_mem_frontier hx
    refine IsRegularPoint.comp ?_ (hφ.isRegularPoint x hx)
    rw [hx0]
    exact isRegularPoint_iff.2 <| ((hh.differentiable (by simp)) 0).hasDerivAt.isInvertible_mfderiv
      (hh₁ 0 le_rfl).ne' |>.surjective

/-- A Stein domain `V` has an open neighbourhood `U` on which its function `φ` is smooth and
strictly plurisubharmonic, whose points with `φ ≤ 0` are those of `V`, and on which every zero of
`φ` is a regular point. -/
theorem exists_isOpen [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 2 M] [IsManifold 𝓘(ℝ, E) 1 M]
    (hφ : IsSteinDomainFunction E V φ) :
    ∃ U, IsOpen U ∧ V ⊆ U ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ U ∧
      (∀ x ∈ U, IsManifoldStrictlyPlurisubharmonicAt E φ x) ∧ U ∩ φ ⁻¹' Iic 0 = V ∧
      ∀ x ∈ U, φ x = 0 → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) φ x := by
  obtain ⟨U₀, hU₀, hVU₀, hφU₀⟩ := contMDiffNear_iff.1 hφ.contMDiffNear
  -- The conditions asked of the points of `U`; each holds near each point of `V`.
  let P : M → Prop := fun y ↦ y ∈ U₀ ∧ IsManifoldStrictlyPlurisubharmonicAt E φ y ∧
    (φ y = 0 → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) φ y) ∧ (φ y ≤ 0 → y ∈ V)
  have hP (x : M) (hx : x ∈ V) : ∀ᶠ y in 𝓝 x, P y := by
    have hxU : ∀ᶠ y in 𝓝 x, y ∈ U₀ := hU₀.mem_nhds (hVU₀ hx)
    have hφx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ x := hφU₀.contMDiffAt hxU
    refine hxU.and (((hφ.isStrictlyPlurisubharmonic x hx).eventually
      (hφx.of_le (by simp))).and ?_)
    by_cases hfr : x ∈ frontier V
    · have hreg := hφ.isRegularPoint x hfr
      filter_upwards [hreg.eventually_isRegularPoint hφx (by simp),
        hφ.isDomainWithBoundary.eventually_mem_iff_le_zero hφ.le_zero hφ.frontier_eq hfr
          (hφx.of_le (by simp)) hreg] with y hy hyV
      exact ⟨fun _ ↦ hy, hyV.2⟩
    -- At an interior point, `φ < 0`, so `φ` has no zero nearby and the nearby points are in `V`.
    · have hint : x ∈ interior V := by
        by_contra h
        exact hfr ⟨hφ.isDomainWithBoundary.isClosed.closure_eq.symm ▸ hx, h⟩
      have hx0 : φ x ≠ 0 := fun h0 ↦ hfr (by rw [hφ.frontier_eq]; exact ⟨hx, h0⟩)
      filter_upwards [hφx.continuousAt.eventually_ne hx0, mem_interior_iff_mem_nhds.1 hint]
        with y hy hyV
      exact ⟨fun h0 ↦ absurd h0 hy, fun _ ↦ hyV⟩
  have hPU (y : M) (hy : y ∈ interior {y | P y}) : P y := interior_subset hy
  refine ⟨interior {y | P y}, isOpen_interior, fun x hx ↦ mem_interior_iff_mem_nhds.2 (hP x hx),
    hφU₀.mono fun y hy ↦ (hPU y hy).1, fun y hy ↦ (hPU y hy).2.1, ?_,
    fun y hy ↦ (hPU y hy).2.2.1⟩
  ext y
  exact ⟨fun ⟨hyU, hy⟩ ↦ (hPU y hyU).2.2.2 hy,
    fun hyV ↦ ⟨mem_interior_iff_mem_nhds.2 (hP y hyV), hφ.le_zero y hyV⟩⟩

/-- A Stein domain `V` of a Hausdorff σ-compact complex manifold is the sublevel `{ρ ≤ 0}` of a
smooth function `ρ` on the whole manifold with regular value `0`, equal to the function `φ` of the
domain near `V`. -/
theorem exists_definingFunction [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 2 M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (hφ : IsSteinDomainFunction E V φ) :
    ∃ ρ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) ρ 0 ∧
      (ρ : M → ℝ) ⁻¹' Iic 0 = V ∧ (ρ : M → ℝ) =ᶠ[𝓝ˢ V] φ := by
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨U, hU, hVU, hφU, -, hUV, hreg⟩ := hφ.exists_isOpen
  have hs : {x | x ∈ U ∧ φ x ≤ 0} = V := by
    rw [← hUV]
    ext x
    simp
  obtain ⟨ρ, hρ, hgerm, hle, -, -⟩ :=
    exists_contMDiffMap_regular_definingFunction hU hφU (hs ▸ hφ.isCompact.isClosed) hreg
  refine ⟨ρ, hρ, ?_, eventually_nhdsSet_iff_forall.2 fun x hx ↦
    hgerm x (hVU hx) (hφ.le_zero x hx)⟩
  rw [← hs]
  ext x
  simp [hle x]

end IsSteinDomainFunction

/-- The sublevel `{φ ≤ 0}` of a Stein function `φ` with regular value `0` is a Stein domain,
with the function `φ`. -/
theorem IsSteinFunction.isSteinDomainFunction_preimage_Iic (hφ : IsSteinFunction E φ)
    (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) :
    IsSteinDomainFunction E (φ ⁻¹' Iic 0) φ := by
  have hfr : frontier (φ ⁻¹' Iic 0) = φ ⁻¹' {0} :=
    hreg.frontier_setOfPred_le (isClosed_Iic.preimage hφ.continuous)
      (isOpen_Iio.preimage hφ.continuous)
      fun _ _ ↦ BoundarylessManifold.isInteriorPoint
  refine ⟨hφ.isCompact_setOf_le 0,
    isDomainWithBoundary_preimage_Iic hφ.contMDiff hreg, hφ.contMDiff.contMDiffNear,
    fun x _ ↦ hφ.isStrictlyPlurisubharmonic x, fun _ hx ↦ mem_Iic.1 hx, ?_, fun x hx ↦ ?_⟩
  · rw [hfr]
    ext x
    simp +contextual [mem_preimage, mem_singleton_iff]
  · rw [hfr] at hx
    exact hreg.isRegularPoint hx

/-- The sublevel `{φ ≤ 0}` of a Stein function `φ` with regular value `0` is a Stein domain. -/
theorem IsSteinFunction.isSteinDomain_preimage_Iic (hφ : IsSteinFunction E φ)
    (hreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) : IsSteinDomain E (φ ⁻¹' Iic 0) :=
  (hφ.isSteinDomainFunction_preimage_Iic hreg).isSteinDomain

/-- In complex dimension zero, a set is a Stein domain exactly when it is finite. The manifold is
then discrete; a finite set is a Stein domain with the constant function `-1`. -/
theorem isSteinDomain_iff_finite [FiniteDimensional ℂ E] (hE : finrank ℂ E = 0) :
    IsSteinDomain E V ↔ V.Finite := by
  have : Subsingleton E := finrank_zero_iff.1 hE
  have := 𝓘(ℝ, E).discreteTopology M
  refine ⟨fun h ↦ h.isCompact.finite_of_discrete, fun hV ↦ ⟨fun _ ↦ -1, hV.isCompact,
    .of_finrank_eq_zero finrank_zero_of_subsingleton V, contMDiff_const.contMDiffNear,
    fun _ _ ↦ isManifoldStrictlyPlurisubharmonicAt_iff.2 fun v hv ↦
      (hv (Subsingleton.elim v 0)).elim, fun _ _ ↦ by norm_num, by simp, by simp⟩⟩

end SymplecticGeometry

end
