/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Analysis.Complex.MorsePersistence
import SymplecticGeometry.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.Morse.Hessian

/-!
# Persistence of nondegenerate critical points of the real part on a complex manifold

Let `f : M → ℂ` be holomorphic on an open set `U` of a complex manifold modelled on a
finite-dimensional complex normed space `E`, and `K ⊆ U` compact, such that every critical point
in `K` of the real part `x ↦ Re (f x)`, for the underlying real manifold, is nondegenerate. Then
`MDifferentiableOn.exists_isCompact_forall_isManifoldNondegenerateCriticalPoint_re` gives a
compact `L ⊆ U` and `δ > 0` such that for every `g` holomorphic on `U` with `‖g - f‖ < δ` on `L`,
every critical point of `x ↦ Re (g x)` in `K` is again nondegenerate. Only a `C⁰` bound on `g - f`
is asked.

In one chart whose source contains `K` this is the vector-space statement
`TauCeti.HasNondegenerateCriticalPointsOn.exists_isCompact_forall_re`, read through the chart:
criticality and nondegeneracy may be computed in any chart of the real `C²` maximal atlas
(`TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source`,
`TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas`), and the complex and real
extended charts of `M` are the same map. In general `K` is the union of finitely many compact
pieces, each in the source of one chart (`IsCompact.exists_finset_isCompact_subset_chartAt_source`),
and the compact sets and tolerances of the pieces are combined.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
-/

public section

open Filter Set TauCeti
open scoped Manifold Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {f : M → ℂ} {K U : Set M}

/-- The statement of
`MDifferentiableOn.exists_isCompact_forall_isManifoldNondegenerateCriticalPoint_re` when `K` lies
in the source of one chart. -/
private theorem exists_isCompact_forall_isManifoldNondegenerateCriticalPoint_re_of_subset_source
    (hf : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) f U) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {x₀ : M} (hKx₀ : K ⊆ (chartAt E x₀).source)
    (hnd : ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (f y).re) →
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (f y).re) x) :
    ∃ L, IsCompact L ∧ L ⊆ U ∧ ∃ δ > 0, ∀ g : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) g U →
      (∀ x ∈ L, ‖g x - f x‖ < δ) → ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (g y).re) →
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (g y).re) x := by
  have : IsManifold 𝓘(ℝ, E) 2 M :=
    (IsManifold.of_ne_zero 2 one_ne_zero ‹IsManifold 𝓘(ℂ, E) 1 M›).restrictScalars ℝ
  set φ := extChartAt 𝓘(ℂ, E) x₀ with hφdef
  -- The real extended chart is the complex one.
  have hφ : extChartAt 𝓘(ℝ, E) x₀ = φ := by
    rw [hφdef, extChartAt_modelWithCornersSelf_eq, extChartAt_modelWithCornersSelf_eq]
  have hKs : K ⊆ φ.source := by rwa [extChartAt_source]
  set W := φ.target ∩ φ.symm ⁻¹' U
  have hW : IsOpen W := isOpen_extChartAt_target_inter_preimage hU x₀
  have hKW : φ '' K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨φ.map_source (hKs hy), by simpa [φ.left_inv (hKs hy)] using hKU hy⟩
  have hdiff {g : M → ℂ} (hg : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) g U) :
      DifferentiableOn ℂ (g ∘ φ.symm) W := by
    simpa [Function.comp_def, φ, W] using (mdifferentiableOn_iff.1 hg).2 x₀ (0 : ℂ)
  -- Criticality and nondegeneracy of `Re ∘ g` at a point of `K` are read in the chart.
  have hcrit (g : M → ℂ) {y : M} (hy : y ∈ K) :
      y ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (g y).re) ↔
        fderiv ℝ (fun z ↦ ((g ∘ φ.symm) z).re) (φ y) = 0 := by
    rw [mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_mem_source (x := x₀)
      (by rw [hφ]; exact hKs hy), hφ]
    rfl
  have hnd' (g : M → ℂ) {y : M} (hy : y ∈ K) :
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (g y).re) y ↔
        IsNondegenerateCriticalPoint (fun z ↦ ((g ∘ φ.symm) z).re) (φ y) := by
    rw [isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x₀) (hKx₀ hy)]
    rw [← extChartAt, hφ]
    rfl
  have hM : HasNondegenerateCriticalPointsOn (fun z ↦ ((f ∘ φ.symm) z).re) (φ '' K) := by
    refine hasNondegenerateCriticalPointsOn_iff.2 ?_
    rintro _ ⟨y, hy, rfl⟩ h0
    exact (hnd' f hy).1 (hnd y hy ((hcrit f hy).2 h0))
  obtain ⟨L, hLc, hLW, δ, hδ, hpert⟩ :=
    hM.exists_isCompact_forall_re (hK.image_of_continuousOn
      ((continuousOn_extChartAt x₀).mono hKs)) hW hKW (hdiff hf)
  refine ⟨φ.symm '' L, hLc.image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono (hLW.trans inter_subset_left)),
    fun _ ⟨z, hz, h⟩ ↦ h ▸ (hLW hz).2, δ, hδ, fun g hg hgf y hy hyc ↦ ?_⟩
  exact (hnd' g hy).2 (hasNondegenerateCriticalPointsOn_iff.1
    (hpert _ (hdiff hg) fun z hz ↦ hgf _ (mem_image_of_mem _ hz))
    (mem_image_of_mem _ hy) ((hcrit g hy).1 hyc))

/-- **Nondegenerate critical points of the real part persist under `C⁰`-small holomorphic
changes.** Let `f : M → ℂ` be holomorphic on an open set `U` of a complex manifold modelled on a
finite-dimensional complex normed space, and `K ⊆ U` compact, such that every critical point of
`x ↦ Re (f x)` in `K`, for the underlying real manifold, is nondegenerate. Then there are a compact
`L ⊆ U` and `δ > 0` such that for every `g : M → ℂ` holomorphic on `U` with `‖g x - f x‖ < δ` for
all `x ∈ L`, every critical point of `x ↦ Re (g x)` in `K` is nondegenerate. -/
theorem MDifferentiableOn.exists_isCompact_forall_isManifoldNondegenerateCriticalPoint_re
    [R1Space M] (hf : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) f U) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U)
    (hnd : ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (f y).re) →
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (f y).re) x) :
    ∃ L, IsCompact L ∧ L ⊆ U ∧ ∃ δ > 0, ∀ g : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) g U →
      (∀ x ∈ L, ‖g x - f x‖ < δ) → ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (g y).re) →
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (g y).re) x := by
  obtain ⟨s, P, hPc, hPK, hPs, hKP⟩ := hK.exists_finset_isCompact_subset_chartAt_source E
  choose L hLc hLU δ hδ hpert using fun x ↦
    exists_isCompact_forall_isManifoldNondegenerateCriticalPoint_re_of_subset_source hf (hPc x)
      hU ((hPK x).trans hKU) (hPs x) fun y hy ↦ hnd y (hPK x hy)
  -- One tolerance below all the `δ x`, `x ∈ s`.
  obtain ⟨ε, hεδ, hε⟩ := ((eventually_all_finset s).2 fun x _ ↦
    nhdsWithin_le_nhds (eventually_le_nhds (hδ x))).and
      (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε) |>.exists
  refine ⟨⋃ x ∈ s, L x, s.isCompact_biUnion fun x _ ↦ hLc x, iUnion₂_subset fun x _ ↦ hLU x, ε,
    hε, fun g hg hgf y hy ↦ ?_⟩
  rw [hKP] at hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  exact hpert x g hg (fun z hz ↦ (hgf z (mem_biUnion hx hz)).trans_le (hεδ x hx)) y hyx

end
