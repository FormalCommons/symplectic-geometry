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
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel

/-!
# Persistence of nondegenerate critical points of the real part on a complex manifold

Let `f : M → ℂ` be holomorphic on an open set `U` of a complex manifold modelled on a
finite-dimensional complex normed space `E`, and `K ⊆ U` compact, such that every critical point
in `K` of the real part `x ↦ Re (f x)`, for the underlying real manifold, is nondegenerate. Then
`MDifferentiableOn.exists_isCompact_forall_isManifoldNondegenerateCriticalPoint_re` gives a
compact `L ⊆ U` and `δ > 0` such that for every `g` holomorphic on `U` with `‖g - f‖ < δ` on `L`,
every critical point of `x ↦ Re (g x)` in `K` is again nondegenerate. Only a `C⁰` bound on `g - f`
is asked.

In one chart whose source contains `K` this is the vector-space statement of the namespace `TauCeti`
`HasNondegenerateCriticalPointsOn.exists_isCompact_forall_hasNondegenerateCriticalPointsOn_re`,
read through the chart: nondegeneracy of the critical points in `K` may be computed in the chart
(`TauCeti.hasNondegenerateCriticalPointsOn_comp_extChartAt_symm_image_iff`), and the complex and
real extended charts of `M` are the same map. In general `K` is the union of finitely many compact
pieces, each in the source of one chart (`IsCompact.exists_finset_isCompact_subset_chartAt_source`),
and the compact sets and tolerances of the pieces are combined.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 1.
* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §2.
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
  have hKW : φ '' K ⊆ φ.target ∩ φ.symm ⁻¹' U := by
    rw [← φ.image_source_inter_eq']
    exact image_mono (subset_inter hKs hKU)
  -- Nondegeneracy of the critical points of `Re ∘ g` in `K` is read in the chart.
  have hiff (g : M → ℂ) :
      HasNondegenerateCriticalPointsOn (fun z ↦ ((g ∘ φ.symm) z).re) (φ '' K) ↔
        ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (g y).re) →
          IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (g y).re) x := by
    rw [← hasNondegenerateCriticalPointsOn_comp_extChartAt_symm_image_iff hKx₀, hφ]
    simp only [Function.comp_def]
  obtain ⟨L, hLc, hLW, δ, hδ, hpert⟩ :=
    ((hiff f).2 hnd).exists_isCompact_forall_hasNondegenerateCriticalPointsOn_re
      (hK.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hKs))
      (isOpen_extChartAt_target_inter_preimage hU x₀) hKW
      (hf.differentiableOn_comp_extChartAt_symm x₀)
  refine ⟨φ.symm '' L, hLc.image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono (hLW.trans inter_subset_left)),
    fun _ ⟨z, hz, h⟩ ↦ h ▸ (hLW hz).2, δ, hδ, fun g hg hgf ↦ (hiff g).1 ?_⟩
  exact hpert _ (hg.differentiableOn_comp_extChartAt_symm x₀)
    fun z hz ↦ hgf _ (mem_image_of_mem _ hz)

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
