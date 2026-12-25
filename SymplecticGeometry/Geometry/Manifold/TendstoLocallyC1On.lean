/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Convergence in `C¹_loc` of maps into a manifold

The compactness and bubbling theorems for Floer trajectories conclude that a subsequence of
maps `u k : G → M` from an open subset of a normed space, such as the plane `ℝ × ℝ`, into a
manifold `M` converges to a map `v` in `C¹` on compact subsets. This file names that notion.

## Main definitions

* `SymplecticGeometry.TendstoLocallyC1On I e u v l s`: along the filter `l`, the maps `u k`
  converge to `v` on `s` locally uniformly after the auxiliary map `e : M → F` into a uniform
  space, such as an embedding of `M` into a normed space; pointwise in `M`; and with the
  derivatives of their coordinate expressions `extChartAt I α ∘ u k` in the chart at every point
  `α` of `M`, locally uniformly on the part of `s` that `v` maps into the chart's source.

## Main results

* `SymplecticGeometry.TendstoLocallyC1On.mono`: the convergence passes to a subset.
* `SymplecticGeometry.TendstoLocallyC1On.comp_tendsto`: and to a finer filter of indices, such as
  along a subsequence.
* `SymplecticGeometry.TendstoLocallyC1On.congr`: on an open set, the convergence depends only on
  the values of the limit on that set.
* `SymplecticGeometry.TendstoLocallyC1On.tendsto_comp`: on an open set and through an inducing
  `e`, the maps converge along points that converge in the set, where the limit is continuous.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.6 (bubbling off finitely many points).
-/

public section

open Filter Set Topology

namespace SymplecticGeometry

variable {ι κ G E H M F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [UniformSpace F]

/-- The maps `u k : G → M` converge to `v` in `C¹`, locally uniformly on `s`, along the filter
`l`, read through the auxiliary map `e : M → F` and the charts of `M`: the maps `e ∘ u k`
converge to `e ∘ v` locally uniformly on `s`; the values `u k y` converge to `v y` in `M` at
every `y ∈ s`; and for every point `α` of `M`, the derivatives of `extChartAt I α ∘ u k`
converge to that of `extChartAt I α ∘ v` locally uniformly on the part of `s` that `v` maps into
the source of the chart. -/
structure TendstoLocallyC1On (e : M → F) (u : ι → G → M) (v : G → M) (l : Filter ι)
    (s : Set G) : Prop where
  /-- The maps converge locally uniformly after `e`. -/
  tendstoLocallyUniformlyOn_comp : TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (e ∘ v) l s
  /-- The maps converge pointwise in `M`. -/
  tendsto_apply : ∀ y ∈ s, Tendsto (fun k ↦ u k y) l (𝓝 (v y))
  /-- The derivatives of the coordinate expressions converge locally uniformly in every chart,
  where the limit lies in the chart's source. -/
  tendstoLocallyUniformlyOn_fderiv : ∀ α, TendstoLocallyUniformlyOn
    (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k)) (fderiv ℝ (extChartAt I α ∘ v)) l
    (s ∩ v ⁻¹' (extChartAt I α).source)

namespace TendstoLocallyC1On

variable {I} {e : M → F} {u : ι → G → M} {v v' : G → M} {l : Filter ι} {s t : Set G}

/-- Convergence in `C¹_loc` on `s` gives it on every subset of `s`. -/
theorem mono (h : TendstoLocallyC1On I e u v l s) (hts : t ⊆ s) :
    TendstoLocallyC1On I e u v l t where
  tendstoLocallyUniformlyOn_comp := h.tendstoLocallyUniformlyOn_comp.mono hts
  tendsto_apply y hy := h.tendsto_apply y (hts hy)
  tendstoLocallyUniformlyOn_fderiv α :=
    (h.tendstoLocallyUniformlyOn_fderiv α).mono (inter_subset_inter_left _ hts)

/-- Convergence in `C¹_loc` along `l` gives it along `l'` after reindexing by a map `g` that
tends to `l` along `l'`, such as a subsequence. -/
theorem comp_tendsto (h : TendstoLocallyC1On I e u v l s) {l' : Filter κ} {g : κ → ι}
    (hg : Tendsto g l' l) : TendstoLocallyC1On I e (fun k ↦ u (g k)) v l' s where
  tendstoLocallyUniformlyOn_comp := h.tendstoLocallyUniformlyOn_comp.comp_tendsto hg
  tendsto_apply y hy := (h.tendsto_apply y hy).comp hg
  tendstoLocallyUniformlyOn_fderiv α := (h.tendstoLocallyUniformlyOn_fderiv α).comp_tendsto hg

/-- Convergence in `C¹_loc` on an open set `s` depends only on the values of the limit on `s`:
it passes to a limit `v'` that agrees with `v` on `s`. -/
theorem congr (h : TendstoLocallyC1On I e u v l s) (hs : IsOpen s) (hv : EqOn v v' s) :
    TendstoLocallyC1On I e u v' l s where
  tendstoLocallyUniformlyOn_comp :=
    h.tendstoLocallyUniformlyOn_comp.congr_right fun _ hy ↦ congrArg e (hv hy)
  tendsto_apply y hy := hv hy ▸ h.tendsto_apply y hy
  tendstoLocallyUniformlyOn_fderiv α := by
    have hsrc : s ∩ v' ⁻¹' (extChartAt I α).source = s ∩ v ⁻¹' (extChartAt I α).source := by
      ext y
      exact and_congr_right fun hy ↦ by rw [mem_preimage, mem_preimage, hv hy]
    rw [hsrc]
    exact (h.tendstoLocallyUniformlyOn_fderiv α).congr_right fun y hy ↦
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hs.mem_nhds hy.1)
        fun z hz ↦ congrArg (extChartAt I α) (hv hz))

/-- **Convergence along moving points.** Let the maps `u k` converge to `v` in `C¹_loc` on an
open set `s`, read through an inducing `e`. If `y k → x` along `l`, with `x ∈ s` and `v`
continuous within `s` at `x`, then `u k (y k) → v x`. -/
theorem tendsto_comp (h : TendstoLocallyC1On I e u v l s) (he : IsInducing e) (hs : IsOpen s)
    {x : G} (hx : x ∈ s) (hv : ContinuousWithinAt v s x) {y : ι → G}
    (hy : Tendsto y l (𝓝 x)) : Tendsto (fun k ↦ u k (y k)) l (𝓝 (v x)) := by
  rw [he.tendsto_nhds_iff]
  exact h.tendstoLocallyUniformlyOn_comp.tendsto_comp
    (he.continuous.continuousAt.comp_continuousWithinAt hv) hx (by rwa [hs.nhdsWithin_eq hx])

end TendstoLocallyC1On

end SymplecticGeometry

end
