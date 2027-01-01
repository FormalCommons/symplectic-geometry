/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Locally uniform limits of holomorphic functions on a complex manifold

A locally uniform limit, on an open subset of a complex manifold modelled on a
finite-dimensional space, of functions holomorphic there is holomorphic there
(`TendstoLocallyUniformlyOn.mdifferentiableOn`).

The proof reads the functions in the extended chart at each point, where the convergence stays
locally uniform (`TendstoLocallyUniformlyOn.comp`), and applies Tau Ceti's
`TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace`, the statement for open
subsets of a finite-dimensional complex normed space.
-/

public section

open Filter Set
open scoped Manifold Topology

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [CompleteSpace G]

/-- **Locally uniform limits of holomorphic functions on a manifold.** On a boundaryless complex
manifold modelled on a finite-dimensional space, if functions `F n` into a complex Banach space,
eventually holomorphic on an open set `s`, converge to `f` locally uniformly on `s`, then `f` is
holomorphic on `s`. -/
theorem TendstoLocallyUniformlyOn.mdifferentiableOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → M → G} {f : M → G} {s : Set M} (h : TendstoLocallyUniformlyOn F f l s)
    (hF : ∀ᶠ n in l, MDifferentiableOn I 𝓘(ℂ, G) (F n) s) (hs : IsOpen s) :
    MDifferentiableOn I 𝓘(ℂ, G) f s := by
  intro x hx
  set e := extChartAt I x
  set V := e.target ∩ e.symm ⁻¹' s
  have hV : IsOpen V :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hs
  have hlim : TendstoLocallyUniformlyOn (fun n ↦ F n ∘ e.symm) (f ∘ e.symm) l V :=
    h.comp e.symm (fun _ hy ↦ hy.2) ((continuousOn_extChartAt_symm x).mono inter_subset_left)
  have hFV : ∀ᶠ n in l, DifferentiableOn ℂ (F n ∘ e.symm) V := by
    filter_upwards [hF] with n hn y hy
    have hd := ((hn _ hy.2).mdifferentiableAt (hs.mem_nhds hy.2))
      |>.differentiableAt_comp_extChartAt_symm_of_mem_source (e.map_target hy.1)
    rw [e.right_inv hy.1] at hd
    exact hd.differentiableWithinAt
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hd := hlim.differentiableOn_of_locallyCompactSpace hFV hV
  have hxV : e x ∈ V := ⟨mem_extChartAt_target x, by simpa [e, extChartAt_to_inv] using hx⟩
  exact (TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.2
    (hd.differentiableAt (hV.mem_nhds hxV))).mdifferentiableWithinAt

end
