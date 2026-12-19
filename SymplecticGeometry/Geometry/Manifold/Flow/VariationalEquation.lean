/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import TauCeti.Dynamics.Flow.Variational

/-!
# The variational equation of a flow read in a chart, at every time

Let `ϕ` be a flow on a `C²` manifold `M` modelled on a finite-dimensional real space `E`, whose
orbits are integral curves of a vector field `V`, and let `q` be a chart of the maximal `C²` atlas
of `M`. Read through `q`, the time maps of `ϕ` are the maps `Ψ u = q ∘ ϕ u ∘ q.symm : E → E`, and
`V` is the coordinate field `W = VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm V`. This file proves
the variational equation

`d/du (DΨ_u(z)) = DW(Ψ_s z) ∘ DΨ_s(z)` at `u = s`,

whenever `z` lies in the target of `q`, `ϕ s (q.symm z)` lies in its source, `V` is `C¹` there
and `Ψ s` is differentiable at `z`.

Tau Ceti's `ContDiffAt.hasDerivAt_fderiv_of_eventually_hasDerivAt` gives the equation at the
initial time for a family of maps of `E` that is the identity at that time; Tau Ceti's
`TauCeti.hasDerivAt_mfderiv_extChartAt_comp_flowOf` gives it for the maximal flow of a `C¹`
field, read in an extended chart. Here the flow is any flow with these integral curves and the
chart is any chart of the maximal `C²` atlas, as for charts built by hand. The proof follows that
of `TauCeti.hasDerivAt_mfderiv_extChartAt_comp_timeDependentFlowOf`: near `z`, the group law of
the flow gives `Ψ u = Ψ (u - s) ∘ Ψ s` for every `u`, the family `τ ↦ Ψ τ` near `Ψ s z` is the
identity at `τ = 0` and moves along `W`, so the equation at the initial time applies to it, and
the chain rule carries it to time `s`. The maps `Ψ τ` are differentiable at `Ψ s z` for small `τ`
since their derivatives there are close to the identity, as in
`SymplecticGeometry.Geometry.Manifold.Flow.Linearization`.

## Main results

* `Flow.hasDerivAt_fderiv_comp_comp_symm_of_mem_maximalAtlas`: the variational equation of a flow
  read in a chart of the maximal `C²` atlas, at every time.

## References

* [P. Hartman, *Ordinary Differential Equations*][Hartman2002], Chapter V, Theorem 3.1.
-/

public section

open Filter Set VectorField
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 2 M]

/-- **The variational equation of a flow read in a chart.** Let `ϕ` be a flow on a `C²` manifold
modelled on a finite-dimensional real space, whose orbits are integral curves of a vector field
`V`, and `q` a chart of the maximal `C²` atlas. Let `z` be a point of the target of `q` such that
`ϕ s (q.symm z)` lies in the source of `q`, `V` is `C¹` at `ϕ s (q.symm z)`, and the time-`s` map
read through `q` is differentiable at `z`. Then the derivatives at `z` of the time-`u` maps read
through `q` have, as a function of `u`, the derivative `DW(Ψ_s z) ∘ DΨ_s(z)` at `s`, where `Ψ_u`
is the time-`u` map read through `q` and `W` the coordinate field of `V` in `q`. -/
theorem _root_.Flow.hasDerivAt_fderiv_comp_comp_symm_of_mem_maximalAtlas {ϕ : Flow ℝ M}
    {V : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hϕ : ∀ x, IsMIntegralCurve (fun t ↦ ϕ t x) V)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {z : E}
    (hz : z ∈ q.target) {s : ℝ} (hs : ϕ s (q.symm z) ∈ q.source)
    (hV : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) (ϕ s (q.symm z)))
    (hd : DifferentiableAt ℝ (q ∘ ϕ s ∘ q.symm) z) :
    HasDerivAt (fun u ↦ fderiv ℝ (q ∘ ϕ u ∘ q.symm) z)
      ((fderiv ℝ (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm V) ((q ∘ ϕ s ∘ q.symm) z)).comp
        (fderiv ℝ (q ∘ ϕ s ∘ q.symm) z)) s := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := 2) (by norm_num)
  let ψ : ℝ → E → E := fun u ↦ q ∘ ϕ u ∘ q.symm
  set W := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm V
  set w := ψ s z
  set F : ℝ → E →L[ℝ] E := fun τ ↦ fderiv ℝ (ψ τ) w
  have hx : q.symm w = ϕ s (q.symm z) := q.left_inv hs
  have hw : w ∈ q.target := q.map_source hs
  have hψ0 : ψ 0 =ᶠ[𝓝 w] id := by
    filter_upwards [q.open_target.mem_nhds hw] with y hy
    simp [ψ, q.right_inv hy]
  -- The variational equation at the initial time, for the family `ψ` near `w`.
  have hF0 : HasDerivAt F (fderiv ℝ W w) 0 := by
    have h1 : ContinuousAt (fun p : ℝ × E ↦ ϕ p.1 (q.symm p.2)) (0, w) :=
      ϕ.cont'.continuousAt.comp (f := fun p : ℝ × E ↦ (p.1, q.symm p.2))
        (continuousAt_fst.prodMk ((q.continuousAt_symm hw).comp (x := ((0 : ℝ), w))
          continuousAt_snd))
    have h10 : ϕ (0 : ℝ) (q.symm w) ∈ q.source := by rwa [Flow.map_zero_apply, hx]
    refine ContDiffAt.hasDerivAt_fderiv_of_eventually_hasDerivAt (Y := fun _ ↦ W) ?_ ?_ hψ0 ?_
    · rw [← hx] at hV
      exact ContDiffAt.comp (g := W) ((0 : ℝ), w)
        (hV.contDiffAt_mpullback_symm_of_mem_maximalAtlas (by norm_num) hq hw) contDiffAt_snd
    · exact ContinuousAt.comp_of_eq (q.continuousAt h10) h1 rfl
    · filter_upwards [h1.preimage_mem_nhds (q.open_source.mem_nhds h10)] with p hp
      exact HasMFDerivAt.hasDerivAt_comp_mpullback_symm_of_mem_maximalAtlas
        (IsManifold.maximalAtlas_subset_of_le (by norm_num) hq) (hϕ _ p.1) hp
  -- For small `τ`, the map `ψ τ` is differentiable at `w`, since `F τ` is close to `F 0 = id`.
  have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (ψ τ) w := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Eventually.of_forall fun τ ↦ (differentiableAt_const w).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)
    · have hid : F 0 ≠ 0 := by
        obtain ⟨x, hx⟩ := exists_ne (0 : E)
        intro h
        apply hx
        simpa [F, hψ0.fderiv_eq] using congr($h x)
      filter_upwards [hF0.continuousAt.eventually_ne hid] with τ hτ
      by_contra h
      exact hτ (fderiv_zero_of_not_differentiableAt h)
  -- Near `z`, the group law of the flow gives `ψ u = ψ (u - s) ∘ ψ s`.
  have hsrc : ∀ᶠ y in 𝓝 z, ϕ s (q.symm y) ∈ q.source :=
    ((ϕ.continuous continuous_const continuous_id).continuousAt.comp
      (q.continuousAt_symm hz)).preimage_mem_nhds (q.open_source.mem_nhds hs)
  have hadd (u : ℝ) : ψ u =ᶠ[𝓝 z] ψ (u - s) ∘ ψ s := by
    filter_upwards [hsrc] with y hy
    simp only [ψ, Function.comp_apply, q.left_inv hy]
    rw [← Flow.map_add, sub_add_cancel]
  have hu : ∀ᶠ u in 𝓝 s, DifferentiableAt ℝ (ψ (u - s)) w := by
    have hc : Tendsto (fun u ↦ u - s) (𝓝 s) (𝓝 0) := by
      simpa using (tendsto_id.sub_const s : Tendsto (fun u : ℝ ↦ u - s) (𝓝 s) (𝓝 (s - s)))
    exact hc.eventually hsmall
  have hrel : (fun u ↦ fderiv ℝ (ψ u) z) =ᶠ[𝓝 s] fun u ↦ (F (u - s)).comp (fderiv ℝ (ψ s) z) := by
    filter_upwards [hu] with u hu
    rw [(hadd u).fderiv_eq, fderiv_comp z hu hd]
  have hF : HasDerivAt (fun u ↦ F (u - s)) (fderiv ℝ W w) s :=
    HasDerivAt.comp_sub_const s s (by rwa [sub_self])
  exact ((hF.clm_comp (hasDerivAt_const s (fderiv ℝ (ψ s) z))).congr_deriv
    (by rw [ContinuousLinearMap.comp_zero, add_zero])).congr_of_eventuallyEq hrel

end SymplecticGeometry

end
