/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import SymplecticGeometry.Analysis.Calculus.FDeriv.Invertible
import SymplecticGeometry.Dynamics.Flow.Chart
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Geometry.Manifold.Flow.Variational
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The variational equation of a flow: in a chart, and integrated along a solution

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
since their derivatives there are close to the identity, hence invertible
(`ContinuousAt.eventually_differentiableAt_family_of_isInvertible_fderiv`).

On a finite-dimensional real space `E`, seen as a manifold modelled on itself, the variational
equation integrates to a closed formula along a solution. Let `X` be a jointly `C¹`
time-dependent vector field on `E` and `γ` a solution of `γ' t = X t (γ t)` defined for all time.
The differential at `γ s` of the maximal time-dependent flow `φ_{s,t}` of `X` (Tau Ceti's
`TauCeti.timeDependentFlowOf`) is the left Dyson series of the linearized field
`r ↦ DX_{s+r}(γ (s + r))` over `[0, t - s]`
(`TauCeti.fderiv_timeDependentFlowOf_eq_dysonSeriesLeft`).
No Lipschitz bound or completeness of `X` is assumed, unlike in Tau Ceti's
`TauCeti.fderiv_timeDependentFlow_eq_dysonSeriesLeft`, which is about the global flow of a
globally Lipschitz field; the solution `γ` keeps the flow defined along it. The proof follows that
of `TauCeti.fderiv_timeDependentFlow_eq_dysonSeriesLeft`: on `E` the extended charts are the
identity, so Tau Ceti's `TauCeti.hasDerivAt_mfderiv_extChartAt_comp_timeDependentFlowOf` says that
`Γ u = Dφ_{s,u}(γ s)` solves `Γ' u = DX_u(γ u) ∘ Γ u` with `Γ s = id`, and Tau Ceti's
`TauCeti.eq_dysonSeriesLeft_mul` identifies `Γ` with the Dyson series.

## Main results

* `Flow.hasDerivAt_fderiv_comp_comp_symm_of_mem_maximalAtlas`: the variational equation of a flow
  read in a chart of the maximal `C²` atlas, at every time.
* `TauCeti.fderiv_timeDependentFlowOf_eq_dysonSeriesLeft`,
  `TauCeti.mfderiv_timeDependentFlowOf_eq_dysonSeriesLeft`: along a solution defined for all time,
  the differential of the time-dependent flow of a `C¹` field on a vector space is the left Dyson
  series of the linearized field;
  `TauCeti.fderiv_timeDependentFlowOf_eq_dysonSeriesLeft_of_contDiff`
  takes the field as a `C¹` map `ℝ × E → E`.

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
  let ψ : ℝ → E → E := fun u ↦ q ∘ ϕ u ∘ q.symm
  set W := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm V
  set w := ψ s z
  set F : ℝ → E →L[ℝ] E := fun τ ↦ fderiv ℝ (ψ τ) w
  have hx : q.symm w = ϕ s (q.symm z) := q.left_inv hs
  have hw : w ∈ q.target := q.map_source hs
  have hψ0 : ψ 0 =ᶠ[𝓝 w] id := ϕ.comp_zero_comp_symm_eventuallyEq_id hw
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
    have hF00 : F 0 = ContinuousLinearMap.id ℝ E := ϕ.fderiv_comp_zero_comp_symm hw
    exact hF0.continuousAt.eventually_differentiableAt_family_of_isInvertible_fderiv
      (hF00 ▸ ContinuousLinearMap.isInvertible_id : (F 0).IsInvertible)
  -- Near `z`, the group law of the flow gives `ψ u = ψ (u - s) ∘ ψ s`.
  have hsrc : ∀ᶠ y in 𝓝 z, ϕ s (q.symm y) ∈ q.source :=
    ((ϕ.continuous_toFun _).continuousAt.comp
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

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : ℝ → (x : E) → TangentSpace 𝓘(ℝ, E) x} {γ : ℝ → E}

/-- **The differential of a time-dependent flow along a solution is a Dyson series.** Let `X` be
a jointly `C¹` time-dependent vector field on a finite-dimensional real space `E`, and `γ` a
solution of `γ' t = X t (γ t)` defined for all time. Then the derivative at `γ s` of the maximal
flow `timeDependentFlowOf X s t` from time `s` to time `t` is the left Dyson series, over
`[0, t - s]`, of the linearized field `r ↦ DX_{s+r}(γ (s + r))`. Unlike Tau Ceti's
`TauCeti.fderiv_timeDependentFlow_eq_dysonSeriesLeft`, no global Lipschitz bound on `X` is
assumed. -/
theorem fderiv_timeDependentFlowOf_eq_dysonSeriesLeft
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent 1
      (fun p : ℝ × E ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hγ : ∀ t, HasDerivAt γ (X t (γ t)) t) (s t : ℝ) :
    fderiv ℝ (timeDependentFlowOf X s t) (γ s) =
      dysonSeriesLeft (fun r ↦ fderiv ℝ (X (s + r)) (γ (s + r))) (t - s) := by
  have hγ' (u : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))) :=
    (hγ u).hasFDerivAt.hasMFDerivAt
  have hXc : ContDiff ℝ 1 (fun p : ℝ × E ↦ X p.1 p.2) := by
    have h := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp hX
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  have hA : Continuous fun r ↦ fderiv ℝ (X r) (γ r) :=
    (hXc.fderiv (contDiff_zero.2 (continuous_iff_continuousAt.2 fun u ↦
      (hγ u).continuousAt)) le_rfl).continuous
  let Γ : ℝ → E →L[ℝ] E := fun u ↦ fderiv ℝ (timeDependentFlowOf X s u) (γ s)
  have hΓ (u : ℝ) : HasDerivAt Γ (fderiv ℝ (X u) (γ u) * Γ u) u := by
    have h := hasDerivAt_mfderiv_extChartAt_comp_timeDependentFlowOf hX (z := γ s)
      (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ' s u) (by simp)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      modelWithCornersSelf_coe, range_id, VectorField.mpullbackWithin_univ,
      VectorField.mpullback_id, timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX hγ',
      Function.id_comp, mfderiv_eq_fderiv] at h
    -- The tangent spaces of `E` are `E` by definition, which identifies the two types of `h`.
    exact h
  have h := eq_dysonSeriesLeft_mul (hA.comp (continuous_const.add continuous_id))
    (fun r ↦ (hΓ (s + r)).comp_const_add s r) (t - s)
  have hself : Γ s = 1 := by
    have h0 : timeDependentFlowOf X s s = id := funext (timeDependentFlowOf_self X s)
    simp only [Γ, h0, fderiv_id, ContinuousLinearMap.one_def]
  simpa only [add_zero, hself, mul_one, add_sub_cancel, Function.comp_def, Pi.add_apply,
    id_eq] using h

/-- **The differential of a time-dependent flow along a solution is a Dyson series**, with the
manifold derivative: `fderiv_timeDependentFlowOf_eq_dysonSeriesLeft` for `mfderiv`. -/
theorem mfderiv_timeDependentFlowOf_eq_dysonSeriesLeft
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent 1
      (fun p : ℝ × E ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hγ : ∀ t, HasDerivAt γ (X t (γ t)) t) (s t : ℝ) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (timeDependentFlowOf X s t) (γ s) =
      dysonSeriesLeft (fun r ↦ fderiv ℝ (X (s + r)) (γ (s + r))) (t - s) := by
  rw [mfderiv_eq_fderiv, fderiv_timeDependentFlowOf_eq_dysonSeriesLeft hX hγ]
  -- `NormedSpace.fromTangentSpace` is the identity of `E`, by definition.
  rfl

/-- **The differential of a time-dependent flow along a solution is a Dyson series**, for a field
given as a `C¹` map `ℝ × E → E`: `fderiv_timeDependentFlowOf_eq_dysonSeriesLeft` with the
hypothesis `ContDiff ℝ 1 (uncurry X)`. -/
theorem fderiv_timeDependentFlowOf_eq_dysonSeriesLeft_of_contDiff {X : ℝ → E → E}
    (hX : ContDiff ℝ 1 (Function.uncurry X)) (hγ : ∀ t, HasDerivAt γ (X t (γ t)) t) (s t : ℝ) :
    fderiv ℝ (timeDependentFlowOf (I := 𝓘(ℝ, E)) X s t) (γ s) =
      dysonSeriesLeft (fun r ↦ fderiv ℝ (X (s + r)) (γ (s + r))) (t - s) := by
  refine fderiv_timeDependentFlowOf_eq_dysonSeriesLeft ?_ hγ s t
  have h : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) 1 (Function.uncurry X) := hX.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact contMDiff_tangentBundle_mk_modelSpace contMDiff_snd h

end TauCeti

end
