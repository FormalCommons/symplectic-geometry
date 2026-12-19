/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The derivative of a flow at a zero of its vector field

Let `ϕ` be a flow on a boundaryless manifold modelled on a finite-dimensional real space, whose
orbits are integral curves of a vector field `V`, and let `c` be a zero of `V` at which `V` is
`C¹`. Every time map fixes `c`. Read in the extended chart `e` at `c`, the derivative of the
time-`t` map at `e c` is `exp (t • A)`, where `A` is the derivative of the chart expression of `V`
at `e c` (`vectorFieldChartDerivative`).

The proof follows the linearization of a flow at an equilibrium. Write `F t` for the derivative at
`e c` of the time-`t` map read in the chart. The variational equation at the initial time
(Tau Ceti's `ContDiffAt.hasDerivAt_fderiv_of_eventually_hasDerivAt`) gives `F' 0 = A`, with
`F 0 = id`. Since every time map fixes `c`, the group law of the flow gives
`F (s + t) = F s ∘ F t`, so `F' t = A ∘ F t` for every `t`, and `F` is the solution
`t ↦ exp (t • A)` of this linear equation. Near `0` the maps `F s` are close to `id`, so the time
maps are differentiable at `e c` for small times, and hence, by the group law, for all times.
The passage from the group law to the linear equation and its solution by uniqueness follows the
proof of Tau Ceti's `continuousMonoidHom_eq_expUnitHom_of_hasDerivAt`
(`TauCeti/Geometry/Lie/Exponential/OneParameter.lean`), for a family of operators that is not
known in advance to consist of units.

## Main results

* `Flow.hasFDerivAt_extChartAt_comp_comp_symm_of_eq_zero`: the derivative of the time-`t` map of a
  flow at a zero `c` of its vector field, read in the extended chart at `c`, is `exp (t • A)`.

## References

* [P. Hartman, *Ordinary Differential Equations*][Hartman2002], Chapter V, Theorem 3.1 (the
  variational equation, which at a rest point has constant coefficients).
-/

public section

open Filter Set NormedSpace TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]

/-- **The derivative of a flow at a zero of its vector field, in a chart.** Let `ϕ` be a flow on a
`C²` boundaryless Hausdorff manifold modelled on a finite-dimensional real space, whose orbits are
integral curves of a vector field `V`, and let `c` be a zero of `V` at which `V` is `C¹`. If `A` is
the chart derivative of `V` at `c`, then for every `t` the time-`t` map, read in the extended chart
at `c`, has derivative `exp (t • A)` at the image of `c`. -/
theorem _root_.Flow.hasFDerivAt_extChartAt_comp_comp_symm_of_eq_zero {ϕ : Flow ℝ M}
    {V : (x : M) → TangentSpace I x} {c : M}
    (hV : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)) c)
    (hϕ : ∀ x, IsMIntegralCurve (fun t ↦ ϕ t x) V) (hc : V c = 0) {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative I V c) (t : ℝ) :
    HasFDerivAt (extChartAt I c ∘ ϕ t ∘ (extChartAt I c).symm) (exp (t • A))
      (extChartAt I c c) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  set e := extChartAt I c
  set z := e c
  set ψ : ℝ → E → E := fun u ↦ e ∘ ϕ u ∘ e.symm
  set Y : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I e.symm V (range I)
  set F : ℝ → E →L[ℝ] E := fun u ↦ fderiv ℝ (ψ u) z
  have hzt : z ∈ e.target := mem_extChartAt_target c
  have hzc : e.symm z = c := extChartAt_to_inv c
  have hte : e.target ∈ 𝓝 z := extChartAt_target_mem_nhds c
  -- Every time map fixes the zero `c` of `V`.
  have hfix (u : ℝ) : ϕ u c = c := by
    have h := (hϕ c).apply_eq_of_eq_zero (t₀ := 0) (by rwa [Flow.map_zero_apply])
      (by rwa [Flow.map_zero_apply]) u
    rwa [Flow.map_zero_apply] at h
  have hψz (u : ℝ) : ψ u z = z := by
    simp only [ψ, Function.comp_apply, hzc, hfix, z]
  -- The derivative of the chart expression of `V` at `z` is `A`.
  have hAY : fderiv ℝ Y z = A := by
    apply ContinuousLinearMap.coe_injective
    simp only [Y, e, z, hA, vectorFieldChartDerivative_def, I.range_eq_univ,
      VectorField.mpullbackWithin_univ]
  -- The group law, read in the chart near `z`.
  have hadd (s u : ℝ) : ψ (s + u) =ᶠ[𝓝 z] ψ s ∘ ψ u := by
    have hcont : ContinuousAt (fun q ↦ ϕ u (e.symm q)) z :=
      ((ϕ.continuous continuous_const continuous_id).continuousAt).comp
        (continuousAt_extChartAt_symm c)
    have hsrc : ∀ᶠ q in 𝓝 z, ϕ u (e.symm q) ∈ e.source :=
      hcont.preimage_mem_nhds (by rw [hzc, hfix]; exact extChartAt_source_mem_nhds c)
    filter_upwards [hsrc] with q hq
    simp only [ψ, Function.comp_apply, e.left_inv hq, ϕ.map_add]
  have hψ0 : ψ 0 =ᶠ[𝓝 z] id := by
    filter_upwards [hte] with q hq
    simp [ψ, e.right_inv hq]
  have hF00 : F 0 = ContinuousLinearMap.id ℝ E := by
    simp only [F]
    rw [hψ0.fderiv_eq, fderiv_id]
  -- The variational equation at the initial time: `F' 0 = A`.
  have hF0 : HasDerivAt F A 0 := by
    rw [← hAY]
    have h1 : ContinuousAt (fun p : ℝ × E ↦ ϕ p.1 (e.symm p.2)) (0, z) :=
      ϕ.cont'.continuousAt.comp (f := fun p : ℝ × E ↦ (p.1, e.symm p.2))
        (continuousAt_fst.prodMk
          ((continuousAt_extChartAt_symm c).comp (x := ((0 : ℝ), z)) continuousAt_snd))
    have h10 : ϕ (0 : ℝ) (e.symm z) = c := by rw [hzc, Flow.map_zero_apply]
    refine ContDiffAt.hasDerivAt_fderiv_of_eventually_hasDerivAt (Y := fun _ ↦ Y) ?_ ?_ ?_ ?_
    · have hX : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
          (fun p : ℝ × M ↦ (⟨p.2, V p.2⟩ : TangentBundle I M)) ((0 : ℝ), e.symm z) := by
        rw [hzc]
        exact hV.comp ((0 : ℝ), c) (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)))
      exact hX.contDiffAt_uncurry_mpullbackWithin_extChartAt_symm (X := fun _ ↦ V)
        (n := 2) (by norm_num) hzt
    · exact ContinuousAt.comp_of_eq (continuousAt_extChartAt c) h1 h10
    · exact hψ0
    · have hsrc : ∀ᶠ p : ℝ × E in 𝓝 (0, z), ϕ p.1 (e.symm p.2) ∈ e.source :=
        h1.preimage_mem_nhds (by rw [h10]; exact extChartAt_source_mem_nhds c)
      filter_upwards [hsrc] with p hp
      exact (hϕ (e.symm p.2) p.1).hasDerivAt_extChartAt_comp_mpullbackWithin hp
  -- The time maps are differentiable at `z` for small times, since `F s` is close to `id`.
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (ψ s) z := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Eventually.of_forall fun s ↦ (differentiableAt_const z).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ Subsingleton.elim _ _)
    · have hid : F 0 ≠ 0 := by
        obtain ⟨x, hx⟩ := exists_ne (0 : E)
        intro h
        apply hx
        simpa [hF00] using congr($h x)
      filter_upwards [hF0.continuousAt.eventually_ne hid] with s hs
      by_contra h
      exact hs (fderiv_zero_of_not_differentiableAt h)
  have hdiffAdd {s u : ℝ} (hs : DifferentiableAt ℝ (ψ s) z) (hu : DifferentiableAt ℝ (ψ u) z) :
      DifferentiableAt ℝ (ψ (s + u)) z :=
    (DifferentiableAt.comp z (by rwa [hψz u]) hu).congr_of_eventuallyEq (hadd s u)
  -- Hence, by the group law, for all times.
  have hdiff (u : ℝ) : DifferentiableAt ℝ (ψ u) z := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
    obtain ⟨n, hn⟩ := exists_nat_gt (|u| / ε)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have ha : DifferentiableAt ℝ (ψ (u / n)) z := by
      refine hball ?_
      rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ hn0]
      rwa [div_lt_iff₀ hε, mul_comm] at hn
    have hk (k : ℕ) : DifferentiableAt ℝ (ψ (k * (u / n))) z := by
      induction k with
      | zero => simpa using hball (by simpa using hε)
      | succ k ih =>
        have h := hdiffAdd ha ih
        rwa [show u / n + k * (u / n) = ((k + 1 : ℕ) : ℝ) * (u / n) by push_cast; ring] at h
    simpa [mul_div_cancel₀ u hn0.ne'] using hk n
  -- The group law for the derivatives, and the linear equation `F' u = A ∘ F u`.
  have hmul (s u : ℝ) : F (s + u) = F s * F u := by
    simp only [F]
    rw [(hadd s u).fderiv_eq, fderiv_comp z (by rw [hψz u]; exact hdiff s) (hdiff u), hψz u,
      ContinuousLinearMap.mul_def]
  have hderiv (u : ℝ) : HasDerivAt F (A * F u) u := by
    have h1 : HasDerivAt (fun s ↦ F (s - u)) A u :=
      HasDerivAt.comp_sub_const u u (by simpa using hF0)
    have h2 := h1.mul_const (F u)
    have h3 : (fun s ↦ F (s - u) * F u) = F := funext fun s ↦ by rw [← hmul, sub_add_cancel]
    rwa [h3] at h2
  have hode : F = fun u ↦ exp (u • A) :=
    ODE_solution_unique_univ (v := fun _ L ↦ A * L) (s := fun _ ↦ univ) (t₀ := 0)
      (fun _ ↦ (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) A).lipschitzWith.lipschitzOnWith)
      (fun u ↦ ⟨hderiv u, mem_univ _⟩)
      (fun u ↦ ⟨hasDerivAt_exp_smul_const' A u, mem_univ _⟩)
      (by rw [hF00, zero_smul, exp_zero, ContinuousLinearMap.one_def])
  have h := (hdiff t).hasFDerivAt
  rwa [show fderiv ℝ (ψ t) z = exp (t • A) from congrFun hode t] at h

end SymplecticGeometry

end
