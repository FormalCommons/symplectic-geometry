/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient

/-!
# Global primitives that vanish on a compact set

Let `s` be an open subset of a finite-dimensional real normed space `E`, star-convex about `x₀`,
and `K ⊆ s` a compact set, star-convex about the same point. A closed form `ω` of positive degree
on `s` that vanishes on `K` has a primitive near `K` that is defined and smooth on all of `E` and
vanishes on `K` (`StarConvex.exists_contDiff_eqOn_zero_eventually_extDeriv_eq`).

The primitive agrees near `K` with Tau Ceti's Poincaré homotopy operator
`TauCeti.poincareHomotopy x₀ ω`, of which it is a smooth extension to `E`, given by Tau Ceti's
`ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact`. The homotopy operator vanishes on `K`
because every segment from `x₀` to a point of `K` lies in `K`, where `ω` vanishes, and the
extension vanishes wherever the homotopy operator does.

In degree one, a closed `C^r` one-form `w` on `s`, with `1 ≤ r`, is the differential of a
function `θ` that is `C^(r+1)` on `s`: `fderiv ℝ θ x (v 0) = w x v`
(`StarConvex.exists_contDiffOn_forall_fderiv_apply_eq_of_extDeriv_eq_zero`). This is Tau Ceti's
`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero`, stated there for covector
fields `E → E →L[ℝ] F`, carried to one-forms along `ContinuousAlternatingMap.ofSubsingletonLIE`.
It needs no finite dimension.

At its centre, the homotopy operator gains one order of vanishing: if `ω = O(‖x - x₀‖ ^ k)`
near `x₀`, then `poincareHomotopy x₀ ω = O(‖x - x₀‖ ^ (k + 1))` (`TauCeti.isBigO_poincareHomotopy`),
and the same holds for little-o (`TauCeti.isLittleO_poincareHomotopy`), both by Tau Ceti's bound
`TauCeti.norm_poincareHomotopy_le`. So if `ω` tends to zero at `x₀`, its Poincaré homotopy operator
has zero derivative at `x₀` (`TauCeti.hasFDerivAt_poincareHomotopy_self`). None of these results
needs star-convexity, finite dimension or completeness.

## References

* [R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §4 (the
  Poincaré lemma).
-/

public section

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ}

namespace TauCeti

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- A bound `‖ω z‖ ≤ c * ‖z - x₀‖ ^ k` near `x₀`, with `0 ≤ c`, gives the bound
`‖poincareHomotopy x₀ ω y‖ ≤ c * ‖y - x₀‖ ^ (k + 1)` near `x₀`. -/
theorem eventually_norm_poincareHomotopy_le {x₀ : E} {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᶠ z in 𝓝 x₀, ‖ω z‖ ≤ c * ‖z - x₀‖ ^ k) :
    ∀ᶠ y in 𝓝 x₀, ‖poincareHomotopy x₀ ω y‖ ≤ c * ‖y - x₀‖ ^ (k + 1) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun y hy ↦ ?_⟩
  have hseg : ∀ z ∈ segment ℝ x₀ y, ‖ω z‖ ≤ c * ‖y - x₀‖ ^ k := fun z hz ↦ by
    have hzy : ‖z - x₀‖ ≤ ‖y - x₀‖ := norm_sub_le_of_mem_segment hz
    have hz : z ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      exact hzy.trans_lt hy
    exact (hball z hz).trans (by gcongr)
  refine (norm_poincareHomotopy_le hseg).trans ?_
  rw [pow_succ, ← mul_assoc]
  exact div_le_self (by positivity) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- **Order of vanishing of the Poincaré homotopy operator at its centre.** If a form `ω` is
`O(‖x - x₀‖ ^ k)` near `x₀`, then its Poincaré homotopy operator with centre `x₀` is
`O(‖x - x₀‖ ^ (k + 1))` near `x₀`. -/
theorem isBigO_poincareHomotopy {x₀ : E} {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F} {k : ℕ}
    (h : ω =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ k) :
    poincareHomotopy x₀ ω =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ (k + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  simp only [norm_pow, norm_norm] at hC ⊢
  exact eventually_norm_poincareHomotopy_le (le_max_right _ _) <| hC.mono fun z hz ↦
    hz.trans (by gcongr; exact le_max_left _ _)

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- **Order of vanishing of the Poincaré homotopy operator at its centre, little-o form.** If a
form `ω` is `o(‖x - x₀‖ ^ k)` near `x₀`, then its Poincaré homotopy operator with centre `x₀` is
`o(‖x - x₀‖ ^ (k + 1))` near `x₀`. -/
theorem isLittleO_poincareHomotopy {x₀ : E} {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F} {k : ℕ}
    (h : ω =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ k) :
    poincareHomotopy x₀ ω =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ (k + 1) := by
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hω := Asymptotics.isLittleO_iff.1 h hc
  simp only [norm_pow, norm_norm] at hω ⊢
  exact eventually_norm_poincareHomotopy_le hc.le hω

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- **The Poincaré homotopy operator has zero derivative at its centre** when the form tends to
zero there: if `ω x → 0` as `x → x₀`, then `poincareHomotopy x₀ ω` has derivative `0` at `x₀`.
With `TauCeti.poincareHomotopy_self`, both its value and its derivative at `x₀` are zero. A form
that is continuous at `x₀` and vanishes there satisfies the hypothesis. -/
theorem hasFDerivAt_poincareHomotopy_self {x₀ : E} {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : Tendsto ω (𝓝 x₀) (𝓝 0)) :
    HasFDerivAt (poincareHomotopy x₀ ω) (0 : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) x₀ := by
  have h₀ : ω =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 0 := by
    simpa only [pow_zero] using (Asymptotics.isLittleO_one_iff ℝ).2 h
  have h₁ : poincareHomotopy x₀ ω =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 1 := isLittleO_poincareHomotopy h₀
  refine HasFDerivAt.of_isLittleO ?_
  simpa only [poincareHomotopy_self, sub_zero, zero_apply, pow_one,
    Asymptotics.isLittleO_norm_right] using h₁

end TauCeti

namespace StarConvex

omit [FiniteDimensional ℝ E] in
/-- **Closed one-forms on star-convex sets are exact.** Let `s` be open and star-convex about
`x₀`. A `C^r` one-form `w` on `s`, with `1 ≤ r`, that is closed on `s` is the differential of
a function `θ` that is `C^(r+1)` on `s`: `fderiv ℝ θ x (v 0) = w x v` for `x ∈ s`. -/
theorem exists_contDiffOn_forall_fderiv_apply_eq_of_extDeriv_eq_zero {x₀ : E} {s : Set E}
    (hs : StarConvex ℝ x₀ s) (hso : IsOpen s) {r : ℕ∞} (hr : 1 ≤ r)
    {w : E → E [⋀^Fin 1]→L[ℝ] F} (hw : ContDiffOn ℝ r w s)
    (hdw : ∀ x ∈ s, extDeriv w x = 0) :
    ∃ θ : E → F, ContDiffOn ℝ (r + 1) θ s ∧ ∀ x ∈ s, ∀ v : Fin 1 → E,
      fderiv ℝ θ x (v 0) = w x v := by
  set e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)
  have hew : (fun y ↦ e (e.symm (w y))) = w := funext fun y ↦ e.apply_symm_apply _
  obtain ⟨θ, hθ, hθw⟩ := hs.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero hso hr
    (e.symm.contDiff.comp_contDiffOn hw) (hew ▸ hdw)
  refine ⟨θ, hθ, fun x hx v ↦ ?_⟩
  rw [(hθw x hx).fderiv, ← congrFun hew x]
  simp only [e, Function.comp_apply, ContinuousAlternatingMap.ofSubsingletonLIE_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]

/-- Let `s` be open and star-convex about `x₀`, and `K ⊆ s` compact and star-convex about `x₀`.
A `C^r` form `ω` of degree `n + 1` on `s`, with `1 ≤ r`, that is closed on `s` and vanishes on
`K` has a primitive near `K` that vanishes on `K`: a form `α`, `C^r` on all of `E`, with `α = 0`
on `K` and `d α = ω` near `K`. -/
theorem exists_contDiff_eqOn_zero_eventually_extDeriv_eq {x₀ : E} {s K : Set E}
    (hs : StarConvex ℝ x₀ s) (hso : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hKx₀ : StarConvex ℝ x₀ K) {r : ℕ∞} (hr : 1 ≤ r) {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    (hω : ContDiffOn ℝ r ω s) (hclosed : ∀ y ∈ s, extDeriv ω y = 0) (hωK : EqOn ω 0 K) :
    ∃ α : E → E [⋀^Fin n]→L[ℝ] F, ContDiff ℝ r α ∧ EqOn α 0 K ∧
      ∀ᶠ x in 𝓝ˢ K, extDeriv α x = ω x := by
  set β := TauCeti.poincareHomotopy x₀ ω with hβ
  have hβK : EqOn β 0 K := fun x hx ↦ by
    rw [hβ, TauCeti.poincareHomotopy_congr (ω₂ := 0) fun y hy ↦ hωK (hKx₀.segment_subset hx hy),
      TauCeti.poincareHomotopy_zero, Pi.zero_apply]
  obtain ⟨α, hα, -, -, hαβ, hαe⟩ :=
    (hs.contDiffOn_poincareHomotopy hso hω).exists_contDiff_eventuallyEq_on_isCompact hK hso hKs
  refine ⟨α, hα, fun x hx ↦ Function.notMem_support.1 fun h ↦ hαβ h (hβK hx),
    eventually_nhdsSet_iff_forall.2 fun x hx ↦ ?_⟩
  filter_upwards [(hαe x hx).eventually_nhds, hso.mem_nhds (hKs hx)] with y hy hys
  rw [EventuallyEq.extDeriv_eq hy,
    hs.extDeriv_poincareHomotopy hso (hω.of_le (by exact_mod_cast hr)) hclosed hys]

end StarConvex

end
