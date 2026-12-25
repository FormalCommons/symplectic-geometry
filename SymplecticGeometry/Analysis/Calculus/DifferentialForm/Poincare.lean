/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Analysis.PDE.SeibergWitten.RadialGauge
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Primitives of closed forms on star-convex sets

This file draws consequences from Tau Ceti's Poincaré lemma on star-convex sets, which is stated
through the Poincaré homotopy operator `TauCeti.poincareHomotopy x₀`: in degree one it names a
primitive of a closed one-form; in every positive degree it gives primitives that vanish on a
compact set; and it bounds the order of vanishing of the homotopy operator at its centre.

## Closed one-forms

Let `s` be an open subset of a real normed space `E`, star-convex about `x₀`, and `w` a closed
`C¹` one-form on `s` with values in a complete normed space `F`. The homotopy operator turns `w`
into a zero-form, which is a function `θ x = poincareHomotopy x₀ w x ![]`. Its derivative at each
point of `s` is `w`, read as a continuous linear map
(`StarConvex.hasFDerivAt_poincareHomotopy_apply`), by Tau Ceti's
`StarConvex.extDeriv_poincareHomotopy` and Mathlib's `extDeriv_constOfIsEmpty`; the argument is that
of Tau Ceti's `StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero_of_subset`,
where the function stays inside an existential. When `w` is `C^r`, with `1 ≤ r`, the function `θ`
is `C^(r+1)` on `s` (`StarConvex.contDiffOn_poincareHomotopy_apply`), as in Tau Ceti's
`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero`, so that closed one-forms on
`s` are exact (`StarConvex.exists_contDiffOn_forall_fderiv_apply_eq_of_extDeriv_eq_zero`).

For a real one-form `b`, the function `θ` is Tau Ceti's radial phase
`TauCeti.SeibergWitten.radialPhase x₀ b`, so the radial phase of a closed form is a primitive of
it (`StarConvex.hasFDerivAt_radialPhase`); and it is `C^r` in a parameter when `b` is
(`Convex.contDiffOn_uncurry_radialPhase`, from Tau Ceti's
`Convex.contDiffOn_uncurry_poincareHomotopy`). None of these results needs finite dimension.

## Primitives that vanish on a compact set

Let now `E` be finite-dimensional, and `K ⊆ s` a compact set, star-convex about the same point
`x₀`. A closed form `ω` of positive degree on `s` that vanishes on `K` has a primitive near `K`
that is defined and smooth on all of `E` and vanishes on `K`
(`StarConvex.exists_contDiff_eqOn_zero_eventually_extDeriv_eq`).

The primitive agrees near `K` with the homotopy operator `TauCeti.poincareHomotopy x₀ ω`, of
which it is a smooth extension to `E`, given by Tau Ceti's
`ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact`. The homotopy operator vanishes on `K`
because every segment from `x₀` to a point of `K` lies in `K`, where `ω` vanishes, and the
extension vanishes wherever the homotopy operator does.

## Order of vanishing at the centre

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
/-- **The radial primitive of a closed one-form.** Let `s` be open and star-convex about `x₀`,
and `w` an `F`-valued `C¹` one-form on `s` that is closed on `s`. Then the zero-form
`TauCeti.poincareHomotopy x₀ w`, read as the function `θ x = poincareHomotopy x₀ w x ![]`, that is
`θ x = ∫₀¹ w (x₀ + r (x - x₀)) (x - x₀) dr`, is a primitive of `w` on `s`: at each `x ∈ s` its
derivative is `w x`, read as a continuous linear map. -/
theorem hasFDerivAt_poincareHomotopy_apply {x₀ x : E} {s : Set E} (hs : StarConvex ℝ x₀ s)
    (hso : IsOpen s) {w : E → E [⋀^Fin 1]→L[ℝ] F} (hw : ContDiffOn ℝ 1 w s)
    (hdw : ∀ y ∈ s, extDeriv w y = 0) (hx : x ∈ s) :
    HasFDerivAt (fun y ↦ TauCeti.poincareHomotopy x₀ w y ![])
      ((ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)).symm (w x)) x := by
  set θ : E → F := fun y ↦ TauCeti.poincareHomotopy x₀ w y ![]
  have hθ : ContDiffOn ℝ 1 θ s :=
    (ContinuousAlternatingMap.apply ℝ E F ![]).contDiff.comp_contDiffOn
      (hs.contDiffOn_poincareHomotopy hso hw)
  -- A zero-form is the constant alternating map with its value at the empty family.
  have hK : TauCeti.poincareHomotopy x₀ w =
      fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (θ y) := by
    funext y
    ext v
    simp [θ, Subsingleton.elim v ![]]
  have h := hs.extDeriv_poincareHomotopy hso hw hdw hx
  rw [hK, extDeriv_constOfIsEmpty] at h
  rw [← h, Equiv.symm_apply_apply]
  exact ((hθ.differentiableOn one_ne_zero x hx).differentiableAt (hso.mem_nhds hx)).hasFDerivAt

omit [FiniteDimensional ℝ E] in
/-- **The radial phase of a closed one-form is a primitive.** Let `s` be open and star-convex
about `x₀`, and `b` a real `C¹` one-form on `s` that is closed on `s`. Then Tau Ceti's radial phase
`TauCeti.SeibergWitten.radialPhase x₀ b`, `x ↦ ∫₀¹ b (x₀ + r (x - x₀)) (x - x₀) dr`, is a
primitive of `b` on `s`: at each `x ∈ s` its derivative is `b x`, read as a continuous linear
map. This is the real case of `StarConvex.hasFDerivAt_poincareHomotopy_apply`. -/
theorem hasFDerivAt_radialPhase {x₀ x : E} {s : Set E} (hs : StarConvex ℝ x₀ s) (hso : IsOpen s)
    {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} (hb : ContDiffOn ℝ 1 b s) (hdb : ∀ y ∈ s, extDeriv b y = 0)
    (hx : x ∈ s) :
    HasFDerivAt (TauCeti.SeibergWitten.radialPhase x₀ b)
      ((ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm (b x)) x := by
  have h : TauCeti.SeibergWitten.radialPhase x₀ b =
      fun y ↦ TauCeti.poincareHomotopy x₀ b y ![] :=
    funext fun y ↦ by simp [TauCeti.SeibergWitten.poincareHomotopy_eq_constOfIsEmpty_radialPhase]
  rw [h]
  exact hs.hasFDerivAt_poincareHomotopy_apply hso hb hdb hx

omit [FiniteDimensional ℝ E] in
/-- **The radial primitive of a closed one-form is one degree smoother than the form.** Let `s`
be open and star-convex about `x₀`, and `w` an `F`-valued `C^r` one-form on `s`, with `1 ≤ r`,
that is closed on `s`. Then the function `θ x = TauCeti.poincareHomotopy x₀ w x ![]` is `C^(r+1)`
on `s`. -/
theorem contDiffOn_poincareHomotopy_apply {x₀ : E} {s : Set E} (hs : StarConvex ℝ x₀ s)
    (hso : IsOpen s) {r : ℕ∞} (hr : 1 ≤ r) {w : E → E [⋀^Fin 1]→L[ℝ] F}
    (hw : ContDiffOn ℝ r w s) (hdw : ∀ x ∈ s, extDeriv w x = 0) :
    ContDiffOn ℝ (r + 1) (fun y ↦ TauCeti.poincareHomotopy x₀ w y ![]) s := by
  have hθ := fun (x : E) (hx : x ∈ s) ↦ hs.hasFDerivAt_poincareHomotopy_apply hso
    (hw.of_le (by exact_mod_cast hr)) hdw hx
  -- The derivative of the primitive is `w`, read linearly, which is `C^r`.
  refine (contDiffOn_succ_iff_fderiv_of_isOpen hso).2
    ⟨fun x hx ↦ (hθ x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm.contDiff.comp_contDiffOn
    hw).congr fun x hx ↦ ?_
  rw [(hθ x hx).fderiv, Function.comp_apply,
    ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply]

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
  refine ⟨fun y ↦ TauCeti.poincareHomotopy x₀ w y ![],
    hs.contDiffOn_poincareHomotopy_apply hso hr hw hdw, fun x hx v ↦ ?_⟩
  rw [(hs.hasFDerivAt_poincareHomotopy_apply hso (hw.of_le (by exact_mod_cast hr)) hdw hx).fderiv,
    ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
  exact congrArg (w x) (funext fun i ↦ by rw [Subsingleton.elim i 0])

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

namespace Convex

omit [FiniteDimensional ℝ E] in
/-- **The radial primitive depends smoothly on a parameter.** Let `t ⊆ P` and `s ⊆ E` be convex
with unique derivatives, and `x₀ ∈ s`. If a family `b p` of real one-forms on `E` is `C^r` in
`(p, x)` on `t ×ˢ s`, then so is its radial phase `TauCeti.SeibergWitten.radialPhase x₀ (b p) x`.
This is Tau Ceti's `Convex.contDiffOn_uncurry_poincareHomotopy` read through evaluation on the
empty family of vectors. -/
theorem contDiffOn_uncurry_radialPhase {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x₀ : E} {s : Set E} {t : Set P} {b : P → E → E [⋀^Fin 1]→L[ℝ] ℝ} (ht : Convex ℝ t)
    (htu : UniqueDiffOn ℝ t) (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (hx₀ : x₀ ∈ s)
    {r : ℕ∞} (hb : ContDiffOn ℝ r (Function.uncurry b) (t ×ˢ s)) :
    ContDiffOn ℝ r (fun q : P × E ↦ TauCeti.SeibergWitten.radialPhase x₀ (b q.1) q.2)
      (t ×ˢ s) :=
  ((ContinuousAlternatingMap.apply ℝ E ℝ ![]).contDiff.comp_contDiffOn
    (ht.contDiffOn_uncurry_poincareHomotopy htu hs hsu hx₀ hb)).congr fun q _ ↦ by
    simp [TauCeti.SeibergWitten.poincareHomotopy_eq_constOfIsEmpty_radialPhase]

end Convex

end
