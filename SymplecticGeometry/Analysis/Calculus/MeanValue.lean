/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.Taylor.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.IntervalCases
import SymplecticGeometry.Analysis.Normed.Operator.Prod.OpNormComp
import SymplecticGeometry.Topology.Compactness.Periodic
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Topology.Compactness.Normed

/-!
# Taylor estimates

For a map `f : E → F` and a field `G : E → E →L[ℝ] F` of linear maps, this file compares the
first-order Taylor maps `x ↦ f a + G a (x - a)` at different base points, and bounds the remainder
`f x - f a - G a (x - a)` uniformly over a compact set. When `G = fderiv ℝ f` these are the usual
first-order Taylor expansions; for a general `G` they are the holonomic sections used in the proof
of holonomic approximation in [EliashbergMishachev2002], Chapter 3.

The file also bounds derivatives on a convex set by the mean value inequality and, at second
order, bounds the remainder `f z - TauCeti.taylorPolynomial 2 f x z` on a convex set where `f` is
`C²` and its second derivative stays within `C` of `D²f(x)`.

## Main results

* `SymplecticGeometry.taylor_sub_taylor_eq` and `SymplecticGeometry.norm_taylor_sub_taylor_le`:
  the Taylor maps at `a` and at `b` differ at `x` by minus the remainder `f b - f a - G a (b - a)`
  plus `(G a - G b) (x - b)`.
* `IsCompact.exists_pos_norm_taylor_remainder_le`: over a compact set `K`, for a map `f` that is
  `C¹` at each point of `K` and a `G` that is continuous at each point of `K`, the remainder
  `f x - f a - G a (x - a)` is at most `(‖fderiv ℝ f a - G a‖ + η) * ‖x - a‖`, and `G x` is
  `η`-close to `G a`, for all `a ∈ K` and `x` in a ball of radius independent of `a`. It follows
  from Tau Ceti's uniform first-order estimate `IsCompact.exists_pos_forall_norm_sub_sub_fderiv_le`,
  applied to the constant family `fun _ ↦ f`, and its uniform continuity lemma
  `IsCompact.exists_pos_forall_norm_sub_le`.
* `IsCompact.exists_pos_norm_taylor_sub_le`: in the same setting, the Taylor map at `a` is
  `C¹`-close to `(f, G)` near `a`, and close to the Taylor maps at nearby base points.
* `SymplecticGeometry.contDiff_taylor` and `SymplecticGeometry.fderiv_taylor`: a Taylor map is
  smooth, with constant derivative `G a`.
* `SymplecticGeometry.norm_fderiv_taylor_affine_sub_le`: a Taylor map whose base point
  `L y + p₀` moves affinely with `y`, and whose linear part `Γ y` moves too, has derivative at
  `x` within `‖D Γ (x)‖ ‖x - (L x + p₀)‖` of `D f (L x + p₀) ∘ L + Γ x ∘ (1 - L)`.
* `SymplecticGeometry.norm_le_mul_norm_mul_norm_fderiv_of_norm_fderiv_le`: by the mean value
  inequality along the segment from `0`, a map `h` vanishing at `0` with `‖D h‖ ≤ C ‖D g‖` on a
  ball is bounded by `C K ‖z‖ ‖D g (z)‖` there, when `‖D g (s z)‖ ≤ K ‖D g (z)‖` for `s ∈ [0, 1]`.
* `SymplecticGeometry.norm_fderiv_smul_le_mul_of_eqOn`: radial control of `D g` at a point `z`
  of a ball, when `g` agrees, on an open set containing the ball, with a function that has it
  at `z`.
* `Convex.norm_fderivWithin_sub_le_of_norm_iteratedFDerivWithin_two_le`: on a convex set with
  unique derivatives, a bound `c` on the second derivative within the set makes the derivative
  within the set `c`-Lipschitz there, by the mean value inequality applied to the derivative.
* `Convex.norm_iteratedFDeriv_sub_le_of_norm_iteratedFDeriv_succ_le`: in the same way, on a
  convex set where `f` is `C^(k+1)`, a bound `A` on `D^(k+1) f` makes `D^k f` `A`-Lipschitz.
* `Convex.norm_fderiv_sub_le_of_norm_iteratedFDeriv_two_le`: on a convex set where `f` is `C²`,
  a bound `A` on `D²f` makes `Df` `A`-Lipschitz. It is the case `k = 1` of the bound above.
* `Convex.norm_sub_taylorPolynomial_two_le`: on a convex set containing `x` and `z` where `f` is
  `C²` and `D²f` stays within `C` of `D²f(x)`, the second-order Taylor remainder
  `f z - TauCeti.taylorPolynomial 2 f x z` has norm at most `C ‖z - x‖² / 2`. Its proof adapts
  that of Tau Ceti's `ContDiff.norm_taylorRemainder_fderiv_le`, from
  `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le`, with the same steps. That
  theorem asks for `f` of class `C²` on the whole space and for the bound on the segment from
  `x` to `z`; here `f` need only be `C²` at each point of the convex set, with the bound there.
* `SymplecticGeometry.norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_succ_le`: on a closed ball
  about `c`, bounds `b` on `‖D^k f(c)‖` and `A` on `‖D^(k+1) f‖` give `‖D^k f‖ ≤ b + A r` on the
  ball.
* `SymplecticGeometry.norm_fderiv_le_of_norm_iteratedFDeriv_two_le` and
  `SymplecticGeometry.norm_sub_le_of_norm_iteratedFDeriv_two_le`: on a closed ball about `c`,
  bounds `a` on `‖Df(c)‖` and `A` on `‖D²f‖` give `‖Df‖ ≤ a + A r` and
  `‖f - f c‖ ≤ (a + A r) r` on the ball. The first is the case `k = 1` of the bound above.
* `SymplecticGeometry.norm_fderiv_le_of_norm_iteratedFDeriv_three_le` and
  `SymplecticGeometry.norm_sub_le_of_norm_iteratedFDeriv_three_le`: one order higher than the
  second-order bounds above, bounds `a` on `‖Df(c)‖`, `b` on `‖D²f(c)‖` and `A` on `‖D³f‖` give
  `‖Df‖ ≤ a + (b + A r) r` and `‖f - f c‖ ≤ (a + (b + A r) r) r` on the ball.
* `SymplecticGeometry.norm_iteratedFDeriv_sub_const_le_mul_pow`: bounds on `f z`, `Df(z)` and
  `D²f(z)` of the size of an error at scale `r` give, for each `i ≤ 2` and each constant `c`, a
  bound on `‖Dⁱ(f - c)(z)‖` of the form `A r ^ (2 - i)`.
* `SymplecticGeometry.norm_sub_apply_zero_le_of_norm_fderiv_le`: for a map `g` on `ℝ × E`, a
  bound `M` on `‖Dg‖` along `{t} × closedBall 0 r'` gives `‖g (t, x) - g (t, 0)‖ ≤ M ‖x‖` there.
* `SymplecticGeometry.exists_norm_fderiv_le_and_norm_sub_apply_zero_le`: for `g` of class `C¹`
  on `univ ×ˢ ball 0 r` and periodic in its first variable, one constant gives both bounds on
  `univ ×ˢ closedBall 0 r'`, `r' < r`. The periodicity of `Dg` is
  `SymplecticGeometry.fderiv_add_fst_of_periodic_fst`: the first-coordinate form of Tau Ceti's
  `TauCeti.fderiv_add_snd_of_periodic_snd`, whose proof it adapts.
* `SymplecticGeometry.exists_norm_fderiv_le_and_norm_fderiv_fderiv_le`: for `g` of class `C²`
  there and periodic in its first variable, one constant bounds `Dg` and `D²g` on
  `univ ×ˢ closedBall 0 r'`.

## References

* [Y. Eliashberg and N. Mishachev, *Introduction to the h-Principle*][EliashbergMishachev2002]
-/

public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace SymplecticGeometry

/-- The first-order Taylor maps `x ↦ f a + G a (x - a)` and `x ↦ f b + G b (x - b)` differ by
minus the remainder `f b - f a - G a (b - a)` plus `(G a - G b) (x - b)`. -/
theorem taylor_sub_taylor_eq (f : E → F) (G : E → E →L[ℝ] F) (a b x : E) :
    (f a + G a (x - a)) - (f b + G b (x - b)) =
      -(f b - f a - G a (b - a)) + (G a - G b) (x - b) := by
  have : x - a = (b - a) + (x - b) := by abel
  rw [this, map_add, sub_apply]
  abel

/-- The first-order Taylor maps `x ↦ f a + G a (x - a)` and `x ↦ f b + G b (x - b)` differ at `x`
by at most `‖f b - f a - G a (b - a)‖ + ‖G a - G b‖ * ‖x - b‖`. -/
theorem norm_taylor_sub_taylor_le (f : E → F) (G : E → E →L[ℝ] F) (a b x : E) :
    ‖(f a + G a (x - a)) - (f b + G b (x - b))‖ ≤
      ‖f b - f a - G a (b - a)‖ + ‖G a - G b‖ * ‖x - b‖ := by
  rw [taylor_sub_taylor_eq, ← norm_neg (f b - f a - G a (b - a))]
  exact (norm_add_le _ _).trans (add_le_add_right ((G a - G b).le_opNorm _) _)

/-- The first-order Taylor map `x ↦ f a + G a (x - a)` is smooth. -/
theorem contDiff_taylor (f : E → F) (G : E → E →L[ℝ] F) (a : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x ↦ f a + G a (x - a) :=
  contDiff_const.add ((G a).contDiff.comp (contDiff_id.sub contDiff_const))

/-- The first-order Taylor map `x ↦ f a + G a (x - a)` has derivative `G a` everywhere. -/
theorem hasFDerivAt_taylor (f : E → F) (G : E → E →L[ℝ] F) (a x : E) :
    HasFDerivAt (fun y ↦ f a + G a (y - a)) (G a) x := by
  simpa using ((G a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)).const_add (f a)

/-- The derivative of the first-order Taylor map `x ↦ f a + G a (x - a)` is `G a`. -/
theorem fderiv_taylor (f : E → F) (G : E → E →L[ℝ] F) (a x : E) :
    fderiv ℝ (fun y ↦ f a + G a (y - a)) x = G a :=
  (hasFDerivAt_taylor f G a x).fderiv

/-- **The derivative of a Taylor map with a moving base point.** Let the base point `L y + p₀`
depend affinely on `y`, and let `Γ y` be a field of linear maps. The map
`y ↦ f (L y + p₀) + Γ y (y - (L y + p₀))` has derivative at `x` within
`‖D Γ (x)‖ ‖x - (L x + p₀)‖` of `D f (L x + p₀) ∘ L + Γ x ∘ (1 - L)`. -/
theorem norm_fderiv_taylor_affine_sub_le {f : E → F} {Γ : E → E →L[ℝ] F} (L : E →L[ℝ] E)
    (p₀ x : E) (hf : DifferentiableAt ℝ f (L x + p₀)) (hΓ : DifferentiableAt ℝ Γ x) :
    ‖fderiv ℝ (fun y ↦ f (L y + p₀) + Γ y (y - (L y + p₀))) x -
        ((fderiv ℝ f (L x + p₀)).comp L + (Γ x).comp (ContinuousLinearMap.id ℝ E - L))‖ ≤
      ‖fderiv ℝ Γ x‖ * ‖x - (L x + p₀)‖ := by
  have h₁ : HasFDerivAt (fun y ↦ L y + p₀) L x := L.hasFDerivAt.add_const p₀
  have h₂ : HasFDerivAt (fun y ↦ y - (L y + p₀)) (ContinuousLinearMap.id ℝ E - L) x :=
    (hasFDerivAt_id x).sub h₁
  have h₃ : HasFDerivAt (fun y ↦ f (L y + p₀) + Γ y (y - (L y + p₀)))
      ((fderiv ℝ f (L x + p₀)).comp L +
        ((Γ x).comp (ContinuousLinearMap.id ℝ E - L) + (fderiv ℝ Γ x).flip (x - (L x + p₀)))) x :=
    (hf.hasFDerivAt.comp x h₁).add (hΓ.hasFDerivAt.clm_apply h₂)
  rw [h₃.fderiv,
    ← add_assoc, add_sub_cancel_left, ← ContinuousLinearMap.opNorm_flip]
  exact ContinuousLinearMap.le_opNorm _ _

/-- **A primitive controlled by a derivative that does not grow towards the origin.** Let `z` lie
in the ball `B(0, r)`, and let `g : E → G` have `‖D g (s z)‖ ≤ K ‖D g (z)‖` for `s ∈ [0, 1]`. If
`h : E → F` is differentiable on the ball, vanishes at `0`, and has `‖D h‖ ≤ C ‖D g‖` there, then
`‖h z‖ ≤ C K ‖z‖ ‖D g (z)‖`. -/
theorem norm_le_mul_norm_mul_norm_fderiv_of_norm_fderiv_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : E → G} {h : E → F} {r C K : ℝ} {z : E} (hz : z ∈ Metric.ball 0 r)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ g (s • z)‖ ≤ K * ‖fderiv ℝ g z‖)
    (hh : DifferentiableOn ℝ h (Metric.ball 0 r)) (hh0 : h 0 = 0)
    (hhg : ∀ w ∈ Metric.ball (0 : E) r, ‖fderiv ℝ h w‖ ≤ C * ‖fderiv ℝ g w‖) :
    ‖h z‖ ≤ C * K * ‖z‖ * ‖fderiv ℝ g z‖ := by
  have h0 : (0 : E) ∈ Metric.ball 0 r := Metric.mem_ball_self (Metric.pos_of_mem_ball hz)
  have hseg : segment ℝ 0 z ⊆ Metric.ball 0 r := (convex_ball 0 r).segment_subset h0 hz
  have hmvt (B : ℝ) (hB : ∀ w ∈ segment ℝ 0 z, ‖fderiv ℝ h w‖ ≤ B) : ‖h z‖ ≤ B * ‖z‖ := by
    simpa [hh0] using (convex_segment (0 : E) z).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hseg hw))) hB
      (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
  rcases le_or_gt 0 C with hC | hC
  · refine (hmvt (C * K * ‖fderiv ℝ g z‖) fun w hw ↦ ?_).trans_eq (by ring)
    obtain ⟨s, hs, rfl⟩ := (segment_eq_image' ℝ 0 z ▸ hw :)
    simp only [zero_add, sub_zero] at hw ⊢
    rw [mul_assoc]
    exact (hhg _ (hseg hw)).trans (mul_le_mul_of_nonneg_left (hg s hs) hC)
  · -- For `C < 0` the hypothesis `hhg` forces `D h = 0` and `D g = 0` on the ball.
    have hDg : ‖fderiv ℝ g z‖ = 0 := by
      nlinarith [(norm_nonneg _).trans (hhg z hz), norm_nonneg (fderiv ℝ g z)]
    rw [hDg, mul_zero]
    refine (hmvt 0 fun w hw ↦ (hhg w (hseg hw)).trans ?_).trans_eq (zero_mul _)
    nlinarith [norm_nonneg (fderiv ℝ g w)]

/-- **Radial control passes to a function that agrees with the model near the ball.** Let `z`
lie in the ball `B(0, r)`, let `g` agree with `F` on an open set `S` containing the ball, and let
`‖D F (s z)‖ ≤ K ‖D F (z)‖` for `s ∈ [0, 1]`. Then `‖D g (s z)‖ ≤ K ‖D g (z)‖` for
`s ∈ [0, 1]`. -/
theorem norm_fderiv_smul_le_mul_of_eqOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g F : E → G} {S : Set E} (hS : IsOpen S) {r K : ℝ} (hrS : Metric.ball 0 r ⊆ S)
    (hgF : Set.EqOn g F S) {z : E} (hz : z ∈ Metric.ball 0 r)
    (hK : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ F (s • z)‖ ≤ K * ‖fderiv ℝ F z‖) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ g (s • z)‖ ≤ K * ‖fderiv ℝ g z‖ := fun s hs ↦ by
  have hsz : s • z ∈ Metric.ball (0 : E) r := (convex_ball (0 : E) r).smul_mem_of_zero_mem
    (Metric.mem_ball_self (Metric.pos_of_mem_ball hz)) hz hs
  rw [(Filter.eventuallyEq_of_mem (hS.mem_nhds (hrS hsz)) hgF).fderiv_eq,
    (Filter.eventuallyEq_of_mem (hS.mem_nhds (hrS hz)) hgF).fderiv_eq]
  exact hK s hs

end SymplecticGeometry

/-- **Uniform Taylor estimate.** Let `K` be compact, `f` be `C¹` at each point of `K`, `G` be
continuous at each point of `K`, and `η > 0`. There is `ρ > 0` such that for every `a ∈ K` and
every `x` with `‖x - a‖ < ρ`, the remainder `f x - f a - G a (x - a)` has norm at most
`(‖fderiv ℝ f a - G a‖ + η) * ‖x - a‖`, and `‖G x - G a‖ ≤ η`. -/
theorem IsCompact.exists_pos_norm_taylor_remainder_le {f : E → F} {G : E → E →L[ℝ] F}
    {K : Set E} (hK : IsCompact K) (hf : ∀ a ∈ K, ContDiffAt ℝ 1 f a)
    (hG : ∀ a ∈ K, ContinuousAt G a) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ a ∈ K, ∀ x, ‖x - a‖ < ρ →
      ‖f x - f a - G a (x - a)‖ ≤ (‖fderiv ℝ f a - G a‖ + η) * ‖x - a‖ ∧ ‖G x - G a‖ ≤ η := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hK.exists_pos_forall_norm_sub_sub_fderiv_le (F := fun _ ↦ f) (x := id)
    (fun a ha ↦ (hf a ha).comp _ contDiffAt_snd) continuousOn_id hη
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hK.exists_pos_forall_norm_sub_le (Φ := fun q : E × E ↦ G q.2)
    continuousOn_id (fun a ha ↦ (hG a ha).comp continuousAt_snd) hη
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun a ha x hx ↦
    ⟨?_, h₂ a ha x (hx.le.trans (min_le_right _ _))⟩⟩
  have hrem := h₁ a ha (x - a) (hx.le.trans (min_le_left _ _))
  simp only [id, add_sub_cancel] at hrem
  have heq : f x - f a - G a (x - a) =
      (f x - f a - fderiv ℝ f a (x - a)) + (fderiv ℝ f a - G a) (x - a) := by
    rw [sub_apply]
    abel
  rw [heq, add_mul, add_comm (‖fderiv ℝ f a - G a‖ * _)]
  exact (norm_add_le _ _).trans (add_le_add hrem ((fderiv ℝ f a - G a).le_opNorm _))

/-- **Taylor maps are `C¹`-close to `(f, G)` near their base point, uniformly on a compact set.**
Let `K` be compact, `f` be `C¹` at each point of `K`, `G` be continuous at each point of `K`, and
`η > 0`. There is `ρ > 0` such that for every `a ∈ K` and every `x` with `‖x - a‖ < ρ`, writing
`Tₐ y = f a + G a (y - a)` for the Taylor map at `a`:
* `‖Tₐ x - f x‖ ≤ (‖fderiv ℝ f a - G a‖ + η) * ‖x - a‖`;
* `‖D Tₐ (x) - G x‖ ≤ η`;
* for every `y`, `‖Tₐ y - Tₓ y‖ ≤ (‖fderiv ℝ f a - G a‖ + η) * ‖x - a‖ + η * ‖y - x‖`. -/
theorem IsCompact.exists_pos_norm_taylor_sub_le {f : E → F} {G : E → E →L[ℝ] F}
    {K : Set E} (hK : IsCompact K) (hf : ∀ a ∈ K, ContDiffAt ℝ 1 f a)
    (hG : ∀ a ∈ K, ContinuousAt G a) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ a ∈ K, ∀ x, ‖x - a‖ < ρ →
      ‖(f a + G a (x - a)) - f x‖ ≤ (‖fderiv ℝ f a - G a‖ + η) * ‖x - a‖ ∧
      ‖fderiv ℝ (fun y ↦ f a + G a (y - a)) x - G x‖ ≤ η ∧
      ∀ y, ‖(f a + G a (y - a)) - (f x + G x (y - x))‖ ≤
        (‖fderiv ℝ f a - G a‖ + η) * ‖x - a‖ + η * ‖y - x‖ := by
  obtain ⟨ρ, hρ, h⟩ := hK.exists_pos_norm_taylor_remainder_le hf hG hη
  refine ⟨ρ, hρ, fun a ha x hx ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h a ha x hx
  refine ⟨?_, ?_, fun y ↦ ?_⟩
  · rw [← norm_neg, show -(f a + G a (x - a) - f x) = f x - f a - G a (x - a) by abel]
    exact h₁
  · rw [SymplecticGeometry.fderiv_taylor, norm_sub_rev]
    exact h₂
  · refine (SymplecticGeometry.norm_taylor_sub_taylor_le f G a x y).trans ?_
    rw [norm_sub_rev (G a)]
    gcongr

/-- **The derivative of a map with bounded second derivative is Lipschitz.** Let `s` be a convex
set with unique derivatives and `f` be `C²` on `s`, with `‖D²f‖ ≤ c` on `s` for the iterated
derivative within `s`. Then the derivative within `s` satisfies
`‖Df(y) - Df(x)‖ ≤ c ‖y - x‖` for all `x, y ∈ s`. -/
theorem Convex.norm_fderivWithin_sub_le_of_norm_iteratedFDerivWithin_two_le {f : E → F}
    {s : Set E} {c : ℝ} {x y : E} (hs : Convex ℝ s) (hs' : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ 2 f s) (hf₂ : ∀ z ∈ s, ‖iteratedFDerivWithin ℝ 2 f s z‖ ≤ c)
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖fderivWithin ℝ f s y - fderivWithin ℝ f s x‖ ≤ c * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderivWithin_le
    ((hf.fderivWithin hs' (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero)
    (fun z hz ↦ by
      rw [← norm_iteratedFDerivWithin_one _ (hs' z hz),
        norm_iteratedFDerivWithin_fderivWithin hs' hz]
      exact hf₂ z hz)
    hx hy

/-- **A bound on the next derivative makes an iterated derivative Lipschitz.** Let `s` be a convex
set and `f` be `C^(k+1)` at each point of `s`, with `‖D^(k+1) f‖ ≤ A` on `s`. Then the `k`-th
derivative satisfies `‖D^k f(y) - D^k f(x)‖ ≤ A ‖y - x‖` for all `x, y ∈ s`. -/
theorem Convex.norm_iteratedFDeriv_sub_le_of_norm_iteratedFDeriv_succ_le {f : E → F} {s : Set E}
    {k : ℕ} {A : ℝ} {x y : E} (hs : Convex ℝ s) (hf : ∀ z ∈ s, ContDiffAt ℝ (k + 1) f z)
    (hA : ∀ z ∈ s, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ A) (hx : x ∈ s) (hy : y ∈ s) :
    ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f x‖ ≤ A * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hf z hz).differentiableAt_iteratedFDeriv (by exact_mod_cast k.lt_succ_self))
    (fun z hz ↦ norm_fderiv_iteratedFDeriv.trans_le (hA z hz)) hx hy

/-- **A bound on the second derivative makes the derivative Lipschitz.** Let `s` be a convex set
and `f` be `C²` at each point of `s`, with `‖D²f‖ ≤ A` on `s`. Then the derivative satisfies
`‖Df(y) - Df(x)‖ ≤ A ‖y - x‖` for all `x, y ∈ s`. -/
theorem Convex.norm_fderiv_sub_le_of_norm_iteratedFDeriv_two_le {f : E → F} {s : Set E} {A : ℝ}
    {x y : E} (hs : Convex ℝ s) (hf : ∀ z ∈ s, ContDiffAt ℝ 2 f z)
    (hA : ∀ z ∈ s, ‖iteratedFDeriv ℝ 2 f z‖ ≤ A) (hx : x ∈ s) (hy : y ∈ s) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ A * ‖y - x‖ := by
  simpa only [TauCeti.fderiv_eq_continuousMultilinearCurryFin1_comp, Function.comp_apply,
    ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] using
    hs.norm_iteratedFDeriv_sub_le_of_norm_iteratedFDeriv_succ_le (k := 1) hf hA hx hy

/-- **The second-order Taylor bound on a convex set.** Let `s` be a convex set containing `x` and
`z`, and `f` be `C²` at each point of `s`, with `‖D²f(w) - D²f(x)‖ ≤ C` for `w ∈ s`. Then the
second-order Taylor polynomial of `f` at `x` approximates `f z` with error at most
`C ‖z - x‖² / 2`. -/
theorem Convex.norm_sub_taylorPolynomial_two_le {f : E → F} {s : Set E} {x z : E} {C : ℝ}
    (hs : Convex ℝ s) (hf : ∀ w ∈ s, ContDiffAt ℝ 2 f w)
    (hC : ∀ w ∈ s, ‖fderiv ℝ (fderiv ℝ f) w - fderiv ℝ (fderiv ℝ f) x‖ ≤ C) (hx : x ∈ s)
    (hz : z ∈ s) :
    ‖f z - TauCeti.taylorPolynomial 2 f x z‖ ≤ C * ‖z - x‖ ^ 2 / 2 := by
  have hT := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le (f := f) (x := x)
    (y := z - x) (n := 2) (B := C * ‖z - x‖ ^ 2)
    (fun t ht ↦ hf _ (hs.add_smul_sub_mem hx hz ht)) fun t ht ↦ by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, ← sub_apply,
        ← sub_apply, pow_two, ← mul_assoc]
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      gcongr
      exact hC _ (hs.add_smul_sub_mem hx hz ht)
  rwa [add_sub_cancel, ← TauCeti.taylorPolynomial_apply, Nat.factorial_two, Nat.cast_ofNat] at hT

namespace SymplecticGeometry

/-- **A bound on an iterated derivative on a ball from one on the next.** Let `f` be `C^(k+1)` at
each point of the closed ball of radius `r` about `c`, with `‖D^k f(c)‖ ≤ b` and `‖D^(k+1) f‖ ≤ A`
on the ball. Then `‖D^k f(x)‖ ≤ b + A r` for every `x` in the ball. -/
theorem norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_succ_le {f : E → F} {c x : E} {k : ℕ}
    {r b A : ℝ} (hf : ∀ z ∈ Metric.closedBall c r, ContDiffAt ℝ (k + 1) f z)
    (hb : ‖iteratedFDeriv ℝ k f c‖ ≤ b)
    (hA : ∀ z ∈ Metric.closedBall c r, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ A)
    (hx : x ∈ Metric.closedBall c r) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ b + A * r := by
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self (dist_nonneg.trans hx)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA c hc)
  calc ‖iteratedFDeriv ℝ k f x‖ ≤
        ‖iteratedFDeriv ℝ k f c‖ + ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f c‖ :=
        norm_le_insert' _ _
    _ ≤ b + A * ‖x - c‖ := add_le_add hb
        ((convex_closedBall c r).norm_iteratedFDeriv_sub_le_of_norm_iteratedFDeriv_succ_le
          hf hA hc hx)
    _ ≤ b + A * r := by gcongr; exact mem_closedBall_iff_norm.1 hx

/-- **A bound on the derivative on a ball from one on the second derivative.** Let `f` be `C²` at
each point of the closed ball of radius `r` about `c`, with `‖Df(c)‖ ≤ a` and `‖D²f‖ ≤ A` on the
ball. Then `‖Df(x)‖ ≤ a + A r` for every `x` in the ball. -/
theorem norm_fderiv_le_of_norm_iteratedFDeriv_two_le {f : E → F} {c x : E} {r a A : ℝ}
    (hf : ∀ z ∈ Metric.closedBall c r, ContDiffAt ℝ 2 f z) (ha : ‖fderiv ℝ f c‖ ≤ a)
    (hA : ∀ z ∈ Metric.closedBall c r, ‖iteratedFDeriv ℝ 2 f z‖ ≤ A)
    (hx : x ∈ Metric.closedBall c r) :
    ‖fderiv ℝ f x‖ ≤ a + A * r := by
  simpa only [norm_iteratedFDeriv_one] using
    norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_succ_le (k := 1) hf
      (by rwa [norm_iteratedFDeriv_one]) hA hx

/-- **A bound on the variation of a map on a ball from one on its second derivative.** Let `f` be
`C²` at each point of the closed ball of radius `r` about `c`, with `‖Df(c)‖ ≤ a` and `‖D²f‖ ≤ A`
on the ball. Then `‖f x - f c‖ ≤ (a + A r) r` for every `x` in the ball. -/
theorem norm_sub_le_of_norm_iteratedFDeriv_two_le {f : E → F} {c x : E} {r a A : ℝ}
    (hf : ∀ z ∈ Metric.closedBall c r, ContDiffAt ℝ 2 f z)
    (ha : ‖fderiv ℝ f c‖ ≤ a) (hA : ∀ z ∈ Metric.closedBall c r, ‖iteratedFDeriv ℝ 2 f z‖ ≤ A)
    (hx : x ∈ Metric.closedBall c r) :
    ‖f x - f c‖ ≤ (a + A * r) * r := by
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self (dist_nonneg.trans hx)
  have hB : 0 ≤ a + A * r :=
    (norm_nonneg _).trans (norm_fderiv_le_of_norm_iteratedFDeriv_two_le hf ha hA hc)
  have hmv := (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hf z hz).differentiableAt two_ne_zero)
    (fun z hz ↦ norm_fderiv_le_of_norm_iteratedFDeriv_two_le hf ha hA hz) hc hx
  exact hmv.trans (by gcongr; exact mem_closedBall_iff_norm.1 hx)

/-- **A bound on the derivative on a ball from one on the third derivative.** Let `f` be `C³` at
each point of the closed ball of radius `r` about `c`, with `‖Df(c)‖ ≤ a`, `‖D²f(c)‖ ≤ b` and
`‖D³f‖ ≤ A` on the ball. Then `‖Df(x)‖ ≤ a + (b + A r) r` for every `x` in the ball. -/
theorem norm_fderiv_le_of_norm_iteratedFDeriv_three_le {f : E → F} {c x : E} {r a b A : ℝ}
    (hf : ∀ z ∈ Metric.closedBall c r, ContDiffAt ℝ 3 f z) (ha : ‖fderiv ℝ f c‖ ≤ a)
    (hb : ‖iteratedFDeriv ℝ 2 f c‖ ≤ b)
    (hA : ∀ z ∈ Metric.closedBall c r, ‖iteratedFDeriv ℝ 3 f z‖ ≤ A)
    (hx : x ∈ Metric.closedBall c r) :
    ‖fderiv ℝ f x‖ ≤ a + (b + A * r) * r :=
  norm_fderiv_le_of_norm_iteratedFDeriv_two_le (fun z hz ↦ (hf z hz).of_le (by norm_num)) ha
    (fun _ hz ↦ norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_succ_le (k := 2) hf hb hA hz) hx

/-- **A bound on the variation of a map on a ball from one on its third derivative.** Let `f` be
`C³` at each point of the closed ball of radius `r` about `c`, with `‖Df(c)‖ ≤ a`,
`‖D²f(c)‖ ≤ b` and `‖D³f‖ ≤ A` on the ball. Then `‖f x - f c‖ ≤ (a + (b + A r) r) r` for every
`x` in the ball. -/
theorem norm_sub_le_of_norm_iteratedFDeriv_three_le {f : E → F} {c x : E} {r a b A : ℝ}
    (hf : ∀ z ∈ Metric.closedBall c r, ContDiffAt ℝ 3 f z) (ha : ‖fderiv ℝ f c‖ ≤ a)
    (hb : ‖iteratedFDeriv ℝ 2 f c‖ ≤ b)
    (hA : ∀ z ∈ Metric.closedBall c r, ‖iteratedFDeriv ℝ 3 f z‖ ≤ A)
    (hx : x ∈ Metric.closedBall c r) :
    ‖f x - f c‖ ≤ (a + (b + A * r) * r) * r :=
  norm_sub_le_of_norm_iteratedFDeriv_two_le (fun z hz ↦ (hf z hz).of_le (by norm_num)) ha
    (fun _ hz ↦ norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_succ_le (k := 2) hf hb hA hz) hx

/-- **The error of a model at scale `r`.** Let `0 < r ≤ 1`, `0 ≤ C`, `0 ≤ κ` and `‖z‖ ≤ r`, and
let `f` be `C²` at `z` with `‖f z‖ ≤ C * (κ * ‖z‖ + ‖z‖ ^ 3)`, `‖df z‖ ≤ C * (κ + ‖z‖ ^ 2)` and
`‖d²f z‖ ≤ C * (κ + ‖z‖)`. Then for every `c` and `i ≤ 2`, the `i`-th derivative of `f - c` at
`z` has norm at most `(C + 1) * (r + κ / r + ‖c‖ / r ^ 2) * r ^ (2 - i)`. -/
theorem norm_iteratedFDeriv_sub_const_le_mul_pow {f : E → F} {z : E} {r C κ : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hz : ‖z‖ ≤ r) (hf : ContDiffAt ℝ 2 f z)
    (h0 : ‖f z‖ ≤ C * (κ * ‖z‖ + ‖z‖ ^ 3))
    (h1 : ‖fderiv ℝ f z‖ ≤ C * (κ + ‖z‖ ^ 2)) (h2 : ‖iteratedFDeriv ℝ 2 f z‖ ≤ C * (κ + ‖z‖))
    (c : F) {i : ℕ} (hi : i ≤ 2) :
    ‖iteratedFDeriv ℝ i (fun w ↦ f w - c) z‖ ≤
      (C + 1) * (r + κ / r + ‖c‖ / r ^ 2) * r ^ (2 - i) := by
  have hκr : κ ≤ κ / r := le_div_self hκ hr hr1
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
  interval_cases i
  · have hA : (C + 1) * (r + κ / r + ‖c‖ / r ^ 2) * r ^ (2 - 0) =
        (C + 1) * (r ^ 3 + κ * r + ‖c‖) := by
      field_simp
    rw [norm_iteratedFDeriv_zero, hA]
    have hE : ‖f z‖ ≤ C * (κ * r + r ^ 3) := h0.trans (by gcongr ?_ * (κ * ?_ + ?_ ^ 3))
    calc ‖f z - c‖ ≤ ‖f z‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ _ := by nlinarith [mul_nonneg hC hc0, pow_nonneg hr.le 3, mul_nonneg hκ hr.le,
          mul_nonneg hC (mul_nonneg hκ hr.le)]
  · have hA : (C + 1) * (r + κ / r + ‖c‖ / r ^ 2) * r ^ (2 - 1) =
        (C + 1) * (r ^ 2 + κ + ‖c‖ / r) := by
      simp only [Nat.add_one_sub_one, pow_one]; field_simp
    rw [norm_iteratedFDeriv_one, fderiv_sub_const, hA]
    have hE : ‖fderiv ℝ f z‖ ≤ C * (κ + r ^ 2) := h1.trans (by gcongr ?_ * (κ + ?_ ^ 2))
    have : 0 ≤ ‖c‖ / r := by positivity
    nlinarith [mul_nonneg hC (pow_nonneg hr.le 2), mul_nonneg hC this]
  · rw [fun_iteratedFDeriv_sub_apply hf contDiffAt_const,
      iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, sub_zero]
    have hE : ‖iteratedFDeriv ℝ 2 f z‖ ≤ C * (κ / r + r) := h2.trans (by gcongr ?_ * (?_ + ?_))
    have : 0 ≤ ‖c‖ / r ^ 2 := by positivity
    simp only [Nat.sub_self, pow_zero, mul_one]
    nlinarith [mul_nonneg hC this, div_nonneg hκ hr.le]

open Metric Set in
/-- If `g` is differentiable with `‖Dg‖ ≤ M` at the points `(t, y)`, `y ∈ closedBall 0 r'`,
then `‖g (t, x) - g (t, 0)‖ ≤ M ‖x‖` for `x ∈ closedBall 0 r'`. -/
theorem norm_sub_apply_zero_le_of_norm_fderiv_le {g : ℝ × E → F} {t r' M : ℝ}
    (hg : ∀ y ∈ closedBall (0 : E) r', DifferentiableAt ℝ g (t, y))
    (hM : ∀ y ∈ closedBall (0 : E) r', ‖fderiv ℝ g (t, y)‖ ≤ M) {x : E}
    (hx : x ∈ closedBall (0 : E) r') : ‖g (t, x) - g (t, 0)‖ ≤ M * ‖x‖ := by
  have h0 : (0 : E) ∈ closedBall (0 : E) r' :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 hx))
  have hd : ∀ y ∈ closedBall (0 : E) r', HasFDerivAt (fun y ↦ g (t, y))
      (fderiv ℝ g (t, y) ∘L ContinuousLinearMap.inr ℝ ℝ E) y := fun y hy ↦
    (hg y hy).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  have := (convex_closedBall (0 : E) r').norm_image_sub_le_of_norm_hasFDerivWithin_le (C := M)
    (fun y hy ↦ (hd y hy).hasFDerivWithinAt) (fun y hy ↦ ?_) h0 hx
  · simpa using this
  · exact (ContinuousLinearMap.opNorm_comp_inr_le _).trans (by simpa using hM y hy)

/-- A map on a product of period `c` in the first coordinate has a Fréchet derivative of period
`c` in it. This is `Function.Periodic.fderiv` for the period `(c, 0)`. -/
theorem fderiv_add_fst_of_periodic_fst {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : E × F → G} {c : E}
    (hf : ∀ x y, f (x + c, y) = f (x, y)) (x : E) (y : F) :
    fderiv 𝕜 f (x + c, y) = fderiv 𝕜 f (x, y) := by
  have hp : Function.Periodic f (c, 0) := fun ⟨p, q⟩ ↦ by simpa using hf p q
  simpa using hp.fderiv (x, y)

open Metric Set in
/-- A map that is `C¹` on `univ ×ˢ ball 0 r ⊆ ℝ × E` and periodic in its first variable, with a
nonzero period, has, for `r' < r`, a constant `M` that bounds its derivative on
`univ ×ˢ closedBall 0 r'` and with `‖g (t, x) - g (t, 0)‖ ≤ M ‖x‖` there. -/
theorem exists_norm_fderiv_le_and_norm_sub_apply_zero_le [ProperSpace E] {g : ℝ × E → F}
    {r r' c : ℝ} (hr' : r' < r) (hc : c ≠ 0) (hg : ContDiffOn ℝ 1 g (univ ×ˢ ball 0 r))
    (hper : ∀ t x, g (t + c, x) = g (t, x)) :
    ∃ M, 0 ≤ M ∧ ∀ t, ∀ x ∈ closedBall (0 : E) r',
      ‖fderiv ℝ g (t, x)‖ ≤ M ∧ ‖g (t, x) - g (t, 0)‖ ≤ M * ‖x‖ := by
  have hU : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : E) r) := isOpen_univ.prod isOpen_ball
  obtain ⟨M, hM0, hM⟩ :=
    (isCompact_closedBall (0 : E) r').exists_forall_norm_le_of_continuousOn_of_periodic
      hc ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono
        (prod_mono subset_rfl (closedBall_subset_ball hr')))
      (fderiv_add_fst_of_periodic_fst hper)
  refine ⟨M, hM0, fun t x hx ↦ ⟨hM t x hx,
    norm_sub_apply_zero_le_of_norm_fderiv_le (fun y hy ↦ ?_) (hM t) hx⟩⟩
  exact (hg.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds ⟨mem_univ _, closedBall_subset_ball hr' hy⟩)

open Metric Set in
/-- A map that is `C²` on `univ ×ˢ ball 0 r ⊆ ℝ × E` and periodic in its first variable, with a
nonzero period, has, for `r' < r`, a constant `M` that bounds its first and second derivatives on
`univ ×ˢ closedBall 0 r'`. -/
theorem exists_norm_fderiv_le_and_norm_fderiv_fderiv_le [ProperSpace E] {g : ℝ × E → F}
    {r r' c : ℝ} (hr' : r' < r) (hc : c ≠ 0) (hg : ContDiffOn ℝ 2 g (univ ×ˢ ball 0 r))
    (hper : ∀ t x, g (t + c, x) = g (t, x)) :
    ∃ M, 0 ≤ M ∧ ∀ t, ∀ x ∈ closedBall (0 : E) r',
      ‖fderiv ℝ g (t, x)‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ g) (t, x)‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_fderiv_le_and_norm_sub_apply_zero_le hr' hc
    (hg.of_le (by norm_num)) hper
  obtain ⟨M', hM'0, hM'⟩ := exists_norm_fderiv_le_and_norm_sub_apply_zero_le hr' hc
    (hg.fderiv_of_isOpen (m := 1) (isOpen_univ.prod isOpen_ball) (by norm_num))
    (fderiv_add_fst_of_periodic_fst hper)
  exact ⟨M + M', by positivity, fun t x hx ↦
    ⟨(hM t x hx).1.trans (by linarith), (hM' t x hx).1.trans (by linarith)⟩⟩

end SymplecticGeometry

end
