/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import SymplecticGeometry.Dynamics.Flow.BoxSemiflow
public import TauCeti.Dynamics.Flow.Stable
import Mathlib.LinearAlgebra.Projection
import SymplecticGeometry.Dynamics.Flow.Reverse
import SymplecticGeometry.Dynamics.Flow.Tube

/-!
# A flow near a fixed point, read through a partial homeomorphism

Let `φ` be a flow on a topological space `M` fixing a point `c`, and `q` a partial homeomorphism
from `M` to a real normed space, with `c` in its source and `q c = 0`. For a real `t`, the
time-`t` map of `φ` read through `q` is `q ∘ φ t ∘ q.symm`. This file collects facts about these
maps near `0` that use only the continuity of `φ` and its group law. Over a compact set of times,
the orbits of the points near `c` stay near `c` (`Flow.eventually_forall_apply_mem_of_isCompact`),
which is what makes the time maps defined and well behaved near `0`. A first lemma, which needs
no fixed point, reads `φ T` from one partial homeomorphism to another at a point of an orbit
that runs from the target of the first to the target of the second. Others say that the
time-zero map read through a partial homeomorphism agrees with the identity near each point of its
target, and so has the identity as derivative there.

* Let `A` be a set such that for `z` near `0` the forward orbit of `q.symm z` stays in
  `q.symm '' closedBall 0 r` exactly when `z ∈ A`, as for the range of a projection in a box
  chart. Then the time maps keep `A` near `0`, uniformly over a compact set of times: the
  orbit of the image of `z` is that of `q.symm z` shifted in time by `t`, and the piece of orbit
  between times `0` and `t` stays near `c`. Applied to the reversed flow `Flow.reverse`, this
  gives the same for a set `B` described by backward orbits, as the kernel of that projection.
* Let `Eₛ` and `Eᵤ` be complementary subspaces of a finite-dimensional target of `q` that the
  time maps, `|t| ≤ 1`, keep near `0`. Then `φ`, read on the product `Eₛ × Eᵤ` through the
  splitting `Submodule.prodEquivOfIsTopCompl`, gives a map `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` that
  satisfies on every small box `closedBall 0 r ×ˢ closedBall 0 r` the hypotheses on the flow of the
  continuous-time λ-lemmas `SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
  `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`
  (`SymplecticGeometry.Dynamics.LambdaLemma.Flow`): `Φ 0` is the identity there, and `Φ` is a
  semiflow on the box, continuous in time and point together for `|t| ≤ 1`. Its time-`s` maps,
  `|s| ≤ 1`, also keep both axes: this gives the axis fields `fst_apply_zero_left` and
  `snd_apply_zero_right` of the `SymplecticGeometry.BoxEstimates` that those theorems take for
  `Φ s`, `0 < s ≤ 1`, and for the `Prod.swap` conjugate of `Φ (-s)`.

  The point `Φ t x` is the decomposition of `q (φ t (q.symm (x.1 + x.2)))` when `φ t` keeps
  `q.symm (x.1 + x.2)` in the source of `q`, and a chosen point outside every small box otherwise,
  unless `Eₛ × Eᵤ` is zero, where every point is `0`.
  The value of `q` outside its source means nothing, and could lie in the box: with this cut-off,
  `Φ b x` lies in the box only when `φ b` keeps `q.symm (x.1 + x.2)` in the source of `q`, and the
  group law of `φ` gives `Φ (a + b) x = Φ a (Φ b x)` for all real `a` and `b`. For the same
  reason, at every real time `t` at which `Φ t x` lies in the box, the orbit of
  `q.symm (x.1 + x.2)` is at time `t` in the source of `q`, and `Φ t x` is the decomposition of
  its image under `q`. The theorem keeps this membership in its conclusion, since the equation
  read through `q` alone says nothing about the orbit on `M`.

The main example is the negative gradient flow of a function in the box chart at a critical point
(`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeOne` and
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Flow`).

## Main results

* `Flow.mem_source_and_continuousAt_comp_comp_symm`: for two partial homeomorphisms `q`, `q'`
  and a time `T` at which the orbit of `q.symm z` reaches `q'.symm z'`, the transition
  `q' ∘ φ T ∘ q.symm` is defined and continuous at `z`, and sends it to `z'`.
* `Flow.comp_zero_comp_symm_eventuallyEq_id`: the time-zero map read through a partial
  homeomorphism `q` agrees with the identity near every point of the target of `q`;
  `Flow.comp_zero_comp_symm_eventuallyEq_id_of_target_mem_nhds` says the same for a partial
  equivalence, such as an extended chart, at a point of which its target is a neighbourhood.
* `Flow.fderiv_comp_zero_comp_symm`: the time-zero map read through a partial homeomorphism `q`
  has the identity as derivative at every point of the target of `q`;
  `Flow.fderiv_comp_zero_comp_symm_of_target_mem_nhds` says the same for a partial equivalence,
  such as an extended chart, at a point of which its target is a neighbourhood.
* `Flow.eventually_forall_apply_symm_mem_of_isCompact`: over a compact set of times, the orbits
  of the points `q.symm z`, `z` near `q c`, stay in a given neighbourhood of the fixed point `c`.
* `Flow.eventually_forall_comp_comp_symm_mem`: the time maps of a flow fixing `c` keep, near `0`,
  the set of points whose forward orbit stays near `c`, uniformly over a compact set of times.
* `Flow.eventually_forall_comp_comp_symm_mem_of_nonpos`: the same for the set of points whose
  backward orbit stays near `c`.
* `Flow.eventually_atBot_mem_source_norm_lt_of_mem_unstableSet`: the backward orbit of a point
  of the unstable set of `p` lies, from some time on, in any ball of a chart centred at `p`.
* `Flow.exists_prod_comp_comp_symm_of_isCompl`: a flow fixing `c`, read through `q` on
  `Eₛ × Eᵤ`, is on every small box the identity at time `0` with the group law across signs,
  continuous in time and point together for `|t| ≤ 1`; its time-`s` maps, `|s| ≤ 1`, keep both
  axes, and it is the flow read on `Eₛ × Eᵤ` at every time at which it stays in the box.
  This is the structure `Flow.IsBoxRead`, which extends `SymplecticGeometry.IsBoxLocalFlow`.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Metric Set Topology

namespace Flow

section Transition

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]

/-- **The transition between two partial homeomorphisms along a flow.** Let `φ` be a flow on
`M`, `q`, `q'` partial homeomorphisms from `M` to `E`, `z` a point of the target of `q` and `z'`
one of the target of `q'`, and `T` a time with `φ T (q.symm z) = q'.symm z'`. Then
`φ T (q.symm z)` lies in the source of `q'`, the maps `φ T ∘ q.symm` and `q' ∘ φ T ∘ q.symm` are
continuous at `z`, and the transition `q' ∘ φ T ∘ q.symm` sends `z` to `z'`. -/
theorem mem_source_and_continuousAt_comp_comp_symm (φ : Flow ℝ M)
    {q q' : OpenPartialHomeomorph M E} {z z' : E} (hzt : z ∈ q.target) (hz't : z' ∈ q'.target)
    {T : ℝ} (hT : φ T (q.symm z) = q'.symm z') :
    φ T (q.symm z) ∈ q'.source ∧ ContinuousAt (φ T ∘ q.symm) z ∧
      ContinuousAt (q' ∘ φ T ∘ q.symm) z ∧ (q' ∘ φ T ∘ q.symm) z = z' := by
  have hTa : φ T (q.symm z) ∈ q'.source := hT ▸ q'.map_target hz't
  have hc : ContinuousAt (φ T ∘ q.symm) z :=
    (φ.continuous_toFun T).continuousAt.comp (q.continuousAt_symm hzt)
  exact ⟨hTa, hc, (q'.continuousAt hTa).comp (f := φ T ∘ q.symm) hc, by
    rw [comp_apply, comp_apply, hT, q'.right_inv hz't]⟩

/-- The time-zero map of a flow `φ`, read through a partial equivalence `q`, agrees with the
identity near every point `p` such that the target of `q` is a neighbourhood of `p`, since `φ 0`
is the identity and `q ∘ q.symm` is the identity on the target. -/
theorem comp_zero_comp_symm_eventuallyEq_id_of_target_mem_nhds (φ : Flow ℝ M)
    {q : PartialEquiv M E} {p : E} (hp : q.target ∈ 𝓝 p) :
    q ∘ φ 0 ∘ q.symm =ᶠ[𝓝 p] id := by
  filter_upwards [hp] with z hz
  simp [q.right_inv hz]

/-- The time-zero map of a flow `φ`, read through a partial homeomorphism `q`, agrees with the
identity near every point of the target of `q`. -/
theorem comp_zero_comp_symm_eventuallyEq_id (φ : Flow ℝ M) {q : OpenPartialHomeomorph M E}
    {p : E} (hp : p ∈ q.target) : q ∘ φ 0 ∘ q.symm =ᶠ[𝓝 p] id :=
  φ.comp_zero_comp_symm_eventuallyEq_id_of_target_mem_nhds (q := q.toPartialEquiv)
    (q.open_target.mem_nhds hp)

end Transition

section Derivative

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time-zero map of a flow `φ`, read through a partial equivalence `q`, has the identity
as derivative at every point `p` such that the target of `q` is a neighbourhood of `p`. -/
theorem fderiv_comp_zero_comp_symm_of_target_mem_nhds (φ : Flow ℝ M) {q : PartialEquiv M E}
    {p : E} (hp : q.target ∈ 𝓝 p) :
    fderiv ℝ (q ∘ φ 0 ∘ q.symm) p = ContinuousLinearMap.id ℝ E :=
  (φ.comp_zero_comp_symm_eventuallyEq_id_of_target_mem_nhds hp).fderiv_eq.trans fderiv_id

/-- The time-zero map of a flow `φ`, read through a partial homeomorphism `q`, has the identity
as derivative at every point of the target of `q`. -/
theorem fderiv_comp_zero_comp_symm (φ : Flow ℝ M) {q : OpenPartialHomeomorph M E} {p : E}
    (hp : p ∈ q.target) : fderiv ℝ (q ∘ φ 0 ∘ q.symm) p = ContinuousLinearMap.id ℝ E :=
  φ.fderiv_comp_zero_comp_symm_of_target_mem_nhds (q := q.toPartialEquiv)
    (q.open_target.mem_nhds hp)

end Derivative

section Box

variable {E : Type*} [NormedAddCommGroup E] {M : Type*} [TopologicalSpace M]

/-- **The orbits of the points read near a fixed point stay near it over a compact set of
times.** Let `φ` be a flow on `M` fixing `c`, and `q` a partial homeomorphism with `c` in its
source. For a compact set `K` of times and a neighbourhood `S` of `c`, the orbit of `q.symm z`
lies in `S` at every time of `K`, for every `z` close enough to `q c`. -/
theorem eventually_forall_apply_symm_mem_of_isCompact {F : Type*} [TopologicalSpace F]
    (φ : Flow ℝ M) {c : M} (hφc : ∀ t, φ t c = c) {q : OpenPartialHomeomorph M F}
    (hcq : c ∈ q.source) {K : Set ℝ} (hK : IsCompact K) {S : Set M} (hS : S ∈ 𝓝 c) :
    ∀ᶠ z in 𝓝 (q c), ∀ t ∈ K, φ t (q.symm z) ∈ S :=
  (q.tendsto_symm hcq).eventually <|
    φ.eventually_forall_apply_mem_of_isCompact hK fun t _ ↦ by rwa [hφc]

/-- **The time maps of a flow keep the points whose forward orbit stays near a fixed point,
uniformly over a compact set of times.** Let `φ` be a flow on `M` fixing `c`, `q` a partial
homeomorphism with `c` in its source and `q c = 0`, and let `0 < ρ` and `0 < r` be such that for
every `z` with `‖z‖ ≤ ρ`, the forward orbit of `q.symm z` stays in `q.symm '' closedBall 0 r`
exactly when `z ∈ A`. Then for every compact set `K` of times, the time-`t` map of `φ` read
through `q` maps the points of `A` near `0` into `A`, for every `t ∈ K` at once. -/
theorem eventually_forall_comp_comp_symm_mem (φ : Flow ℝ M)
    {c : M} (hφc : ∀ s, φ s c = c) {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source)
    (hqc : q c = 0) {A : Set E} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hA : ∀ z ∈ closedBall (0 : E) ρ,
      (∀ t, 0 ≤ t → φ t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ z ∈ A)
    {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ z in 𝓝 0, ∀ t ∈ K, z ∈ A → (q ∘ φ t ∘ q.symm) z ∈ A := by
  set S := q.symm '' closedBall 0 r
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hS : S ∈ 𝓝 c := by
    filter_upwards [q.open_source.mem_nhds hcq,
      (q.continuousAt hcq).preimage_mem_nhds (by rw [hqc]; exact closedBall_mem_nhds (0 : E) hr)]
      with y hy hy'
    exact ⟨q y, hy', q.left_inv hy⟩
  -- The times between `0` and a time of `K` lie in `[-R, R]`.
  have hKR {t : ℝ} (ht : t ∈ K) : uIcc 0 t ⊆ Icc (-R) R := by
    have := abs_le.1 (Real.norm_eq_abs t ▸ mem_closedBall_zero_iff.1 (hR ht))
    exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ this
  -- Over `[-R, R]`, the orbits of the points near `c` stay in `S`.
  have htube : ∀ᶠ z in 𝓝 (0 : E), ∀ u ∈ Icc (-R) R, φ u (q.symm z) ∈ S :=
    hqc ▸ φ.eventually_forall_apply_symm_mem_of_isCompact hφc hcq isCompact_Icc hS
  -- Over `K`, they stay in the source of `q`, and `q` maps them into the ball of radius `ρ`.
  have hsrc : ∀ᶠ z in 𝓝 (0 : E), ∀ t ∈ K,
      φ t (q.symm z) ∈ q.source ∩ q ⁻¹' closedBall 0 ρ :=
    hqc ▸ φ.eventually_forall_apply_symm_mem_of_isCompact hφc hcq hK <|
      inter_mem (q.open_source.mem_nhds hcq)
        ((q.continuousAt hcq).preimage_mem_nhds (by rw [hqc]; exact closedBall_mem_nhds 0 hρ))
  filter_upwards [htube, hsrc, closedBall_mem_nhds (0 : E) hρ] with z hzt hzs hzρ t ht hzA
  refine (hA _ (hzs t ht).2).1 fun s hs ↦ ?_
  -- The orbit of the image of `z` is the orbit of `q.symm z` shifted by `t`.
  rw [q.left_inv (hzs t ht).1, ← Flow.map_add]
  rcases le_total 0 (s + t) with h | h
  · exact (hA z hzρ).2 hzA _ h
  · exact hzt _ (hKR ht (mem_uIcc.2 (Or.inr ⟨by linarith, h⟩)))

/-- **The time maps of a flow keep the points whose backward orbit stays near a fixed point,
uniformly over a compact set of times.** Let `φ` be a flow on `M` fixing `c`, `q` a partial
homeomorphism with `c` in its source and `q c = 0`, and let `0 < ρ` and `0 < r` be such that for
every `z` with `‖z‖ ≤ ρ`, the backward orbit of `q.symm z` stays in `q.symm '' closedBall 0 r`
exactly when `z ∈ B`. Then for every compact set `K` of times, the time-`t` map of `φ` read
through `q` maps the points of `B` near `0` into `B`, for every `t ∈ K` at once. This is
`Flow.eventually_forall_comp_comp_symm_mem` for the reversed flow `φ.reverse`. -/
theorem eventually_forall_comp_comp_symm_mem_of_nonpos (φ : Flow ℝ M)
    {c : M} (hφc : ∀ s, φ s c = c) {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source)
    (hqc : q c = 0) {B : Set E} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hB : ∀ z ∈ closedBall (0 : E) ρ,
      (∀ t, t ≤ 0 → φ t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ z ∈ B)
    {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ z in 𝓝 0, ∀ t ∈ K, z ∈ B → (q ∘ φ t ∘ q.symm) z ∈ B := by
  have h := φ.reverse.eventually_forall_comp_comp_symm_mem (fun s ↦ by rw [reverse_apply, hφc])
    hcq hqc hρ hr (A := B)
      (fun z hz ↦ by rw [← hB z hz, forall_nonneg_reverse_apply_mem_iff]) hK.neg
  filter_upwards [h] with z hz t ht hzB
  simpa [reverse_apply] using hz (-t) (by simpa using ht) hzB

/-- **The backward orbit of a point of an unstable set enters every chart ball around its
limit.** Let `z` lie in the unstable set of `p` for a flow `φ`, and `q` a partial homeomorphism
with `p` in its source and `q p = 0`. For `ρ > 0` and all sufficiently negative times `u`, the
image of `z` at time `u` lies in the source of `q` and is sent by `q` into the open ball of
radius `ρ`. -/
theorem eventually_atBot_mem_source_norm_lt_of_mem_unstableSet (φ : Flow ℝ M) {p z : M}
    (hz : z ∈ φ.unstableSet p) {q : OpenPartialHomeomorph M E} (hp : p ∈ q.source)
    (hp0 : q p = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ u in atBot, φ u z ∈ q.source ∧ ‖q (φ u z)‖ < ρ := by
  have hV : q.source ∩ q ⁻¹' ball 0 ρ ∈ 𝓝 p :=
    inter_mem (q.open_source.mem_nhds hp)
      ((q.continuousAt hp).preimage_mem_nhds (by rw [hp0]; exact ball_mem_nhds 0 hρ))
  exact ((mem_unstableSet.1 hz).eventually hV).mono fun u hu ↦ ⟨hu.1, mem_ball_zero_iff.1 hu.2⟩

end Box

section Splitting

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [TopologicalSpace M]

/-- **A flow read on a box of a splitting of a chart.** Let `φ` be a flow on `M`, `q` a partial
homeomorphism from `M` to `V`, and `Eₛ`, `Eᵤ` subspaces of `V`. Then `φ.IsBoxRead q Φ r` says
that `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` is a flow on the box `closedBall 0 r ×ˢ closedBall 0 r` over
the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`) that is `φ` read through `q` there:
for `s ∈ [-1, 1]` and `x` in the box, `(Φ s x).1 + (Φ s x).2` is the image of `x.1 + x.2` under
the time-`s` map read through `q`; and for every real `t` and every `x` in the box with `Φ t x`
in the box, `φ t` keeps `q.symm (x.1 + x.2)` in the source of `q`, and `(Φ t x).1 + (Φ t x).2`
is the image of `x.1 + x.2` under the time-`t` map read through `q`. -/
structure IsBoxRead (φ : Flow ℝ M) (q : OpenPartialHomeomorph M V) {Eₛ Eᵤ : Submodule ℝ V}
    (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) : Prop extends SymplecticGeometry.IsBoxLocalFlow Φ r where
  /-- The time-`s` maps, `s ∈ [-1, 1]`, are those of the flow read through `q`. -/
  read_apply : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
    ((Φ s x).1 : V) + (Φ s x).2 = (q ∘ φ s ∘ q.symm) (x.1 + x.2)
  /-- At every time at which `Φ` keeps a point in the box, the flow stays in the source of `q`
  and `Φ` is the flow read through `q`. -/
  mem_source_and_read_apply : ∀ t : ℝ, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
    Φ t x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r →
    φ t (q.symm (x.1 + x.2)) ∈ q.source ∧
      ((Φ t x).1 : V) + (Φ t x).2 = (q ∘ φ t ∘ q.symm) (x.1 + x.2)

/-- **A flow read on a splitting of a chart.** Let `φ` be a flow
on `M` fixing `c`, `q` a partial homeomorphism from `M` to a finite-dimensional real normed space
`V` with `c` in its source and `q c = 0`, and `Eₛ`, `Eᵤ` complementary subspaces of `V` such that
near `0`, for every `t ∈ [-1, 1]`, the time-`t` map `q ∘ φ t ∘ q.symm` maps the points of `Eₛ`
into `Eₛ` and those of `Eᵤ` into `Eᵤ`. Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` that is `φ`
read through `q` on the box `closedBall 0 r ×ˢ closedBall 0 r` for every small enough `r > 0`
(`Flow.IsBoxRead`):
* `Φ 0` is the identity;
* `Φ (a + b) x = Φ a (Φ b x)` for all real `a`, `b` and every `x` with `Φ b x` in the box;
* `(t, x) ↦ Φ t x` is continuous on `[-1, 1]` times the box;
* for `s ∈ [-1, 1]`, `Φ s` maps the points of the box on the axis `Eᵤ` into `Eᵤ` and those on the
  axis `Eₛ` into `Eₛ`, and `(Φ s x).1 + (Φ s x).2` is the image of `x.1 + x.2` under the time-`s`
  map read through `q`;
* for every real `t` and every `x` in the box with `Φ t x` in the box, `φ t` keeps
  `q.symm (x.1 + x.2)` in the source of `q`, and `(Φ t x).1 + (Φ t x).2` is the image of
  `x.1 + x.2` under the time-`t` map read through `q`. -/
theorem exists_prod_comp_comp_symm_of_isCompl (φ : Flow ℝ M) {c : M}
    (hφc : ∀ s, φ s c = c) {q : OpenPartialHomeomorph M V} (hcq : c ∈ q.source) (hqc : q c = 0)
    {Eₛ Eᵤ : Submodule ℝ V} (hE : IsCompl Eₛ Eᵤ)
    (hs : ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc (-1 : ℝ) 1, z ∈ Eₛ → (q ∘ φ t ∘ q.symm) z ∈ Eₛ)
    (hu : ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc (-1 : ℝ) 1, z ∈ Eᵤ → (q ∘ φ t ∘ q.symm) z ∈ Eᵤ) :
    ∃ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ, ∀ᶠ r in 𝓝[>] 0, φ.IsBoxRead q Φ r := by
  classical
  -- The splitting of `V` into `Eₛ` and `Eᵤ`; in finite dimension the complements are topological.
  have hE' : Eₛ.IsTopCompl Eᵤ :=
    Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hE
      Eₛ.isClosed_of_finiteDimensional
  let j : (Eₛ × Eᵤ) ≃L[ℝ] V := Submodule.prodEquivOfIsTopCompl Eₛ Eᵤ hE'
  have hj (p : Eₛ × Eᵤ) : j p = (p.1 : V) + p.2 := Submodule.prodEquivOfIsTopCompl_apply hE' p
  have hcs : q.symm 0 = c := by rw [← hqc, q.left_inv hcq]
  -- A point outside every small box, unless `Eₛ × Eᵤ` is zero.
  obtain ⟨J, hJ⟩ : ∃ J : Eₛ × Eᵤ, J ≠ 0 ∨ Subsingleton (Eₛ × Eᵤ) := by
    rcases subsingleton_or_nontrivial (Eₛ × Eᵤ) with h | h
    · exact ⟨0, Or.inr h⟩
    · obtain ⟨J, hJ⟩ := exists_ne (0 : Eₛ × Eᵤ)
      exact ⟨J, Or.inl hJ⟩
  -- The flow read on `Eₛ × Eᵤ`, cut off where it leaves the source of `q`.
  let Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ := fun t x ↦
    if φ t (q.symm (j x)) ∈ q.source then j.symm (q (φ t (q.symm (j x)))) else J
  have hΦdef (t : ℝ) (x : Eₛ × Eᵤ) : Φ t x =
      if φ t (q.symm (j x)) ∈ q.source then j.symm (q (φ t (q.symm (j x)))) else J := rfl
  have hΦ {t : ℝ} {x : Eₛ × Eᵤ} (h : φ t (q.symm (j x)) ∈ q.source) :
      Φ t x = j.symm (q (φ t (q.symm (j x)))) := by
    simp only [hΦdef, h, ↓reduceIte]
  -- The group law, where `φ b` keeps `q.symm (j x)` in the source of `q`.
  have hadd {a b : ℝ} {x : Eₛ × Eᵤ} (h : φ b (q.symm (j x)) ∈ q.source) :
      Φ (a + b) x = Φ a (Φ b x) := by
    have : q.symm (j (Φ b x)) = φ b (q.symm (j x)) := by
      rw [hΦ h, j.apply_symm_apply, q.left_inv h]
    rw [hΦdef a, this, ← Flow.map_add, hΦdef]
  -- Near `0`, the points lie in the target of `q`, and over `[-1, 1]` their orbits stay in the
  -- source of `q` and the time maps keep `Eₛ` and `Eᵤ`.
  have hV : ∀ᶠ z in 𝓝 (0 : V), z ∈ q.target ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      φ t (q.symm z) ∈ q.source ∧ (z ∈ Eₛ → (q ∘ φ t ∘ q.symm) z ∈ Eₛ) ∧
        (z ∈ Eᵤ → (q ∘ φ t ∘ q.symm) z ∈ Eᵤ) := by
    have h0 : (0 : V) ∈ q.target := hqc ▸ q.map_source hcq
    filter_upwards [q.open_target.mem_nhds h0,
      hqc ▸ φ.eventually_forall_apply_symm_mem_of_isCompact hφc hcq isCompact_Icc
        (q.open_source.mem_nhds hcq),
      hs, hu] with z hzt hzs hzE hzE'
    exact ⟨hzt, fun t ht ↦ ⟨hzs t ht, hzE t ht, hzE' t ht⟩⟩
  have hU := (j.continuous.tendsto' 0 0 j.map_zero).eventually hV
  have hJr : ∀ᶠ r in 𝓝[>] (0 : ℝ), J ∈ closedBall (0 : Eₛ × Eᵤ) r → Subsingleton (Eₛ × Eᵤ) := by
    rcases hJ with hJ | hJ
    · filter_upwards [(eventually_lt_nhds (norm_pos_iff.2 hJ)).filter_mono nhdsWithin_le_nhds]
        with r hr hJr
      exact absurd (mem_closedBall_zero_iff.1 hJr) (not_le.2 hr)
    · exact .of_forall fun _ _ ↦ hJ
  refine ⟨Φ, ?_⟩
  filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds, hJr]
    with r hr hJr
  -- If `Φ b x` lies in the box, then `φ b` keeps `q.symm (j x)` in the source of `q`.
  have key {b : ℝ} {x : Eₛ × Eᵤ} (hb : Φ b x ∈ closedBall 0 r) :
      φ b (q.symm (j x)) ∈ q.source := by
    by_contra h
    simp only [hΦdef, h, ↓reduceIte] at hb
    have := hJr hb
    exact h (by rw [Subsingleton.elim x 0, j.map_zero, hcs, hφc]; exact hcq)
  have hax₁ {y : Eᵤ} (hy : y ∈ closedBall 0 r) : ((0 : Eₛ), y) ∈ closedBall (0 : Eₛ × Eᵤ) r := by
    simpa [mem_closedBall_zero_iff] using hy
  have hax₂ {x : Eₛ} (hx : x ∈ closedBall 0 r) : (x, (0 : Eᵤ)) ∈ closedBall (0 : Eₛ × Eᵤ) r := by
    simpa [mem_closedBall_zero_iff] using hx
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [closedBall_prod_same]
    intro x hx
    have h := (hr hx).1
    rw [hΦ (by rw [Flow.map_zero_apply]; exact q.map_target h), Flow.map_zero_apply,
      q.right_inv h, j.symm_apply_apply]
  · rw [closedBall_prod_same]
    exact fun a b x _ hb ↦ hadd (key hb)
  · -- On `[-1, 1]` times the box, `Φ` is `j.symm ∘ q ∘ φ t ∘ q.symm ∘ j`, with no cut-off.
    rw [closedBall_prod_same]
    have hφ : ContinuousOn (fun p : ℝ × (Eₛ × Eᵤ) ↦ φ p.1 (q.symm (j p.2)))
        (Icc (-1) 1 ×ˢ closedBall 0 r) :=
      φ.cont'.comp_continuousOn (continuousOn_fst.prodMk
        ((q.continuousOn_symm.comp j.continuous.continuousOn fun x hx ↦ (hr hx).1).comp
          continuousOn_snd mapsTo_snd_prod))
    exact (j.symm.continuous.comp_continuousOn (q.continuousOn.comp hφ
      fun p hp ↦ ((hr hp.2).2 p.1 hp.1).1)).congr fun p hp ↦ hΦ ((hr hp.2).2 p.1 hp.1).1
  · intro s hs y hy
    have h := (hr (hax₁ hy)).2 s hs
    rw [hΦ h.1, Submodule.coe_symm_prodEquivOfIsTopCompl,
      Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero]
    exact h.2.2 (by simp [hj])
  · intro s hs x hx
    have h := (hr (hax₂ hx)).2 s hs
    rw [hΦ h.1, Submodule.coe_symm_prodEquivOfIsTopCompl,
      Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero]
    exact h.2.1 (by simp [hj])
  · rw [closedBall_prod_same]
    intro s hs x hx
    rw [hΦ ((hr hx).2 s hs).1, ← hj, j.apply_symm_apply, ← hj x, comp_apply, comp_apply]
  · -- Where `Φ t x` lies in the box, there is no cut-off at time `t`.
    rw [closedBall_prod_same]
    intro t x _ hxt
    have h := key hxt
    rw [← hj x]
    refine ⟨h, ?_⟩
    rw [hΦ h, ← hj, j.apply_symm_apply, comp_apply, comp_apply]

end Splitting

end Flow

end
