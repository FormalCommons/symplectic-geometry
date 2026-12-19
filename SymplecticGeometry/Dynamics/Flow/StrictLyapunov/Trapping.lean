/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Monotone
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Breaking
import SymplecticGeometry.Dynamics.Flow.Tube
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Orbits that lose little height stay close to where they start

Let `φ` be a flow of `ℝ` on a topological space `M` and `f : M → ℝ` a continuous function that never
increases along the orbits of `φ`. This file shows that an orbit starting near a point `m` cannot
travel far from `m` without a definite change of `f`.

* **Near a point that `φ` moves**, along whose orbit `f` decreases strictly, an orbit starting close
  to `m` and losing height at most `ε` stays in a prescribed neighbourhood of `m`
  (`Flow.exists_mem_nhds_forall_apply_mem_of_sub_le`): every orbit starting close to `m` loses
  height more than `ε` within a short time, during which it stays close to `m`.
* **Near an isolated rest point** `q`, on a compact Hausdorff space and for `f` decreasing strictly
  along the orbit of each point that `φ` moves, an orbit starting close to `q` stays in a prescribed
  neighbourhood of `q` as long as it remains at or above the level of `q`
  (`Flow.exists_mem_nhds_forall_apply_mem_of_le`), and, backwards in time, as long as it remains at
  or below that level (`Flow.exists_mem_nhds_forall_apply_neg_mem_of_le`). Indeed, take a closed
  neighbourhood `K` of `q` with no other rest point. The backward orbit of a point outside the
  interior of `K`, at or above the level of `q`, leaves `K`: otherwise it would converge to `q` in
  backward time, so that `f` would be below `f q` at that point, or the point would be `q`
  (`Flow.eq_of_forall_apply_neg_mem_of_le`). By compactness it leaves `K` within a time `T` that
  does not depend on the point (Tau Ceti's `Flow.exists_forall_exists_mem_Ioo_apply_mem`, for the
  reversed flow). An orbit that
  starts so close to `q` that it stays in the interior of `K` up to time `T`, and that later leaves
  that interior for the first time, would then have left `K` earlier.

These are the local estimates behind the continuity of the points of broken trajectories on the
levels of `f`, in `SymplecticGeometry/Dynamics/Flow/BrokenTrajectory/Level.lean`. They are the
statements of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_mem_nhds_forall_flow_mem_of_sub_le`,
`TauCeti.IsAdaptedPseudoGradient.exists_mem_nhds_forall_flow_mem_of_le` and
`TauCeti.IsAdaptedPseudoGradient.exists_mem_nhds_forall_flow_neg_mem_of_le`
(`TauCeti/Geometry/Manifold/Morse/PseudoGradient/Trapping.lean`) for the flow of a pseudo-gradient
adapted to a Morse function, extended to any flow with a strict Lyapunov function. The first proof
adapts Tau Ceti's; Tau Ceti proves the other two in a Morse chart in which the field is linear,
while here they follow from the isolation of the rest point alone, by the compactness argument
above.

## Main results

* `Flow.exists_mem_nhds_forall_apply_mem_of_sub_le`: near a point that the flow moves, an orbit
  losing little height stays close.
* `Flow.eq_of_forall_apply_neg_mem_of_le`: a point at or above the level of an isolated rest point
  whose backward orbit stays near it is that rest point.
* `Flow.exists_mem_nhds_forall_apply_mem_of_le`: near an isolated rest point, an orbit staying at
  or above its level stays close.
* `Flow.exists_mem_nhds_forall_apply_neg_mem_of_le`: the same backwards in time, at or below the
  level.
* `Flow.exists_mem_nhds_forall_apply_mem_of_apply_mem`: near an isolated rest point, a piece of
  orbit that starts and ends close stays close.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Section 2.1 and
  Chapter 3.
-/

public section

open Filter Set Topology

namespace Flow

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ}

/-- **Near a point that the flow moves, an orbit losing little height stays close.** Let `f` be
continuous and antitone along the orbits, and strictly decreasing along the orbit of `m`. For a
neighbourhood `U` of `m` there are a neighbourhood `V` of `m` and `ε > 0` such that the orbit of
every point `y` of `V` lies in `U` at every time `t ≥ 0` at which it has lost height at most
`ε`. -/
theorem exists_mem_nhds_forall_apply_mem_of_sub_le (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y)) {m : M} (hm : StrictAnti fun t ↦ f (φ t m))
    {U : Set M} (hU : U ∈ 𝓝 m) :
    ∃ V ∈ 𝓝 m, ∃ ε > 0, ∀ y ∈ V, ∀ t, 0 ≤ t → f y - f (φ t y) ≤ ε → φ t y ∈ U := by
  -- For short times the orbits of the points close to `m` stay in `U`.
  have hcont : Continuous fun p : ℝ × M ↦ φ p.1 p.2 := φ.continuous continuous_fst continuous_snd
  have hev : {p : ℝ × M | φ p.1 p.2 ∈ U} ∈ 𝓝 ((0 : ℝ), m) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa only [map_zero_apply] using hU)
  rw [nhds_prod_eq] at hev
  obtain ⟨S, hS, V₁, hV₁, hSV⟩ := mem_prod_iff.1 hev
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 hS
  -- Within the time `δ / 2` the orbit of `m`, and so those of the points close to it, lose height.
  set T := δ / 2 with hTδ
  have hT : 0 < T := half_pos hδ
  have hgap : 0 < f m - f (φ T m) := by
    have := hm hT
    simp only [map_zero_apply] at this
    linarith
  set ε := (f m - f (φ T m)) / 2 with hεdef
  have hg : Continuous fun y ↦ f y - f (φ T y) :=
    hf.sub (hf.comp (φ.continuous continuous_const continuous_id))
  have hV₂ : {y | ε < f y - f (φ T y)} ∈ 𝓝 m :=
    (isOpen_lt continuous_const hg).mem_nhds (show ε < f m - f (φ T m) by linarith)
  refine ⟨V₁ ∩ _, inter_mem hV₁ hV₂, ε, half_pos hgap, fun y hy t ht hle ↦ ?_⟩
  have htT : t < T := by
    by_contra! h
    have h₁ := hanti y h
    have h₂ : ε < f y - f (φ T y) := hy.2
    simp only at h₁
    linarith
  refine hSV (mk_mem_prod (hδS ?_) hy.1)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht]
  linarith

variable [CompactSpace M] [T2Space M] (hf : Continuous f)
  (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
include hf hstrict

/-- **A point whose backward orbit stays near an isolated rest point, at or above its level, is
that rest point.** Let `f` be continuous and strictly decreasing along the orbit of each point that
`φ` moves, on a compact Hausdorff space, and let `K` be a closed set with no rest point but `q`.
If `f q ≤ f u` and `φ (-t) u ∈ K` for every `t > 0`, then `u = q`: otherwise the backward orbit of
`u` would converge to `q`, and `f` would be strictly below `f q` at `u`. -/
theorem eq_of_forall_apply_neg_mem_of_le {q u : M} {K : Set M} (hK : IsClosed K)
    (hKq : ∀ y ∈ K, (∀ t, φ t y = y) → y = q) (hu : ∀ t, 0 < t → φ (-t) u ∈ K)
    (hfu : f q ≤ f u) : u = q := by
  have hanti := fun y ↦ antitone_apply_of_strictAnti (hstrict y)
  by_cases hfix : ∀ t, φ t u = u
  · exact hKq u (hfix (-1) ▸ hu 1 one_pos) hfix
  push Not at hfix
  -- The backward orbit of `φ (-1) u` stays in `K`, so it converges to `q`.
  obtain ⟨p, rfl, hp⟩ := exists_mem_unstableSet_of_forall_mem_of_antitone hf
    (hanti (φ (-1) u))
    (fun y hy t ↦ apply_eq_self_of_forall_apply_eq_of_strictAnti (hstrict y) hy t) hK
    (finite_singleton q) hKq (w := φ (-1) u) fun t ht ↦ by
      rw [← map_add]
      simpa only [neg_neg] using hu (-(t + -1)) (by linarith)
  have h₁ := hstrict u hfix (show (-1 : ℝ) < 0 by norm_num)
  have h₂ := le_of_mem_unstableSet_of_antitone hp hf.continuousAt (hanti _)
  simp only [map_zero_apply] at h₁
  exact absurd (h₁.trans_le h₂) hfu.not_gt

/-- **Near an isolated rest point, an orbit staying at or above its level stays close.** Let `f` be
continuous and strictly decreasing along the orbit of each point that `φ` moves, on a compact
Hausdorff space, and let `q` be a rest point with no other rest point nearby. For a neighbourhood
`U` of `q` there is a neighbourhood `V` of `q` such that the orbit of every point `y` of `V` lies
in `U` at every time `t ≥ 0` at which `f` is still at least `f q`. -/
theorem exists_mem_nhds_forall_apply_mem_of_le {q : M} (hqfix : ∀ t, φ t q = q)
    (hq : ∀ᶠ y in 𝓝 q, (∀ t, φ t y = y) → y = q) {U : Set M} (hU : U ∈ 𝓝 q) :
    ∃ V ∈ 𝓝 q, ∀ y ∈ V, ∀ t, 0 ≤ t → f q ≤ f (φ t y) → φ t y ∈ U := by
  have hanti := fun y ↦ antitone_apply_of_strictAnti (hstrict y)
  -- A closed neighbourhood `K ⊆ U` of `q` in which `q` is the only rest point.
  obtain ⟨K, ⟨hK, hKc⟩, hKU⟩ := (closed_nhds_basis q).mem_iff.1 (inter_mem hU hq)
  have hqK : q ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  -- The backward orbit of a point outside the interior of `K`, at or above the level of `q`,
  -- leaves `K`, and by compactness it does so within a uniform time `T`.
  set B := (interior K)ᶜ ∩ {y | f q ≤ f y}
  have hBc : IsCompact B :=
    (isOpen_interior.isClosed_compl.inter (isClosed_le continuous_const hf)).isCompact
  obtain ⟨T, hT⟩ := φ.reverse.exists_forall_exists_mem_Ioo_apply_mem hBc hKc.isOpen_compl
    fun u ⟨hu, hfu⟩ ↦ by
      by_contra! hin
      refine hu (eq_of_forall_apply_neg_mem_of_le hf hstrict hKc (fun y hy hyfix ↦
        (hKU hy).2 hyfix) (fun t ht ↦ ?_) hfu ▸ hqK)
      simpa [Flow.reverse_apply] using hin t ht
  -- Points close to `q` stay in the interior of `K` up to the time `T`.
  have hV : ∀ᶠ y in 𝓝 q, ∀ s ∈ Icc 0 T, φ s y ∈ interior K :=
    φ.eventually_forall_apply_mem_of_isCompact isCompact_Icc fun s _ ↦
      isOpen_interior.mem_nhds (by simpa only [hqfix] using hqK)
  refine ⟨_, hV, fun y hy t ht hlev ↦ (hKU ?_).1⟩
  by_contra hyK
  -- The first time at which the orbit of `y` leaves the interior of `K`.
  set S := Icc 0 t ∩ {s | φ s y ∉ interior K}
  have hSc : IsClosed S := isClosed_Icc.inter
    (isOpen_interior.isClosed_compl.preimage (φ.continuous continuous_id continuous_const))
  have hSne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, fun h ↦ hyK (interior_subset h)⟩
  have hSb : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  have ht₁ := hSc.csInf_mem hSne hSb
  set t₁ := sInf S
  have hTt₁ : T < t₁ := by
    by_contra! h
    exact ht₁.2 (hy t₁ ⟨ht₁.1.1, h⟩)
  obtain ⟨s, ⟨hs, hsT⟩, hsK⟩ := hT _ ⟨ht₁.2, hlev.trans (hanti y ht₁.1.2)⟩
  -- Before the time `t₁` the orbit is in the interior of `K`.
  have hlt : t₁ + -s < t₁ := by linarith
  have hmem : φ (t₁ + -s) y ∈ interior K := by
    by_contra h
    exact notMem_of_lt_csInf hlt hSb
      ⟨⟨by linarith, by linarith [ht₁.1.2]⟩, h⟩
  rw [Flow.reverse_apply, mem_compl_iff, ← map_add, add_comm] at hsK
  exact hsK (interior_subset hmem)

/-- **Near an isolated rest point, a backward orbit staying at or below its level stays close.**
Let `f` be continuous and strictly decreasing along the orbit of each point that `φ` moves, on a
compact Hausdorff space, and let `q` be a rest point with no other rest point nearby. For a
neighbourhood `U` of `q` there is a neighbourhood `V` of `q` such that the orbit of every point `y`
of `V` lies in `U` at every time `-t ≤ 0` at which `f` is still at most `f q`. This is
`Flow.exists_mem_nhds_forall_apply_mem_of_le` for the reversed flow and `-f`. -/
theorem exists_mem_nhds_forall_apply_neg_mem_of_le {q : M} (hqfix : ∀ t, φ t q = q)
    (hq : ∀ᶠ y in 𝓝 q, (∀ t, φ t y = y) → y = q) {U : Set M} (hU : U ∈ 𝓝 q) :
    ∃ V ∈ 𝓝 q, ∀ y ∈ V, ∀ t, 0 ≤ t → f (φ (-t) y) ≤ f q → φ (-t) y ∈ U := by
  have hfix : ∀ y, (∀ t, φ.reverse t y = y) ↔ ∀ t, φ t y = y := fun y ↦
    ⟨fun h t ↦ by simpa only [reverse_apply, neg_neg] using h (-t),
      fun h t ↦ by simpa only [reverse_apply] using h (-t)⟩
  obtain ⟨V, hV, hVU⟩ := exists_mem_nhds_forall_apply_mem_of_le (φ := φ.reverse) (f := -f)
    hf.neg (fun y hy ↦ by
      obtain ⟨t, ht⟩ := hy
      intro a b hab
      simp only [reverse_apply, Pi.neg_apply, neg_lt_neg_iff]
      exact hstrict y ⟨-t, by simpa only [reverse_apply] using ht⟩ (neg_lt_neg hab))
    ((hfix q).2 hqfix) (hq.mono fun y hy hy' ↦ hy ((hfix y).1 hy')) hU
  exact ⟨V, hV, fun y hy t ht hle ↦ by
    simpa only [reverse_apply] using hVU y hy t ht (by simpa only [Pi.neg_apply, reverse_apply,
      neg_le_neg_iff] using hle)⟩


/-- **Near an isolated rest point, a piece of orbit with both ends close stays close.** Let `f` be
continuous and strictly decreasing along the orbit of each point that `φ` moves, on a compact
Hausdorff space, and let `q` be a rest point with no other rest point nearby. For a neighbourhood
`U` of `q` there is a neighbourhood `V` of `q` such that, if `y` and `φ t y` lie in `V`, then
`φ s y` lies in `U` for every `s ∈ [0, t]`: where `f (φ s y)` is at least `f q` by
`Flow.exists_mem_nhds_forall_apply_mem_of_le` from `y`, and where it is at most `f q` by
`Flow.exists_mem_nhds_forall_apply_neg_mem_of_le` from `φ t y`. -/
theorem exists_mem_nhds_forall_apply_mem_of_apply_mem {q : M} (hqfix : ∀ t, φ t q = q)
    (hq : ∀ᶠ y in 𝓝 q, (∀ t, φ t y = y) → y = q) {U : Set M} (hU : U ∈ 𝓝 q) :
    ∃ V ∈ 𝓝 q, ∀ y ∈ V, ∀ t, φ t y ∈ V → ∀ s ∈ Icc 0 t, φ s y ∈ U := by
  obtain ⟨V₁, hV₁, hV₁U⟩ := exists_mem_nhds_forall_apply_mem_of_le hf hstrict hqfix hq hU
  obtain ⟨V₂, hV₂, hV₂U⟩ := exists_mem_nhds_forall_apply_neg_mem_of_le hf hstrict hqfix hq hU
  refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, fun y hy t hty s hs ↦ ?_⟩
  rcases le_total (f q) (f (φ s y)) with hle | hle
  · exact hV₁U y hy.1 s hs.1 hle
  · have heq : φ (-(t - s)) (φ t y) = φ s y := by
      rw [← map_add, neg_sub, sub_add_cancel]
    exact heq ▸ hV₂U _ hty.2 (t - s) (sub_nonneg.2 hs.2) (heq ▸ hle)
end Flow

end
