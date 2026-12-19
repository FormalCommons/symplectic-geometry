/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection
import SymplecticGeometry.Dynamics.Flow.Tube

/-!
# A flow near a fixed point, read through a partial homeomorphism

Let `φ` be a flow on a topological space `M` fixing a point `c`, and `q` a partial homeomorphism
from `M` to a real normed space, with `c` in its source and `q c = 0`. For a real `t`, the
time-`t` map of `φ` read through `q` is `q ∘ φ t ∘ q.symm`. This file collects facts about these
maps near `0` that use only the continuity of `φ` and its group law. Over a compact set of times,
the orbits of the points near `c` stay near `c` (`Flow.eventually_forall_apply_mem_of_isCompact`),
which is what makes the time maps defined and well behaved near `0`.

* Suppose that `q` reads a neighbourhood of `c` as a box, in the sense that for `z` near `0` the
  forward orbit of `q.symm z` stays in `q.symm '' closedBall 0 r` exactly when `z` lies in the
  range of a map `P`, and its backward orbit stays there exactly when `P z = 0`. Then the time
  maps keep the range and the kernel of `P` near `0`, uniformly over a compact set of times: the
  orbit of the image of `z` is that of `q.symm z` shifted in time by `t`, and the piece of orbit
  between times `0` and `t` stays near `c`.
* Let `Eₛ` and `Eᵤ` be complementary subspaces of a finite-dimensional target of `q` that the
  time maps, `|t| ≤ 1`, keep near `0`. Then `φ`, read on the product `Eₛ × Eᵤ` through the
  splitting `Submodule.prodEquivOfIsCompl`, gives a map `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` that satisfies
  on every small box `closedBall 0 r ×ˢ closedBall 0 r` the hypotheses on the flow of the
  continuous-time λ-lemmas `SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
  `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`
  (`SymplecticGeometry.Dynamics.LambdaLemma.Flow`): `Φ 0` is the identity there, and `Φ` is a
  semiflow on the box, continuous in time. Its time-`s` maps, `|s| ≤ 1`, also keep both axes: this
  gives the axis fields `fst_apply_zero_left` and `snd_apply_zero_right` of the
  `SymplecticGeometry.BoxEstimates` that those theorems take for `Φ s`, `0 < s ≤ 1`, and for the
  `Prod.swap` conjugate of `Φ (-s)`.

  The point `Φ t x` is the decomposition of `q (φ t (q.symm (x.1 + x.2)))` when `φ t` keeps
  `q.symm (x.1 + x.2)` in the source of `q`, and a fixed point outside every small box otherwise.
  The value of `q` outside its source means nothing, and could lie in the box: with this cut-off,
  `Φ b x` lies in the box only when `φ b` keeps `q.symm (x.1 + x.2)` in the source of `q`, and the
  group law of `φ` gives `Φ (a + b) x = Φ a (Φ b x)` for all real `a` and `b`.

The main example is the negative gradient flow of a function in the box chart at a critical point
(`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap` and
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Flow`).

## Main results

* `Flow.eventually_forall_comp_comp_symm_mem_range_and_eq_zero`: in a chart such as a box chart,
  the time maps of a flow fixing `c` keep the range and the kernel of `P` near `0`, uniformly over
  a compact set of times.
* `Flow.eventually_comp_comp_symm_mem_range_and_eq_zero`: the same for one time.
* `Flow.exists_semiflow_prod_of_isCompl`: a flow fixing `c`, read through `q` on `Eₛ × Eᵤ`, is a
  semiflow on every small box, continuous in time, whose time-`s` maps, `|s| ≤ 1`, keep both axes
  and are the time maps read on `Eₛ × Eᵤ`.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Metric Set Topology

namespace Flow

section Box

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]

/-- **The time maps of a flow keep both factors of a box chart, uniformly over a compact set of
times.** Let `φ` be a flow on `M` fixing `c`, `q` a partial homeomorphism with `c` in its source
and `q c = 0`, and let `0 < ρ` and `0 < r` be such that for every `z` with `‖z‖ ≤ ρ`, the forward
orbit of `q.symm z` stays in `q.symm '' closedBall 0 r` exactly when `z` lies in the range of
`P`, and its backward orbit stays there exactly when `P z = 0`. Then for every compact set `K` of
times, the points near `0` of the range of `P` are mapped into the range of `P`, and those of the
kernel of `P` into the kernel of `P`, by the time-`t` map of `φ` read through `q`, for every
`t ∈ K` at once. -/
theorem eventually_forall_comp_comp_symm_mem_range_and_eq_zero (φ : Flow ℝ M)
    {c : M} (hφc : ∀ s, φ s c = c) {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source)
    (hqc : q c = 0) {P : E →L[ℝ] E} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → φ t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ z ∈ range P) ∧
      ((∀ t, t ≤ 0 → φ t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ P z = 0))
    {K : Set ℝ} (hK : IsCompact K) :
    (∀ᶠ z in 𝓝 0, ∀ t ∈ K, z ∈ range P → (q ∘ φ t ∘ q.symm) z ∈ range P) ∧
      ∀ᶠ z in 𝓝 0, ∀ t ∈ K, P z = 0 → P ((q ∘ φ t ∘ q.symm) z) = 0 := by
  set S := q.symm '' closedBall 0 r
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hcs : q.symm 0 = c := by rw [← hqc, q.left_inv hcq]
  have hqs : ContinuousAt q.symm 0 := q.continuousAt_symm (hqc ▸ q.map_source hcq)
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
    hqs.eventually <| φ.eventually_forall_apply_mem_of_isCompact isCompact_Icc fun u _ ↦ by
      rwa [hcs, hφc]
  -- Over `K`, they stay in the source of `q`, and `q` maps them into the ball of radius `ρ`.
  have hsrc : ∀ᶠ z in 𝓝 (0 : E), ∀ t ∈ K,
      φ t (q.symm z) ∈ q.source ∩ q ⁻¹' closedBall 0 ρ :=
    hqs.eventually <| φ.eventually_forall_apply_mem_of_isCompact hK fun t _ ↦ by
      rw [hcs, hφc]
      exact inter_mem (q.open_source.mem_nhds hcq)
        ((q.continuousAt hcq).preimage_mem_nhds (by rw [hqc]; exact closedBall_mem_nhds 0 hρ))
  have hz : ∀ᶠ z in 𝓝 (0 : E), z ∈ closedBall 0 ρ := closedBall_mem_nhds 0 hρ
  -- The orbit of the image of `z` is the orbit of `q.symm z` shifted by `t`.
  have hshift {z : E} {t : ℝ} (hzs : φ t (q.symm z) ∈ q.source) (s : ℝ) :
      φ s (q.symm (q (φ t (q.symm z)))) = φ (s + t) (q.symm z) := by
    rw [q.left_inv hzs, Flow.map_add]
  constructor
  · filter_upwards [htube, hsrc, hz] with z hzt hzs hzρ t ht hzP
    refine (hPq _ (hzs t ht).2).1.1 fun s hs ↦ ?_
    rw [hshift (hzs t ht).1]
    rcases le_total 0 (s + t) with h | h
    · exact (hPq z hzρ).1.2 hzP _ h
    · exact hzt _ (hKR ht (mem_uIcc.2 (Or.inr ⟨by linarith, h⟩)))
  · filter_upwards [htube, hsrc, hz] with z hzt hzs hzρ t ht hzP
    refine (hPq _ (hzs t ht).2).2.1 fun s hs ↦ ?_
    rw [hshift (hzs t ht).1]
    rcases le_total (s + t) 0 with h | h
    · exact (hPq z hzρ).2.2 hzP _ h
    · exact hzt _ (hKR ht (mem_uIcc.2 (Or.inl ⟨h, by linarith⟩)))

/-- **The time maps of a flow keep both factors of a box chart.** Let `φ` be a flow on `M` fixing
`c`, `q` a partial homeomorphism with `c` in its source and `q c = 0`, and let `0 < ρ` and
`0 < r` be such that for every `z` with `‖z‖ ≤ ρ`, the forward orbit of `q.symm z` stays in
`q.symm '' closedBall 0 r` exactly when `z` lies in the range of `P`, and its backward orbit stays
there exactly when `P z = 0`. Then for every `t`, the time-`t` map of `φ`, read through `q`, maps
the points near `0` of the range of `P` into the range of `P`, and those of the kernel of `P` into
the kernel of `P`. -/
theorem eventually_comp_comp_symm_mem_range_and_eq_zero (φ : Flow ℝ M) {c : M}
    (hφc : ∀ s, φ s c = c) {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source) (hqc : q c = 0)
    {P : E →L[ℝ] E} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → φ t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ z ∈ range P) ∧
      ((∀ t, t ≤ 0 → φ t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ P z = 0))
    (t : ℝ) :
    (∀ᶠ z in 𝓝 0, z ∈ range P → (q ∘ φ t ∘ q.symm) z ∈ range P) ∧
      ∀ᶠ z in 𝓝 0, P z = 0 → P ((q ∘ φ t ∘ q.symm) z) = 0 := by
  obtain ⟨h₁, h₂⟩ := φ.eventually_forall_comp_comp_symm_mem_range_and_eq_zero hφc hcq hqc hρ hr
    hPq isCompact_singleton (K := {t})
  exact ⟨h₁.mono fun z hz ↦ hz t rfl, h₂.mono fun z hz ↦ hz t rfl⟩

end Box

section Splitting

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [TopologicalSpace M]
/-- **A flow read on a splitting of a chart is a semiflow on every small box.** Let `φ` be a flow
on `M` fixing `c`, `q` a partial homeomorphism from `M` to a finite-dimensional real normed space
`V` with `c` in its source and `q c = 0`, and `Eₛ`, `Eᵤ` complementary subspaces of `V` such that
near `0`, for every `t ∈ [-1, 1]`, the time-`t` map `q ∘ φ t ∘ q.symm` maps the points of `Eₛ`
into `Eₛ` and those of `Eᵤ` into `Eᵤ`. Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` such that on
the box `closedBall 0 r ×ˢ closedBall 0 r`, for every small enough `r > 0`:
* `Φ 0` is the identity;
* `Φ (a + b) x = Φ a (Φ b x)` for all real `a`, `b` and every `x` with `Φ b x` in the box;
* `t ↦ Φ t x` is continuous on `[-1, 1]`;
* for `s ∈ [-1, 1]`, `Φ s` maps the points of the box on the axis `Eᵤ` into `Eᵤ` and those on the
  axis `Eₛ` into `Eₛ`, and `(Φ s x).1 + (Φ s x).2` is the image of `x.1 + x.2` under the time-`s`
  map read through `q`. -/
theorem exists_semiflow_prod_of_isCompl (φ : Flow ℝ M) {c : M}
    (hφc : ∀ s, φ s c = c) {q : OpenPartialHomeomorph M V} (hcq : c ∈ q.source) (hqc : q c = 0)
    {Eₛ Eᵤ : Submodule ℝ V} (hE : IsCompl Eₛ Eᵤ)
    (hs : ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc (-1 : ℝ) 1, z ∈ Eₛ → (q ∘ φ t ∘ q.symm) z ∈ Eₛ)
    (hu : ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc (-1 : ℝ) 1, z ∈ Eᵤ → (q ∘ φ t ∘ q.symm) z ∈ Eᵤ) :
    ∃ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ, ∀ᶠ r in 𝓝[>] 0,
      (∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x) ∧
      (∀ a b : ℝ, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x)) ∧
      (∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ContinuousOn (fun t ↦ Φ t x) (Icc (-1) 1)) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ closedBall (0 : Eᵤ) r, (Φ s (0, y)).1 = 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r, (Φ s (x, 0)).2 = 0) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ((Φ s x).1 : V) + (Φ s x).2 = (q ∘ φ s ∘ q.symm) (x.1 + x.2) := by
  classical
  -- The splitting of `V` into `Eₛ` and `Eᵤ`.
  let j : (Eₛ × Eᵤ) ≃L[ℝ] V := (Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).toContinuousLinearEquiv
  have hj (p : Eₛ × Eᵤ) : j p = (p.1 : V) + p.2 := by
    simp [j, LinearEquiv.coe_toContinuousLinearEquiv']
  have hjs (w : V) : j.symm w = (Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).symm w := by
    simp [j, LinearEquiv.coe_toContinuousLinearEquiv_symm']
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
      (q.continuousAt_symm h0).eventually <|
        φ.eventually_forall_apply_mem_of_isCompact isCompact_Icc fun t _ ↦ by
          rw [hcs, hφc]
          exact q.open_source.mem_nhds hcq,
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
  simp only [closedBall_prod_same, Prod.mk_zero_zero]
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
  refine ⟨fun x hx ↦ ?_, fun a b x _ hb ↦ hadd (key hb), fun x hx ↦ ?_, fun s hs y hy ↦ ?_,
    fun s hs x hx ↦ ?_, fun s hs x hx ↦ ?_⟩
  · have h := (hr hx).1
    rw [hΦ (by rw [Flow.map_zero_apply]; exact q.map_target h), Flow.map_zero_apply,
      q.right_inv h, j.symm_apply_apply]
  · refine (j.symm.continuous.comp_continuousOn (q.continuousOn.comp
      (φ.continuous continuous_id continuous_const).continuousOn
        fun t ht ↦ ((hr hx).2 t ht).1)).congr fun t ht ↦ hΦ ((hr hx).2 t ht).1
  · have h := (hr (hax₁ hy)).2 s hs
    rw [hΦ h.1, hjs, Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero]
    exact h.2.2 (by simp [hj])
  · have h := (hr (hax₂ hx)).2 s hs
    rw [hΦ h.1, hjs, Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero]
    exact h.2.1 (by simp [hj])
  · rw [hΦ ((hr hx).2 s hs).1, ← hj, j.apply_symm_apply, ← hj x, comp_apply, comp_apply]


end Splitting

end Flow

end
