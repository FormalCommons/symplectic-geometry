/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Complex
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Band

/-!
# Self-indexing Morse functions with a given Morse–Smale pseudo-gradient

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted pseudo-gradient
`X` (`TauCeti.IsAdaptedPseudoGradient f X`). This file moves the critical values of `f` to any
prescribed values that strictly decrease along the trajectories between critical points, without
changing `X`: there is a Morse function `g` with the same critical points, `f` plus a constant near
each of them, taking the prescribed value at each, and with `X` as an adapted pseudo-gradient.
When `X` is Morse–Smale, the Morse index strictly decreases along the trajectories (Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.manifoldMorseIndex_lt_of_reflTransGen`), so `g` can
be chosen *self-indexing*: `g p` is the Morse index of `p` at each critical point `p`.

The proof moves one critical point at a time by Milnor's rearrangement in a band
(`TauCeti.IsAdaptedPseudoGradient.exists_isAdaptedPseudoGradient_eventuallyEq_add_const`). First
`f` is raised by a constant above all the prescribed values. Then, at each step, the critical point
`p` that is not yet at its prescribed value `c p` and has the least value of `f` among those is
moved down to `c p`, in a band `(a, b)` with `b` just above `f p` and `a` just below `c p`. The
other critical points in that band are either at the level of `p` and not yet moved, or already
at their prescribed values, which lie in `[c p, f p)`; no trajectory joins any of them to `p`, so
the band rearrangement applies with `p` moved and the others fixed.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_isAdaptedPseudoGradient_apply_eq`: the critical values
  can be moved to any values that strictly decrease along the trajectories.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isMorseSmale_apply_eq_manifoldMorseIndex`:
  for a Morse–Smale pseudo-gradient, a self-indexing Morse function with the same pseudo-gradient.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_apply_eq_manifoldMorseIndex_nonempty_iso`:
  with the isomorphisms of `SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Complex`,
  such a function has integral Morse (co)chain complexes isomorphic to those of `f`.
* `TauCeti.IsAdaptedPseudoGradient.flowsTo_congr`: the trajectory relation depends only on the
  field.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §4.
-/

public section

open CategoryTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- The trajectory relation depends only on the field. -/
theorem flowsTo_congr {g : M → ℝ} (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X) {p q : M} : hX'.FlowsTo p q ↔ hX.FlowsTo p q := by
  rw [flowsTo_iff, flowsTo_iff, hX.flow_congr hX']

/-- One step of the induction: the critical point `p` not yet at its prescribed value with the
least value of `f` is moved down to its prescribed value, and the others are kept. -/
private theorem exists_step (c : M → ℝ) (hf : IsMorse 𝓘(ℝ, E) f) (hX : IsAdaptedPseudoGradient f X)
    (hc : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, q ≠ p →
      hX.FlowsTo p q → c q < c p)
    (hinv : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f,
      f p = c p ∨ ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, c q < f p)
    {p₀ : M} (hp₀ : p₀ ∈ criticalPoints 𝓘(ℝ, E) f) (hp₀c : f p₀ ≠ c p₀)
    (hmin : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ c q → f p₀ ≤ f q) :
    ∃ g : M → ℝ, IsMorse 𝓘(ℝ, E) g ∧ criticalPoints 𝓘(ℝ, E) g = criticalPoints 𝓘(ℝ, E) f ∧
      IsAdaptedPseudoGradient g X ∧
      (∀ p ∈ criticalPoints 𝓘(ℝ, E) f, ∃ k, g =ᶠ[𝓝 p] fun x ↦ f x + k) ∧
      g p₀ = c p₀ ∧ ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, p ≠ p₀ → g p = f p := by
  set C := criticalPoints 𝓘(ℝ, E) f
  have hF : (f '' C).Finite := hf.finite_criticalPoints.image f
  -- No other critical value lies within `ε₁` of `f p₀`, nor within `ε₂` of `c p₀`.
  have hgap (v : ℝ) : ∃ ε > 0, ∀ q ∈ C, f q ≠ v → ε ≤ |f q - v| := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hF.sdiff (s := f '' C) (t := {v}) |>.isClosed.isOpen_compl) v (by simp)
    refine ⟨ε, hε, fun q hq hqv ↦ not_lt.1 fun h ↦ ?_⟩
    exact hball (by rwa [Metric.mem_ball, Real.dist_eq]) ⟨mem_image_of_mem f hq, hqv⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := hgap (f p₀)
  obtain ⟨ε₂, hε₂, h₂⟩ := hgap (c p₀)
  have hcf : c p₀ < f p₀ := (hinv p₀ hp₀).resolve_left hp₀c p₀ hp₀
  set a := c p₀ - ε₂ / 2
  set b := f p₀ + ε₁ / 2
  have hadef : a = c p₀ - ε₂ / 2 := rfl
  have hbdef : b = f p₀ + ε₁ / 2 := rfl
  have ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a := by
    refine isRegularValue_iff_notMem_image_criticalPoints.2 ?_
    rintro ⟨q, hq, hqa⟩
    have := h₂ q hq (by rw [hqa]; linarith)
    rw [hqa, abs_of_neg (by linarith)] at this
    linarith
  have hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b := by
    refine isRegularValue_iff_notMem_image_criticalPoints.2 ?_
    rintro ⟨q, hq, hqb⟩
    have := h₁ q hq (by rw [hqb]; linarith)
    rw [hqb, abs_of_pos (by linarith)] at this
    linarith
  set Q : Set M := (C ∩ f ⁻¹' Ioo a b) \ {p₀}
  have hp₀ab : f p₀ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨g, hg, hgC, hXg, hgf, hgP, hgQ⟩ :=
    exists_isAdaptedPseudoGradient_eventuallyEq_add_const (hX := hX) (P := {p₀}) (Q := Q)
      (s := c p₀ - f p₀) (t := 0) hf ha hb
      (fun q hq ↦ by
        by_cases hqp : q = p₀
        · exact .inl hqp
        · exact .inr ⟨hq, hqp⟩)
      (singleton_subset_iff.2 ⟨hp₀, hp₀ab⟩) sdiff_subset
      (by
        rintro p rfl q ⟨⟨hq, hqab⟩, hqp⟩
        refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hpq ↦ ?_)
        have hfq : f q < f p := apply_lt_apply_of_reflTransGen (.single (flowsTo_iff.2 hpq)) hqp
        have hcq : c q < c p := hc p hp₀ q hq hqp (flowsTo_iff.2 hpq)
        rcases hinv q hq with hqc | hqc
        · have := h₂ q hq (by rw [hqc]; exact hcq.ne)
          rw [hqc, abs_of_neg (by linarith)] at this
          linarith [hqab.1]
        · linarith [hmin q hq (hqc q hq).ne'])
      (by
        rintro p rfl q ⟨⟨hq, hqab⟩, hqp⟩
        refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hqp' ↦ ?_)
        have hfq : f p < f q :=
          apply_lt_apply_of_reflTransGen (.single (flowsTo_iff.2 hqp')) (Ne.symm hqp)
        have := h₁ q hq hfq.ne'
        rw [abs_of_pos (by linarith)] at this
        linarith [hqab.2])
      (by rintro p rfl; simpa using ⟨by linarith, by linarith⟩) (fun q hq ↦ by simpa using hq.1.2)
  -- At a critical point other than `p₀`, `g` agrees with `f` near the point.
  have hgf' {p : M} (hp : p ∈ C) (hpp : p ≠ p₀) : g =ᶠ[𝓝 p] fun x ↦ f x + 0 := by
    by_cases hpab : f p ∈ Ioo a b
    · exact hgQ p ⟨⟨hp, hpab⟩, hpp⟩
    · exact ((eventually_nhdsSet_iff_forall.1 hgf) p hpab).mono fun x hx ↦ by simp [hx]
  refine ⟨g, hg, hgC, hXg, fun p hp ↦ ?_, ?_, fun p hp hpp ↦ ?_⟩
  · by_cases hpp : p = p₀
    · exact ⟨_, hpp ▸ hgP p₀ rfl⟩
    · exact ⟨0, hgf' hp hpp⟩
  · simpa using (hgP p₀ rfl).self_of_nhds
  · simpa using (hgf' hp hpp).self_of_nhds

/-- The induction on the number of critical points not yet at their prescribed values, all of
which lie above every prescribed value. -/
private theorem exists_of_forall_eq_or_lt (c : M → ℝ) (n : ℕ) :
    ∀ (f : M → ℝ), IsMorse 𝓘(ℝ, E) f → ∀ (hX : IsAdaptedPseudoGradient f X),
    (∀ p ∈ criticalPoints 𝓘(ℝ, E) f, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, q ≠ p →
      hX.FlowsTo p q → c q < c p) →
    (∀ p ∈ criticalPoints 𝓘(ℝ, E) f, f p = c p ∨ ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, c q < f p) →
    {p | p ∈ criticalPoints 𝓘(ℝ, E) f ∧ f p ≠ c p}.ncard = n →
    ∃ g : M → ℝ, IsMorse 𝓘(ℝ, E) g ∧ criticalPoints 𝓘(ℝ, E) g = criticalPoints 𝓘(ℝ, E) f ∧
      IsAdaptedPseudoGradient g X ∧
      (∀ p ∈ criticalPoints 𝓘(ℝ, E) f, ∃ k, g =ᶠ[𝓝 p] fun x ↦ f x + k) ∧
      ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, g p = c p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hX hc hinv hn
  set S := {p | p ∈ criticalPoints 𝓘(ℝ, E) f ∧ f p ≠ c p}
  have hS : Set.Finite S := hf.finite_criticalPoints.subset fun p hp ↦ hp.1
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨f, hf, rfl, hX, fun p _ ↦ ⟨0, by simp⟩, fun p hp ↦ by_contra fun h ↦ ?_⟩
    exact (eq_empty_iff_forall_notMem.1 hSe) p ⟨hp, h⟩
  obtain ⟨p₀, ⟨hp₀, hp₀c⟩, hmin⟩ := S.exists_min_image f hS hSne
  obtain ⟨g, hg, hgC, hXg, hgf, hgp₀, hgp⟩ :=
    exists_step c hf hX hc hinv hp₀ hp₀c fun q hq hqc ↦ hmin q ⟨hq, hqc⟩
  have hS' : {p | p ∈ criticalPoints 𝓘(ℝ, E) g ∧ g p ≠ c p} ⊆ S \ {p₀} := by
    rintro p ⟨hp, hpc⟩
    rw [hgC] at hp
    have hpp : p ≠ p₀ := by rintro rfl; exact hpc hgp₀
    exact ⟨⟨hp, by rwa [← hgp p hp hpp]⟩, hpp⟩
  have hlt : (S \ {p₀}).ncard < n := by
    rw [ncard_sdiff_singleton_of_mem (show p₀ ∈ S from ⟨hp₀, hp₀c⟩), ← hn]
    have := (ncard_pos hS).2 hSne
    omega
  obtain ⟨g', hg', hg'C, hXg', hg'g, hg'c⟩ :=
    ih _ ((ncard_le_ncard hS' hS.sdiff).trans_lt hlt) g hg hXg
      (by
        rw [hgC]
        exact fun p hp q hq hqp hpq ↦ hc p hp q hq hqp ((flowsTo_congr hX hXg).1 hpq))
      (by
        rw [hgC]
        intro p hp
        by_cases hpp : p = p₀
        · exact .inl (hpp ▸ hgp₀)
        · rw [hgp p hp hpp]
          exact hinv p hp)
      rfl
  refine ⟨g', hg', hg'C.trans hgC, hXg', fun p hp ↦ ?_, fun p hp ↦ hg'c p (hgC ▸ hp)⟩
  obtain ⟨k, hk⟩ := hgf p hp
  obtain ⟨k', hk'⟩ := hg'g p (hgC ▸ hp)
  exact ⟨k + k', by filter_upwards [hk, hk'] with x hx hx'; rw [hx', hx]; ring⟩

/-- **Moving the critical values of a Morse function under a fixed pseudo-gradient.** Let `X` be a
pseudo-gradient adapted to a Morse function `f` on a compact manifold, and let `c` prescribe a
value at each critical point, strictly decreasing along each trajectory from a critical point `p`
to another one `q`: `c q < c p`. Then there is a Morse function `g` with the same critical points
as `f`, with `X` as an adapted pseudo-gradient, strictly decreasing along `X` wherever `df ≠ 0`,
equal to `f` plus a constant near each critical point of `f`, and with `g p = c p` at each
critical point `p`.

Milnor (§4) moves the critical values of a function on a cobordism by repeated rearrangements of
two critical points; here the manifold is closed, the prescribed values are arbitrary, and the
critical points are moved one at a time. -/
theorem exists_isAdaptedPseudoGradient_apply_eq (hf : IsMorse 𝓘(ℝ, E) f)
    (hX : IsAdaptedPseudoGradient f X) (c : M → ℝ)
    (hc : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, q ≠ p →
      hX.FlowsTo p q → c q < c p) :
    ∃ g : M → ℝ, IsMorse 𝓘(ℝ, E) g ∧ criticalPoints 𝓘(ℝ, E) g = criticalPoints 𝓘(ℝ, E) f ∧
      IsAdaptedPseudoGradient g X ∧
      (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0) ∧
      (∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ k, g =ᶠ[𝓝 p] fun x ↦ f x + k) ∧
      ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, g p = c p := by
  -- First raise `f` above all the prescribed values.
  obtain ⟨B, hB⟩ := (hf.finite_criticalPoints.image c).bddAbove
  obtain ⟨m, hm⟩ := (isCompact_range hf.contMDiff.continuous).bddBelow
  set f₀ : M → ℝ := fun x ↦ f x + (B + 1 - m)
  have hdg₀ : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) f₀ x (X x) < 0 :=
    fun x hx ↦ by simpa [f₀] using hX.mvfderiv_apply_lt_zero x hx
  have hloc₀ : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ k, f₀ =ᶠ[𝓝 p] fun x ↦ f x + k :=
    fun _ _ ↦ ⟨B + 1 - m, .rfl⟩
  have hX₀ := hX.of_forall_eventuallyEq_add_const hdg₀ hloc₀
  have hC₀ := criticalPoints_eq_of_forall_eventuallyEq_add_const hdg₀ hloc₀
  obtain ⟨g, hg, hgC, hXg, hgf, hgc⟩ := exists_of_forall_eq_or_lt c _ f₀
    (hf.of_forall_eventuallyEq_add_const (hf.contMDiff.add contMDiff_const) hdg₀ hloc₀) hX₀
    (by
      rw [hC₀]
      exact fun p hp q hq hqp hpq ↦ hc p hp q hq hqp ((flowsTo_congr hX hX₀).1 hpq))
    (by
      rw [hC₀]
      refine fun p _ ↦ .inr fun q hq ↦ ?_
      have := hB (mem_image_of_mem c hq)
      have := hm (mem_range_self p)
      simp only [f₀]
      linarith)
    rfl
  rw [hC₀] at hgC hgf hgc
  refine ⟨g, hg, hgC, hXg, fun x hx ↦ hXg.mvfderiv_apply_lt_zero x ?_, fun p hp ↦ ?_, hgc⟩
  · exact fun h0 ↦ hx (mem_criticalPoints_iff_mfderiv_eq_zero.1
      (hgC ▸ mem_criticalPoints_iff_mfderiv_eq_zero.2 h0))
  · obtain ⟨k, hk⟩ := hgf p (mem_criticalPoints_iff_mfderiv_eq_zero.2 hp)
    exact ⟨k + (B + 1 - m), by filter_upwards [hk] with x hx; rw [hx]; ring⟩

/-- **A self-indexing Morse function with a given Morse–Smale pseudo-gradient.** Let `X` be a
Morse–Smale pseudo-gradient adapted to a Morse function `f` on a compact manifold. Then there is a
Morse function `g` with the same critical points as `f`, strictly decreasing along `X` wherever
`df ≠ 0` and equal to `f` plus a constant near each critical point of `f`, such that `X` is a
Morse–Smale pseudo-gradient adapted to `g`, each critical point has the same Morse index for `f`
and `g`, and `g` is self-indexing: `g p` is the Morse index of `p` at each critical point `p`.

This is Milnor's theorem (§4) on self-indexing Morse functions with a given gradient-like vector
field that satisfies the transversality condition; Milnor states it for a cobordism between closed
manifolds, and it is stated here for a closed manifold. -/
theorem IsMorseSmale.exists_isMorseSmale_apply_eq_manifoldMorseIndex
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ g : M → ℝ, ∃ hXg : IsAdaptedPseudoGradient g X, hXg.IsMorseSmale ∧ IsMorse 𝓘(ℝ, E) g ∧
      criticalPoints 𝓘(ℝ, E) g = criticalPoints 𝓘(ℝ, E) f ∧
      (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0) ∧
      (∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ k, g =ᶠ[𝓝 p] fun x ↦ f x + k) ∧
      (∀ p ∈ criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) g p = manifoldMorseIndex 𝓘(ℝ, E) f p) ∧
      ∀ p ∈ criticalPoints 𝓘(ℝ, E) g, g p = manifoldMorseIndex 𝓘(ℝ, E) g p := by
  obtain ⟨g, hg, hgC, hXg, hdg, hloc, hgc⟩ :=
    exists_isAdaptedPseudoGradient_apply_eq hf hX (fun p ↦ manifoldMorseIndex 𝓘(ℝ, E) f p)
      fun p _ q _ hqp hpq ↦
        Nat.cast_lt.2 (h.manifoldMorseIndex_lt_of_reflTransGen hf (.single hpq) hqp)
  have hind := fun p (hp : p ∈ criticalPoints 𝓘(ℝ, E) f) ↦
    manifoldMorseIndex_eq_of_forall_eventuallyEq_add_const hloc hp
  refine ⟨g, hXg, h.congr hXg, hg, hgC, hdg, hloc, hind, fun p hp ↦ ?_⟩
  rw [hgC] at hp
  rw [hgc p hp, hind p hp]

/-- **The integral Morse complex of a self-indexing Morse function with the same pseudo-gradient.**
Let `X` be a Morse–Smale pseudo-gradient adapted to a Morse function `f` on a compact manifold,
with orientation data `𝔬`. Then there are a self-indexing Morse function `g` to which `X` is a
Morse–Smale adapted pseudo-gradient and orientation data for `(g, X)` such that the integral
Morse chain complexes of `(f, X)` and `(g, X)` with coefficients in `R` are isomorphic, and so
are their Morse cochain complexes `Hom_ℤ(CM_*(·; ℤ), R)`. The function is that of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isMorseSmale_apply_eq_manifoldMorseIndex`,
and the isomorphisms are those of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIsoOfForallEventuallyEqAddConst`
and `…signedMorseCochainComplexIsoOfForallEventuallyEqAddConst`. -/
theorem IsMorseSmale.exists_apply_eq_manifoldMorseIndex_nonempty_iso
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (𝔬 : MorseOrientation f X) (R : Type*) [Ring R] :
    ∃ g : M → ℝ, ∃ hXg : IsAdaptedPseudoGradient g X, ∃ hgX : hXg.IsMorseSmale,
      ∃ hg : IsMorse 𝓘(ℝ, E) g, ∃ 𝔬' : MorseOrientation g X,
      (∀ p ∈ criticalPoints 𝓘(ℝ, E) g, g p = manifoldMorseIndex 𝓘(ℝ, E) g p) ∧
      Nonempty (h.signedMorseComplex 𝔬 hf R ≅ hgX.signedMorseComplex 𝔬' hg R) ∧
      Nonempty (h.signedMorseCochainComplex 𝔬 hf R ≅ hgX.signedMorseCochainComplex 𝔬' hg R) := by
  obtain ⟨g, hXg, hgX, hg, -, hdg, hloc, -, hself⟩ :=
    h.exists_isMorseSmale_apply_eq_manifoldMorseIndex hf
  exact ⟨g, hXg, hgX, hg, 𝔬.congrEventuallyAddConst hdg hloc, hself,
    ⟨signedMorseComplexIsoOfForallEventuallyEqAddConst hdg hloc h hf 𝔬 hg R⟩,
    ⟨signedMorseCochainComplexIsoOfForallEventuallyEqAddConst hdg hloc h hf 𝔬 hg R⟩⟩

end IsAdaptedPseudoGradient

end TauCeti

end
