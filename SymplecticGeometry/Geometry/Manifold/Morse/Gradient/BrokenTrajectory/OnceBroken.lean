/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Breaks
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality

/-!
# The once-broken trajectories of index difference two

Let the negative gradient of a Morse function `f` for a metric `g` on a compact manifold `M` be
Morse–Smale, and let `p` and `q` be critical points with `ind p = ind q + 2`. Fix levels `c` dense
in `(f q, f p)`, and two levels `b < a` in `(f q, f p)` between which lie all the critical values
of `(f q, f p)`. This file describes the broken trajectories from `p` to `q` with exactly one
break. Nothing here uses an orientation or the charts of the space of broken trajectories.

If such a trajectory breaks at `r` only, then the index drops by one along each of its two pieces
(`IsMorseSmaleGradient.manifoldMorseIndex_lt`), so `ind p = ind r + 1 = ind q + 2`, and its points
on the levels `a` and `b` lie in `W^u(p) ∩ W^s(r)` and in `W^u(r) ∩ W^s(q)`
(`IsMorseSmaleGradient.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem`).

Conversely, these two points determine the trajectory, and every pair of such points arises
(`IsMorseSmaleGradient.bijOn_brokenTrajectoryLevelPoint_of_breaks_eq_singleton`). Two trajectories
broken at `r` only with the same two points have the same point on every level: above `f r` by
their common point on `a`, below `f r` by their common point on `b`, through
`brokenTrajectoryLevelPoint_negGradientFlow_eq_of_eq`. A given pair `(u, v)` is reached by the
record `Flow.brokenRecordThrough` through the chain `p, r, q` and the points `u`, `v`. Letting `r`
vary over the critical points of index `ind q + 1` gives
`IsMorseSmaleGradient.bijOn_break_brokenTrajectoryLevelPoint`, which matches the pairs `(r, x)`
with `x` broken at `r` only with the triples `(r, u, v)`.

In a one-dimensional space of broken trajectories every point with a break has a single break;
this uses the charts of `Morse/Gradient/Corners.lean`, where
`IsMorseSmaleGradient.exists_negGradientBrokenTrajectoryBreaks_eq_singleton` and
`IsMorseSmaleGradient.bijOn_snd_setOf_negGradientBrokenTrajectoryBreaks_eq_singleton` identify the
pairs `(r, x)` above with the points with a break.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.injOn_levelPoint_morseBrokenTrajectorySet` and
`TauCeti.IsAdaptedPseudoGradient.image_levelPoint_morseBrokenTrajectorySet`
(`TauCeti/Geometry/Manifold/Morse/Boundary/Compactification.lean`) state the corresponding facts
for the broken pairs of the closure of the pairs of points on two levels; the proofs here take
another route.

## Main results

* `IsMorseSmaleGradient.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem`: the
  indices and the pieces of a trajectory broken once.
* `IsMorseSmaleGradient.bijOn_brokenTrajectoryLevelPoint_of_breaks_eq_singleton`: the trajectories
  broken at `r` only are the pairs of points of `W^u(p) ∩ W^s(r)` on `a` and of `W^u(r) ∩ W^s(q)`
  on `b`.
* `IsMorseSmaleGradient.bijOn_break_brokenTrajectoryLevelPoint`: the same over all breaks.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*][Weber2006], Proposition 4.4.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], Theorem 2.3.
-/

public section

open Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- **The pieces of a once-broken trajectory of index difference two.** Let the negative gradient
of a Morse function `f` for `g` be Morse–Smale, let `p`, `q` be points with `ind p = ind q + 2`,
`c` levels dense in `(f q, f p)`, and `b`, `a` levels in `(f q, f p)` with every critical value of
`(f q, f p)` in `(b, a)`. If a broken trajectory `x` from `p` to `q` is broken at `r` only, then
`ind p = ind r + 1` and `ind r = ind q + 1`, its point on the level `a` lies in
`W^u(p) ∩ W^s(r)`, and its point on the level `b` lies in `W^u(r) ∩ W^s(q)`. -/
theorem IsMorseSmaleGradient.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p q r : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    {a b : ℝ} (ha : a < f p) (hb : f q < b)
    (hab : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ∈ Ioo (f q) (f p) → f s ∈ Ioo b a)
    (x : (negGradientFlow g hf).brokenTrajectorySpace f c p q)
    (hxr : negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r}) :
    manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a ∈
        (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∧
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b ∈
        (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q := by
  obtain ⟨hrc, hrp, hrq, hr₀⟩ := (mem_negGradientBrokenTrajectoryBreaks g hf).1
    (hxr ▸ mem_singleton r)
  have hr := hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hrc
  have hrI := mem_Ioo_of_mem_negGradientBrokenTrajectoryBreaks g hf
    (Flow.mem_brokenTrajectorySpace.1 x.property).2 (hxr ▸ mem_singleton r)
  have honce (s : M) := eq_of_negGradientBrokenTrajectoryBreaks_eq_singleton g hf hxr (s := s)
  have hrab := hab r hrc hrI
  have hu := brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_lt g hf
    hdense x.property hr₀ hrc hrI.1.le ⟨hrab.2, ha⟩ fun s hs hs₀ hsI ↦
      hsI.1.ne' (by rw [honce s hs hs₀ ⟨hrI.1.trans hsI.1, hsI.2⟩])
  have hv := brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_gt g hf
    hdense x.property hr₀ hrc hrI.2.le ⟨hb, hrab.1⟩ fun s hs hs₀ hsI ↦
      hsI.2.ne (by rw [honce s hs hs₀ ⟨hsI.1, hsI.2.trans hrI.2⟩])
  have h₁ := h.manifoldMorseIndex_lt hf hp hr (Ne.symm hrp) hu
  have h₂ := h.manifoldMorseIndex_lt hf hr hq hrq hv
  exact ⟨by omega, by omega, hu, hv⟩

/-- **The points broken at one critical point are the pairs of rigid trajectories through it.**
Let the negative gradient of a Morse function `f` for `g` be Morse–Smale, let `p`, `q` be points
with `ind p = ind q + 2`, `c` levels dense in `(f q, f p)`, none of which is a critical value, and
`b < a` levels in `(f q, f p)` with every critical value of `(f q, f p)` in `(b, a)`. For a
critical point `r` with `ind r = ind q + 1`, the map sending a broken trajectory `x` from `p` to `q`
to its points on the levels `a` and `b` is a bijection from the broken trajectories broken at `r`
only onto `(W^u(p) ∩ W^s(r) ∩ f ⁻¹' {a}) × (W^u(r) ∩ W^s(q) ∩ f ⁻¹' {b})`.

Its inverse sends `(u, v)` to the record through the chain `p, r, q` and the points `u`, `v`
(`Flow.brokenRecordThrough`). Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.injOn_levelPoint_morseBrokenTrajectorySet` and
`TauCeti.IsAdaptedPseudoGradient.image_levelPoint_morseBrokenTrajectorySet` say the same of the
triples `(r, z₁, z₂)` that it takes as broken trajectories, rather than of the points of the space
of broken trajectories. -/
theorem IsMorseSmaleGradient.bijOn_brokenTrajectoryLevelPoint_of_breaks_eq_singleton
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p q r : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i)
    {a b : ℝ} (ha : a < f p) (hb : f q < b) (hba : b < a)
    (hab : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ∈ Ioo (f q) (f p) → f s ∈ Ioo b a)
    (hr : r ∈ criticalPoints 𝓘(ℝ, E) f)
    (hrk : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    BijOn (fun x : (negGradientFlow g hf).brokenTrajectorySpace f c p q ↦
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a,
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b))
      {x | negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r}}
      (((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
          f ⁻¹' {a}) ×ˢ
        ((negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {b})) := by
  have haI : a ∈ Icc (f q) (f p) := ⟨(hb.trans hba).le, ha.le⟩
  have hbI : b ∈ Icc (f q) (f p) := ⟨hb.le, (hba.trans ha).le⟩
  refine ⟨fun x hxr ↦ ?_, fun x hxr x' _ hxx' ↦ ?_, fun uv ⟨hu, hv⟩ ↦ ?_⟩
  · -- Into: the pieces lie on the right sets, and the points on their levels.
    obtain ⟨-, -, hu, hv⟩ :=
      h.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem hmorse hp hq hk hdense
        ha hb hab x hxr
    exact ⟨⟨hu, apply_brokenTrajectoryLevelPoint_negGradientFlow g hf x.property haI⟩,
      ⟨hv, apply_brokenTrajectoryLevelPoint_negGradientFlow g hf x.property hbI⟩⟩
  · -- Injective: two such points agree above `f r` by their points on `a`, and below `f r` by
    -- their points on `b`.
    obtain ⟨-, -, hu, hv⟩ :=
      h.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem hmorse hp hq hk hdense
        ha hb hab x hxr
    obtain ⟨hua, hvb⟩ := Prod.ext_iff.1 hxx'
    refine Subtype.ext (funext fun i ↦ ?_)
    rw [← brokenTrajectoryLevelPoint_negGradientFlow_apply_level g hf hdense x.property,
      ← brokenTrajectoryLevelPoint_negGradientFlow_apply_level g hf hdense x'.property]
    rcases (hc i r hr).lt_or_gt with hlt | hgt
    · exact brokenTrajectoryLevelPoint_negGradientFlow_eq_of_eq g hf hdense x.property
        x'.property hua hu ⟨hlt, i.property.2⟩
    · exact brokenTrajectoryLevelPoint_negGradientFlow_eq_of_eq g hf hdense x.property
        x'.property hvb hv ⟨i.property.1, hgt⟩
  · -- Onto: the record through the chain `p, r, q` and the points `u`, `v`.
    have hpr : p ≠ r := fun h ↦ by rw [h] at hk; omega
    have hrq : r ≠ q := fun h ↦ by rw [h] at hrk; omega
    have hpc := hp.mem_criticalPoints
    have hqc := hq.mem_criticalPoints
    set ch : Fin 3 → M := ![p, r, q]
    set z : Fin 2 → M := ![uv.1, uv.2]
    have hchc : ∀ j, ch j ∈ criticalPoints 𝓘(ℝ, E) f := by
      intro j; fin_cases j <;> assumption
    have hchne : ∀ s : Fin 2, ch s.castSucc ≠ ch s.succ := by
      intro s; fin_cases s
      exacts [hpr, hrq]
    have hz : ∀ s, z s ∈ (negGradientFlow g hf).unstableSet (ch s.castSucc) ∩
        (negGradientFlow g hf).stableSet (ch s.succ) := by
      intro s; fin_cases s
      exacts [hu.1, hv.1]
    have hch : ∀ i : c ⁻¹' Ioo (f (ch (Fin.last 2))) (f (ch 0)), ∀ j, c i ≠ f (ch j) := by
      intro i j
      fin_cases j
      exacts [i.property.2.ne, (hc i r hr).symm, i.property.1.ne']
    have hmem := Flow.brokenRecordThrough_mem_brokenTrajectorySpace (hf.continuous (n := 2))
      (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hchne
      (fun j ↦ negGradientFlow_eq_self g hf (hchc j)) hz hch
    refine ⟨⟨_, hmem⟩, ?_, Prod.ext ?_ ?_⟩
    · have hbr := negGradientBrokenTrajectoryBreaks_brokenRecordThrough g hf hchc hchne hz hdense
        hch
      exact hbr.trans (range_unique.trans rfl)
    · have := Flow.brokenTrajectoryLevelPoint_brokenRecordThrough_value_point
        (hf.continuous (n := 2)) (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hchne hdense
        (fun j ↦ negGradientFlow_eq_self g hf (hchc j)) hz hch 0
      have h0 : f (z 0) = a := hu.2
      rw [h0] at this
      exact this
    · have := Flow.brokenTrajectoryLevelPoint_brokenRecordThrough_value_point
        (hf.continuous (n := 2)) (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hchne hdense
        (fun j ↦ negGradientFlow_eq_self g hf (hchc j)) hz hch 1
      have h1 : f (z 1) = b := hv.2
      rw [h1] at this
      exact this

/-- **The broken points of a one-dimensional space of broken trajectories are the pairs of rigid
trajectories.** Under the hypotheses of
`IsMorseSmaleGradient.bijOn_brokenTrajectoryLevelPoint_of_breaks_eq_singleton`, the map sending a
pair `(r, x)`, with `x` a broken trajectory from `p` to `q` broken at `r` only, to `r` and the
points of `x` on the levels `a` and `b` is a bijection onto the triples `(r, u, v)` with `r` a
critical point of index `ind q + 1`, `u ∈ W^u(p) ∩ W^s(r) ∩ f ⁻¹' {a}` and
`v ∈ W^u(r) ∩ W^s(q) ∩ f ⁻¹' {b}`. By
`IsMorseSmaleGradient.bijOn_snd_setOf_negGradientBrokenTrajectoryBreaks_eq_singleton`, these
pairs are the points with a break of the space of broken trajectories, each with its break. -/
theorem IsMorseSmaleGradient.bijOn_break_brokenTrajectoryLevelPoint
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p q : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i)
    {a b : ℝ} (ha : a < f p) (hb : f q < b) (hba : b < a)
    (hab : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ∈ Ioo (f q) (f p) → f s ∈ Ioo b a) :
    BijOn (fun rx : M × (negGradientFlow g hf).brokenTrajectorySpace f c p q ↦
        (rx.1, (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) rx.2 a,
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) rx.2 b))
      {rx | negGradientBrokenTrajectoryBreaks g hf c p q
        (rx.2 : c ⁻¹' Ioo (f q) (f p) → M) = {rx.1}}
      {t | t.1 ∈ criticalPoints 𝓘(ℝ, E) f ∧
        manifoldMorseIndex 𝓘(ℝ, E) f t.1 = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
        t.2 ∈ ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet t.1 ∩
            f ⁻¹' {a}) ×ˢ
          ((negGradientFlow g hf).unstableSet t.1 ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {b})} := by
  have hbij (r : M) (hr : r ∈ criticalPoints 𝓘(ℝ, E) f)
      (hrk : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :=
    h.bijOn_brokenTrajectoryLevelPoint_of_breaks_eq_singleton (hf := hf) hmorse hp hq hk hdense hc
      ha hb hba hab hr hrk
  -- The break of a point broken once is a critical point of the middle index.
  have hbreak (r : M) (x : (negGradientFlow g hf).brokenTrajectorySpace f c p q)
      (hxr : negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r}) :
      r ∈ criticalPoints 𝓘(ℝ, E) f ∧
        manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 :=
    ⟨((mem_negGradientBrokenTrajectoryBreaks g hf).1 (hxr ▸ mem_singleton r)).1,
      (h.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem hmorse hp hq hk hdense
        ha hb hab x hxr).2.1⟩
  refine ⟨fun ⟨r, x⟩ hxr ↦ ?_, fun ⟨r, x⟩ hxr ⟨r', x'⟩ hx'r heq ↦ ?_,
    fun ⟨r, u, v⟩ ⟨hr, hrk, huv⟩ ↦ ?_⟩
  · obtain ⟨hr, hrk⟩ := hbreak r x hxr
    exact ⟨hr, hrk, (hbij r hr hrk).mapsTo hxr⟩
  · obtain rfl : r = r' := congrArg Prod.fst heq
    obtain ⟨hr, hrk⟩ := hbreak r x hxr
    exact Prod.ext rfl ((hbij r hr hrk).injOn hxr hx'r (congrArg Prod.snd heq))
  · obtain ⟨x, hxr, hx⟩ := (hbij r hr hrk).surjOn huv
    exact ⟨(r, x), hxr, Prod.ext rfl hx⟩

end SymplecticGeometry

end
