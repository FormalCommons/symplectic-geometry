/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
import Mathlib.Topology.Order.MonotoneConvergence
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Dynamics.Flow.Lyapunov
import SymplecticGeometry.Topology.Compactness.Compact

/-!
# Strict Lyapunov functions of a flow and their values along connecting orbits

Let `φ` be a flow of `ℝ` on a topological space and `g` a real function. The library calls `g` a
strict Lyapunov function of `φ` when it satisfies the two hypotheses
`hanti : ∀ y, Antitone fun t ↦ g (φ t y)` and
`hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y`: it never increases along an orbit, and an
orbit along which it is constant consists of a rest point. This file collects the elementary facts
about such functions, which need neither a compact space nor a metric; the breaking and
compactness of orbits are in `SymplecticGeometry/Dynamics/Flow/StrictLyapunov/Breaking.lean`.

* A function that strictly decreases along the orbit of each point that `φ` moves,
  `hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)`, satisfies both hypotheses,
  each orbit by the hypothesis for that orbit
  (`Flow.antitone_apply_of_strictAnti`, `Flow.apply_eq_self_of_forall_apply_eq_of_strictAnti`),
  and takes each value at most once on an orbit
  (`Flow.eq_of_mem_orbit_of_apply_eq_of_strictAnti`).
* If `g` is continuous at `p` and at `φ ε p`, antitone along the orbits near `p`, and
  `g (φ ε p) < g p`, then two points of one orbit near `p` are joined by a time of absolute value
  less than `ε`, however long the orbit runs between them
  (`Flow.exists_mem_nhds_forall_abs_lt_of_apply_mem`).
* Along an orbit from `a` to `b`, that is through a point `y` of `Wᵘ(a) ∩ Wˢ(b)`, a function
  antitone along the orbit of `y` and continuous at `a` and `b` takes values in `[g b, g a]`
  (`Flow.mem_Icc_of_mem_unstableSet_inter_stableSet_of_antitone`).
* On a `T₁` space, under `hanti` and `hrest`, an orbit from `a` to `b` is a rest point if
  `g a ≤ g b` (`Flow.eq_of_mem_unstableSet_inter_stableSet_of_le`); so an orbit from a point to
  itself is that point, and `g b < g a` along an orbit from `a` to `b ≠ a`
  (`Flow.lt_of_mem_unstableSet_inter_stableSet_of_antitone`).
* Under `hstrict`, `g` decreases strictly along an orbit from `a` to `b ≠ a`
  (`Flow.strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet`), and, if it is continuous at
  `a` and `b`, takes there only values strictly between `g b` and `g a`
  (`Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet`), by Mathlib's `StrictAnti.lt_of_tendsto`
  and `StrictAnti.gt_of_tendsto`.
* On a `T₁` space, under `hstrict`, if `g` is continuous at `a`, the only point of `Wᵘ(a)` at a
  level at least `g a`, and the only point of `Wˢ(a)` at a level at most `g a`, is `a`
  (`Flow.eq_of_mem_unstableSet_of_le`, `Flow.eq_of_mem_stableSet_of_le`); so a point of `Wᵘ(a)`
  other than `a` lies strictly below `a`, and a point of `Wˢ(a)` other than `a` strictly above it
  (`Flow.lt_of_mem_unstableSet_of_ne`, `Flow.lt_of_mem_stableSet_of_ne`).
* If `g` is continuous and strictly decreasing along the orbit of each point that `φ` moves, and
  `c` is a level strictly between `g b` and `g a`, the orbit of a point `y` of `Wᵘ(a) ∩ Wˢ(b)`
  meets `c`, and the points where orbits passing near `y` meet `c` converge to such a point
  (`Flow.exists_tendsto_flow_of_mem_unstableSet_inter_stableSet`). No separation axiom is needed:
  the level shows that `φ` moves `y`.
* If `g` is continuous and decreases strictly along the forward orbits of a compact set `C` on
  the level `c₃`, then for `c < c₃` some time `T > 0` carries `C` into `{c < g < c₁}`, for a level
  `c₁` strictly between `c` and `c₃` (`Flow.exists_pos_exists_forall_apply_mem_Ioo`).

The strict decrease along a connecting orbit follows the proof of Tau Ceti's
`strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet`, in the namespace
`TauCeti.IsBottAdaptedPseudoGradient` (`TauCeti/Geometry/Manifold/Morse/Bott/LevelCrossing.lean`),
for any flow and a function that decreases strictly off the rest points in place of an adapted
pseudo-gradient. The comparison of the values at the ends of a connecting orbit adapts the proof
of Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.eq_of_mem_unstableSet_inter_stableSet` to any flow
with a strict Lyapunov function. The short descent from a level follows the proof of Tau Ceti's
`TauCeti.exists_pos_exists_forall_value_negativeGradientFlow_mem_Ioo`
(`TauCeti/Analysis/Calculus/Morse/CompactSublevel.lean`), for any flow and a function that
decreases strictly along the orbits of `C` in place of the negative gradient flow. The convergence
of level crossings along a connecting orbit generalizes Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_flow_of_tendsto`
(`TauCeti/Geometry/Manifold/Morse/Stable/LevelSlice.lean`) from the flow of an adapted
pseudo-gradient of a Morse function to any flow with a continuous strict Lyapunov function, and
follows its proof, with `Flow.tendsto_flow_of_tendsto_flow` for the convergence.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Filter Set Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α] {φ : Flow ℝ α} {g : α → ℝ}

/-! ### Strict decrease off the rest points -/

section Strict

/-- **A function strictly decreasing off the rest points never increases along the orbits.** If
`g` strictly decreases along the orbit of `y` whenever `φ` moves `y`, then `g` is antitone along
the orbit of `y`: off a rest point by the hypothesis, and at a rest point because `g` is constant
along its orbit. -/
theorem antitone_apply_of_strictAnti {y : α}
    (hstrict : (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)) :
    Antitone fun t ↦ g (φ t y) := by
  by_cases hmove : ∃ t, φ t y ≠ y
  · exact (hstrict hmove).antitone
  · push Not at hmove
    exact fun s t _ ↦ by simp only [hmove, le_refl]

/-- **A function strictly decreasing off the rest points is constant only along rest points.** If
`g` strictly decreases along the orbit of `y` whenever `φ` moves `y`, and `g` is constant along
the orbit of `y`, then `y` is a rest point. -/
theorem apply_eq_self_of_forall_apply_eq_of_strictAnti {y : α}
    (hstrict : (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y))
    (hy : ∀ t, g (φ t y) = g y) (t : ℝ) : φ t y = y := by
  by_contra hne
  exact zero_ne_one ((hstrict ⟨t, hne⟩).injective (by simp only [hy]))

/-- **A function strictly decreasing off the rest points takes each value at most once on an
orbit.** If `g` strictly decreases along the orbit of `z` whenever `φ` moves `z`, then two points
of the orbit of `z` with the same value of `g` are equal. -/
theorem eq_of_mem_orbit_of_apply_eq_of_strictAnti {z p q : α}
    (hstrict : (∃ t, φ t z ≠ z) → StrictAnti fun t ↦ g (φ t z)) (hp : p ∈ φ.orbit z)
    (hq : q ∈ φ.orbit z) (h : g p = g q) : p = q := by
  obtain ⟨s, rfl⟩ := (mem_orbit_iff _).1 hp
  obtain ⟨t, rfl⟩ := (mem_orbit_iff _).1 hq
  by_cases hmove : ∃ u, φ u z ≠ z
  · rw [(hstrict hmove).injective h]
  · push Not at hmove
    rw [hmove s, hmove t]

end Strict

/-! ### Orbits do not come back near a point where the function drops -/

/-- **An orbit does not leave a small neighbourhood and come back.** Let `ε` be a time such that
`g (φ ε p) < g p`, and `g` continuous at `p` and at `φ ε p`. If `g` is antitone along the orbits
of the points near `p`, then `p` has a neighbourhood `V` such that, whenever both `x` and
`φ t x` lie in `V`, the time `t`, which is not assumed small, satisfies `|t| < ε`. -/
theorem exists_mem_nhds_forall_abs_lt_of_apply_mem {p : α} {ε : ℝ} (hgp : ContinuousAt g p)
    (hgε : ContinuousAt g (φ ε p)) (hp : g (φ ε p) < g p)
    (hanti : ∀ᶠ y in 𝓝 p, Antitone fun t ↦ g (φ t y)) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ t, φ t x ∈ V → |t| < ε := by
  obtain ⟨c, hc₀, hc⟩ : ∃ c, 0 < c ∧ g (φ ε p) < g p - c :=
    ⟨(g p - g (φ ε p)) / 2, by linarith, by linarith⟩
  -- Near `p`, `g` stays above `g p - c` and `g ∘ φ ε` below it.
  have h₁ : ∀ᶠ y in 𝓝 p, g p - c < g y :=
    hgp.eventually (lt_mem_nhds (by linarith))
  have h₂ : ∀ᶠ y in 𝓝 p, g (φ ε y) < g p - c :=
    (hgε.comp (φ.continuous continuous_const continuous_id).continuousAt).eventually
      (gt_mem_nhds (by simp only [Function.comp_apply]; linarith))
  refine ⟨_, h₁.and (h₂.and hanti), fun x hx t htx ↦ ?_⟩
  -- From a point of the neighbourhood, a time `s ≥ ε` leads below `g p - c`.
  have hfar {y : α} (hy : g (φ ε y) < g p - c ∧ Antitone fun t ↦ g (φ t y)) {s : ℝ}
      (hs : ε ≤ s) : g (φ s y) < g p - c :=
    (hy.2 hs).trans_lt hy.1
  rw [abs_lt]
  constructor
  · -- Going back from `φ t x` by `-t ≥ ε` would lead to `x` below `g p - c`.
    by_contra! ht
    have := hfar htx.2 (le_neg_of_le_neg ht)
    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at this
    exact this.not_gt hx.1
  · by_contra! ht
    exact (hfar hx.2 ht).not_gt htx.1

/-! ### A short descent from a level -/

/-- **A compact part of a level descends, but not far in a short time.** Let `g` be continuous,
`C` a compact set on the level `c₃` of `g`, along whose forward orbits `g` decreases strictly, and
`c < c₃`. There are a time `T > 0` and a level `c₁` with `c < c₁ < c₃` such that `φ T` carries
every point of `C` to a point where `g` takes a value strictly between `c` and `c₁`. -/
theorem exists_pos_exists_forall_apply_mem_Ioo (hg : Continuous g) {C : Set α} (hC : IsCompact C)
    {c c₃ : ℝ} (hc : c < c₃) (hCc : ∀ x ∈ C, g x = c₃)
    (hlt : ∀ x ∈ C, ∀ t > 0, g (φ t x) < g x) :
    ∃ T > 0, ∃ c₁, c < c₁ ∧ c₁ < c₃ ∧ ∀ x ∈ C, g (φ T x) ∈ Ioo c c₁ := by
  have hcont : Continuous fun z : ℝ × α ↦ g (φ z.1 z.2) := hg.comp φ.cont'
  -- For a short time the points of `C` stay above the level `c`.
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ C, c < g (φ t x) :=
    (hC.isOpen_setOfPred_forall_prodMk_mem (isOpen_lt continuous_const hcont)).mem_nhds
      fun x hx ↦ by simpa [hCc x hx] using hc
  obtain ⟨T, hTC, hT⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hlt' : ∀ x ∈ C, g (φ T x) < c₃ := fun x hx ↦ hCc x hx ▸ hlt x hx T hT
  obtain rfl | hne := C.eq_empty_or_nonempty
  · exact ⟨T, hT, (c + c₃) / 2, by linarith, by linarith, by simp⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hC.exists_isMaxOn hne
    (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hmax' : ∀ x ∈ C, g (φ T x) ≤ g (φ T x₀) := fun x hx ↦ hmax hx
  refine ⟨T, hT, (g (φ T x₀) + c₃) / 2, ?_, ?_, fun x hx ↦ ⟨hTC x hx, ?_⟩⟩
  · linarith [hTC x₀ hx₀, hlt' x₀ hx₀]
  · linarith [hlt' x₀ hx₀]
  · linarith [hlt' x₀ hx₀, hmax' x hx]

/-! ### Values along a connecting orbit -/

/-- **Connecting orbits lie between the values of their ends.** If `g` is antitone along the orbit
of a point `y` of `Wᵘ(a) ∩ Wˢ(b)` and continuous at `a` and `b`, then `g b ≤ g y ≤ g a`. -/
theorem mem_Icc_of_mem_unstableSet_inter_stableSet_of_antitone {a b y : α}
    (hy : y ∈ φ.unstableSet a ∩ φ.stableSet b) (ha : ContinuousAt g a) (hb : ContinuousAt g b)
    (hanti : Antitone fun t ↦ g (φ t y)) : g y ∈ Icc (g b) (g a) :=
  ⟨le_of_mem_stableSet_of_antitone hy.2 hb hanti, le_of_mem_unstableSet_of_antitone hy.1 ha hanti⟩

section Order

variable [T1Space α]

/-- **An orbit from `a` to `b` with `g a ≤ g b` is a rest point.** Let `g` be continuous at `a` and
at `b`, antitone along the orbits, and constant only along the orbits of rest points. If the orbit
of `y` converges to `a` in backward time and to `b` in forward time, and `g a ≤ g b`, then
`y = a` and `y = b`. -/
theorem eq_of_mem_unstableSet_inter_stableSet_of_le {a b y : α} (hga : ContinuousAt g a)
    (hgb : ContinuousAt g b) (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y)
    (hy : y ∈ unstableSet φ a ∩ stableSet φ b) (hab : g a ≤ g b) : y = a ∧ y = b := by
  have hle_a (t : ℝ) : g (φ t y) ≤ g a :=
    le_of_mem_unstableSet_of_antitone ((apply_mem_unstableSet_iff φ t).2 hy.1) hga (hanti _)
  have hle_b (t : ℝ) : g b ≤ g (φ t y) :=
    le_of_mem_stableSet_of_antitone ((apply_mem_stableSet_iff φ t).2 hy.2) hgb (hanti _)
  have hy0 (t : ℝ) : g (φ t y) = g (φ 0 y) :=
    le_antisymm ((hle_a t).trans (hab.trans (hle_b 0))) ((hle_a 0).trans (hab.trans (hle_b t)))
  have hfix := hrest y fun t ↦ by rw [hy0 t, map_zero_apply]
  exact ⟨eq_of_mem_unstableSet hfix hy.1, eq_of_mem_stableSet hfix hy.2⟩

/-- **An orbit from a point back to itself is that point.** If `g` is continuous at `x`, antitone
along the orbits and constant only along the orbits of rest points, and the orbit of `y` converges
to `x` in backward and in forward time, then `y = x`. -/
theorem eq_of_mem_unstableSet_inter_stableSet_of_antitone {x y : α} (hg : ContinuousAt g x)
    (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y)
    (hy : y ∈ unstableSet φ x ∩ stableSet φ x) : y = x :=
  (eq_of_mem_unstableSet_inter_stableSet_of_le hg hg hanti hrest hy le_rfl).1

/-- **`g` drops strictly along an orbit between distinct points.** If `g` is continuous at `a` and
at `b`, antitone along the orbits and constant only along the orbits of rest points, and the orbit
of `y` converges to `a` in backward time and to `b ≠ a` in forward time, then `g b < g a`. -/
theorem lt_of_mem_unstableSet_inter_stableSet_of_antitone {a b y : α} (hab : a ≠ b)
    (hga : ContinuousAt g a) (hgb : ContinuousAt g b) (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y)
    (hy : y ∈ unstableSet φ a ∩ stableSet φ b) : g b < g a :=
  lt_of_not_ge fun h ↦ hab <| by
    obtain ⟨ha, hb⟩ := eq_of_mem_unstableSet_inter_stableSet_of_le hga hgb hanti hrest hy h
    exact ha.symm.trans hb

/-- **A function strictly decreasing off the rest points decreases strictly along a connecting
orbit.** Let `g` strictly decrease along the orbit of every point that the flow `φ` moves. Then
`g` strictly decreases along the orbit of a point of `Wᵘ(a) ∩ Wˢ(b)` with `a ≠ b`. -/
theorem strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet {a b x : α}
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)) (hab : a ≠ b)
    (hx : x ∈ unstableSet φ a ∩ stableSet φ b) : StrictAnti fun t ↦ g (φ t x) := by
  refine hstrict x (not_forall.1 fun hfix ↦ hab ?_)
  -- A rest point is the limit of its own orbit in both directions of time.
  exact eq_of_mem_unstableSet_inter_stableSet_of_forall_eq hfix hx

/-- **A connecting orbit lies strictly between the values at its ends.** Let `g` strictly decrease
along the orbit of every point that the flow `φ` moves, and be continuous at `a` and `b`. Then a
point `x` of `Wᵘ(a) ∩ Wˢ(b)` with `a ≠ b` satisfies `g b < g x < g a`.

The hypotheses of `Flow.lt_of_mem_unstableSet_inter_stableSet_of_antitone` give `g b < g a` but
not these strict bounds, since they allow `g` to be constant on a half-orbit. -/
theorem mem_Ioo_of_mem_unstableSet_inter_stableSet {a b x : α}
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)) (hga : ContinuousAt g a)
    (hgb : ContinuousAt g b) (hab : a ≠ b) (hx : x ∈ unstableSet φ a ∩ stableSet φ b) :
    g x ∈ Ioo (g b) (g a) := by
  have hanti := strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict hab hx
  exact ⟨by simpa only [map_zero_apply] using
      hanti.lt_of_tendsto (hgb.tendsto.comp (mem_stableSet.1 hx.2)) 0,
    by simpa only [map_zero_apply] using
      hanti.gt_of_tendsto (hga.tendsto.comp (mem_unstableSet.1 hx.1)) 0⟩

/-- **A point of `Wᵘ(a)` at a level at least `g a` is `a`.** Let `g` strictly decrease along the
orbit of every point that `φ` moves, and be continuous at `a`. A point `z` of the unstable set of
`a` with `g a ≤ g z` is `a`. -/
theorem eq_of_mem_unstableSet_of_le {a z : α}
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)) (hga : ContinuousAt g a)
    (hz : z ∈ φ.unstableSet a) (hle : g a ≤ g z) : z = a := by
  by_contra hne
  have hmove : ∃ t, φ t z ≠ z := by
    by_contra! h
    exact hne (eq_of_mem_unstableSet h hz)
  have h1 := hstrict z hmove (neg_lt_zero.2 zero_lt_one)
  have h2 := le_of_mem_unstableSet_of_antitone ((apply_mem_unstableSet_iff _ (-1)).2 hz) hga
    (antitone_apply_of_strictAnti (hstrict _))
  simp only [map_zero_apply] at h1
  linarith

/-- **A point of `Wˢ(a)` at a level at most `g a` is `a`.** Let `g` strictly decrease along the
orbit of every point that `φ` moves, and be continuous at `a`. A point `z` of the stable set of
`a` with `g z ≤ g a` is `a`. -/
theorem eq_of_mem_stableSet_of_le {a z : α}
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)) (hga : ContinuousAt g a)
    (hz : z ∈ φ.stableSet a) (hle : g z ≤ g a) : z = a := by
  by_contra hne
  have hmove : ∃ t, φ t z ≠ z := by
    by_contra! h
    exact hne (eq_of_mem_stableSet h hz)
  have h1 := hstrict z hmove zero_lt_one
  have h2 := le_of_mem_stableSet_of_antitone ((apply_mem_stableSet_iff _ 1).2 hz) hga
    (antitone_apply_of_strictAnti (hstrict _))
  simp only [map_zero_apply] at h1
  linarith

/-- **A point of `Wᵘ(a)` other than `a` lies strictly below `a`.** Let `g` strictly decrease along
the orbit of every point that `φ` moves, and be continuous at `a`. A point `z ≠ a` of the unstable
set of `a` satisfies `g z < g a`. -/
theorem lt_of_mem_unstableSet_of_ne {a z : α}
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)) (hga : ContinuousAt g a)
    (hz : z ∈ φ.unstableSet a) (hne : z ≠ a) : g z < g a :=
  lt_of_not_ge fun h ↦ hne (eq_of_mem_unstableSet_of_le hstrict hga hz h)

/-- **A point of `Wˢ(a)` other than `a` lies strictly above `a`.** Let `g` strictly decrease along
the orbit of every point that `φ` moves, and be continuous at `a`. A point `z ≠ a` of the stable
set of `a` satisfies `g a < g z`. -/
theorem lt_of_mem_stableSet_of_ne {a z : α}
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)) (hga : ContinuousAt g a)
    (hz : z ∈ φ.stableSet a) (hne : z ≠ a) : g a < g z :=
  lt_of_not_ge fun h ↦ hne (eq_of_mem_stableSet_of_le hstrict hga hz h)

end Order

/-! ### Level crossings along a connecting orbit -/

/-- **Level crossings converge along orbits converging to a point of a connecting orbit.** Let `g`
be continuous and strictly decreasing along the orbit of each point that `φ` moves, `y` a point of
`Wᵘ(a) ∩ Wˢ(b)` and `c` a level strictly between `g b` and `g a`. If the orbits of the points
`w i` pass, at the times `s i`, through points tending to `y`, and meet the level `c` at the times
`τ i`, then the points `φ (τ i) (w i)` tend to a point where the orbit of `y` meets the level `c`.

This is Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_flow_of_tendsto` for any flow
with a continuous strict Lyapunov function, with points of orbits tending to `y` in place of points
tending to `y`. -/
theorem exists_tendsto_flow_of_mem_unstableSet_inter_stableSet {ι : Type*} {l : Filter ι}
    (hg : Continuous g) (hstrict : ∀ x, (∃ t, φ t x ≠ x) → StrictAnti fun t ↦ g (φ t x))
    {a b y : α} (hy : y ∈ unstableSet φ a ∩ stableSet φ b) {c : ℝ} (hc : c ∈ Ioo (g b) (g a))
    {w : ι → α} {s τ : ι → ℝ} (hw : Tendsto (fun i ↦ φ (s i) (w i)) l (𝓝 y))
    (hτ : ∀ i, g (φ (τ i) (w i)) = c) :
    ∃ σ : ℝ, g (φ σ y) = c ∧ Tendsto (fun i ↦ φ (τ i) (w i)) l (𝓝 (φ σ y)) := by
  -- The flow moves `y`: along a rest point, `g` would be constant, with limits `g a` and `g b`.
  have hmove : ∃ t, φ t y ≠ y := by
    by_contra! hfix
    have ha := hg.continuousAt.tendsto.comp (mem_unstableSet.mp hy.1)
    have hb := hg.continuousAt.tendsto.comp (mem_stableSet.mp hy.2)
    simp only [Function.comp_def, hfix] at ha hb
    linarith [hc.1, hc.2, tendsto_nhds_unique tendsto_const_nhds ha,
      tendsto_nhds_unique tendsto_const_nhds hb]
  obtain ⟨σ, hσ⟩ := exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hg.comp (φ.continuous_eval_const _)) hg.continuousAt hg.continuousAt hy
    ⟨hc.1, hc.2⟩
  exact ⟨σ, hσ, tendsto_flow_of_tendsto_flow hg (fun y ↦ antitone_apply_of_strictAnti (hstrict y))
    (hstrict y hmove) hσ hw hτ⟩

end Flow

end
