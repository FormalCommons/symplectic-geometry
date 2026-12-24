/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# The gluing through several boxes: the points of a chain on given levels

A chain `c : Chains M n` of `SymplecticGeometry.BoxChainData` runs along orbits of the negative
gradient flow: the orbit of its first point, and in each box the orbits of the entrance and the
exit point of its piece, which are one orbit when the piece does not break and pass near the
critical point of the box otherwise. This file collects these orbits, together with the critical
points of the boxes, into one set of points, and picks on each level of a family of levels a
point of that set. The family has the type of the records of `Flow.brokenTrajectorySpace`; where
the set meets a level in a single point, the value on that level is that point.

## Main definitions

* `SymplecticGeometry.BoxChainData.chainOrbits`: the points of the orbits that a chain runs
  along, and the critical points of its boxes.
* `SymplecticGeometry.BoxChainData.chainLevelPoints`: for levels `lv : ι → ℝ` and `a b : ℝ`, the
  family on `lv ⁻¹' Ioo a b` whose value at `i` is a point of `chainOrbits` on the level `lv i`,
  chosen by `Classical.epsilon`.

## Main results

* `SymplecticGeometry.BoxChainData.chainLevelPoints_mem_chainOrbits` and
  `SymplecticGeometry.BoxChainData.apply_chainLevelPoints`: if some point of `chainOrbits` lies
  on the level `lv i`, the value at `i` is such a point.
* `SymplecticGeometry.BoxChainData.chainLevelPoints_eq`: if moreover only one point of
  `chainOrbits` lies on that level, the value is that point.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- **An orbit of the negative gradient flow meets a level at most once.** Two points of one orbit
of the negative gradient flow of `f` with the same value of `f` are equal: `f` strictly decreases
along an orbit that is not a rest point. -/
theorem eq_of_mem_orbit_negGradientFlow_of_apply_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {z p q : M} (hp : p ∈ (negGradientFlow g hf).orbit z)
    (hq : q ∈ (negGradientFlow g hf).orbit z) (h : f p = f q) : p = q := by
  obtain ⟨s, rfl⟩ := (Flow.mem_orbit_iff _).1 hp
  obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hq
  by_cases hmove : ∃ u, negGradientFlow g hf u z ≠ z
  · rw [(strictAnti_negGradientFlow g hf hmove).injective h]
  · push Not at hmove
    rw [hmove s, hmove t]

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf) {n : ℕ}

/-- **The points of the orbits that a chain runs along.** For a chain `c` through `n` boxes, the
orbit of its first point `c.1` under the negative gradient flow, the orbits of the entrance points
`(c.2.2 j).1` and of the exit points `(c.2.2 j).2` of its pieces, and the critical points
`D.c (j + 1)` of its boxes. -/
noncomputable def chainOrbits (c : Chains M n) : Set M :=
  (negGradientFlow g hf).orbit c.1 ∪
    ⋃ j : Fin n, ((negGradientFlow g hf).orbit (c.2.2 j).1 ∪
      (negGradientFlow g hf).orbit (c.2.2 j).2 ∪ {D.c (j + 1)})

theorem chainOrbits_def (c : Chains M n) :
    D.chainOrbits c = (negGradientFlow g hf).orbit c.1 ∪
      ⋃ j : Fin n, ((negGradientFlow g hf).orbit (c.2.2 j).1 ∪
        (negGradientFlow g hf).orbit (c.2.2 j).2 ∪ {D.c (j + 1)}) :=
  (rfl)

/-- A point lies in `BoxChainData.chainOrbits` if and only if it is on the orbit of the first
point of the chain, on the orbit of an entrance or an exit point of one of its pieces, or the
critical point of one of its boxes. -/
theorem mem_chainOrbits_iff {c : Chains M n} {m : M} :
    m ∈ D.chainOrbits c ↔ (∃ t, negGradientFlow g hf t c.1 = m) ∨
      ∃ j : Fin n, (∃ t, negGradientFlow g hf t (c.2.2 j).1 = m) ∨
        (∃ t, negGradientFlow g hf t (c.2.2 j).2 = m) ∨ m = D.c (j + 1) := by
  simp only [chainOrbits_def, mem_union, mem_iUnion, mem_singleton_iff, Flow.mem_orbit_iff,
    or_assoc]

theorem negGradientFlow_fst_mem_chainOrbits (c : Chains M n) (t : ℝ) :
    negGradientFlow g hf t c.1 ∈ D.chainOrbits c :=
  (D.mem_chainOrbits_iff).2 (Or.inl ⟨t, rfl⟩)

theorem negGradientFlow_entrance_mem_chainOrbits (c : Chains M n) (j : Fin n) (t : ℝ) :
    negGradientFlow g hf t (c.2.2 j).1 ∈ D.chainOrbits c :=
  (D.mem_chainOrbits_iff).2 (Or.inr ⟨j, Or.inl ⟨t, rfl⟩⟩)

theorem negGradientFlow_exit_mem_chainOrbits (c : Chains M n) (j : Fin n) (t : ℝ) :
    negGradientFlow g hf t (c.2.2 j).2 ∈ D.chainOrbits c :=
  (D.mem_chainOrbits_iff).2 (Or.inr ⟨j, Or.inr (Or.inl ⟨t, rfl⟩)⟩)

theorem c_mem_chainOrbits (c : Chains M n) (j : Fin n) : D.c (j + 1) ∈ D.chainOrbits c :=
  (D.mem_chainOrbits_iff).2 (Or.inr ⟨j, Or.inr (Or.inr rfl)⟩)

theorem fst_mem_chainOrbits (c : Chains M n) : c.1 ∈ D.chainOrbits c := by
  simpa using D.negGradientFlow_fst_mem_chainOrbits c 0

theorem entrance_mem_chainOrbits (c : Chains M n) (j : Fin n) :
    (c.2.2 j).1 ∈ D.chainOrbits c := by
  simpa using D.negGradientFlow_entrance_mem_chainOrbits c j 0

theorem exit_mem_chainOrbits (c : Chains M n) (j : Fin n) :
    (c.2.2 j).2 ∈ D.chainOrbits c := by
  simpa using D.negGradientFlow_exit_mem_chainOrbits c j 0

/-- The orbits that a chain runs along are invariant under the negative gradient flow, when the
points `D.c (j + 1)` of its boxes are critical points of `f`. -/
theorem isInvariant_chainOrbits {c : Chains M n}
    (hc : ∀ j : Fin n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) :
    IsInvariant (negGradientFlow g hf) (D.chainOrbits c) := fun t ↦
  ((Flow.isInvariant_orbit _ _ t).union_union <| mapsTo_iUnion_iUnion fun j ↦
    ((Flow.isInvariant_orbit _ _ t).union_union (Flow.isInvariant_orbit _ _ t)).union_union
      (by simp [MapsTo, negGradientFlow_eq_self g hf (hc j)]))

/-- **The points of a chain on given levels.** For a chain `c` through `n` boxes, levels
`lv : ι → ℝ` and `a b : ℝ`, the family on the levels in `Ioo a b` (of the type of the points of
`Flow.brokenTrajectorySpace` for `a = f y` and `b = f x`) whose value at `i` is a point of
`BoxChainData.chainOrbits` on the level `lv i`, chosen by `Classical.epsilon`. It is such a point
whenever there is one (`BoxChainData.chainLevelPoints_mem_chainOrbits`,
`BoxChainData.apply_chainLevelPoints`), and it is meaningful only then. -/
noncomputable def chainLevelPoints {ι : Type*} (c : Chains M n) (lv : ι → ℝ) (a b : ℝ) :
    lv ⁻¹' Ioo a b → M :=
  fun i ↦ @Classical.epsilon M ⟨c.1⟩ fun m ↦ m ∈ D.chainOrbits c ∧ f m = lv i

variable {ι : Type*}

theorem chainLevelPoints_def (c : Chains M n) (lv : ι → ℝ) (a b : ℝ) :
    D.chainLevelPoints c lv a b =
      fun i : lv ⁻¹' Ioo a b ↦
        @Classical.epsilon M ⟨c.1⟩ fun m ↦ m ∈ D.chainOrbits c ∧ f m = lv i :=
  (rfl)

variable {c : Chains M n} {lv : ι → ℝ} {a b : ℝ} {i : lv ⁻¹' Ioo a b}

/-- If some point of the orbits that a chain runs along lies on the level `lv i`, the point of the
chain at `i` is a point of those orbits on that level. -/
theorem chainLevelPoints_spec (h : ∃ m ∈ D.chainOrbits c, f m = lv i) :
    D.chainLevelPoints c lv a b i ∈ D.chainOrbits c ∧ f (D.chainLevelPoints c lv a b i) = lv i := by
  rw [chainLevelPoints_def]
  obtain ⟨m, hm, hfm⟩ := h
  exact Classical.epsilon_spec (p := fun m ↦ m ∈ D.chainOrbits c ∧ f m = lv i) ⟨m, hm, hfm⟩

/-- If some point of the orbits that a chain runs along lies on the level `lv i`, the point of the
chain at `i` lies on those orbits. -/
theorem chainLevelPoints_mem_chainOrbits (h : ∃ m ∈ D.chainOrbits c, f m = lv i) :
    D.chainLevelPoints c lv a b i ∈ D.chainOrbits c :=
  (D.chainLevelPoints_spec h).1

/-- If some point of the orbits that a chain runs along lies on the level `lv i`, the point of the
chain at `i` lies on that level. -/
theorem apply_chainLevelPoints (h : ∃ m ∈ D.chainOrbits c, f m = lv i) :
    f (D.chainLevelPoints c lv a b i) = lv i :=
  (D.chainLevelPoints_spec h).2

/-- If `m` is the only point of the orbits that a chain runs along on the level `lv i`, the point
of the chain at `i` is `m`. -/
theorem chainLevelPoints_eq {m : M} (hm : m ∈ D.chainOrbits c) (hfm : f m = lv i)
    (huniq : ∀ m' ∈ D.chainOrbits c, f m' = lv i → m' = m) :
    D.chainLevelPoints c lv a b i = m :=
  huniq _ (D.chainLevelPoints_mem_chainOrbits ⟨m, hm, hfm⟩)
    (D.apply_chainLevelPoints ⟨m, hm, hfm⟩)

/-- **The point of a chain on a level, along a broken trajectory.** Let the points of a chain `c`
through `n + 1` boxes lie on orbits `O 0, …, O (n + 1)` of the negative gradient flow: its first
point and the entrance point of box `j` on the orbit of `O j`, the exit point of box `j` on that
of `O (j + 1)`. Let these orbits run between the points `D.c k` of the boxes, in order: `O 0`
tends to `D.c 1` in forward time, `O k` runs from `D.c k` to `D.c (k + 1) ≠ D.c k` for
`1 ≤ k ≤ n`, and `O (n + 1)` comes from `D.c (n + 1)` in backward time. Then on a level `lv i`
that is none of the values `f (D.c k)`, `1 ≤ k ≤ n + 1`, the point of the chain at `i` is the
point `m` of any of these orbits on that level. -/
theorem chainLevelPoints_eq_of_mem_orbit {c : Chains M (n + 1)} {O : ℕ → M}
    (hfst : c.1 ∈ (negGradientFlow g hf).orbit (O 0))
    (hent : ∀ j : Fin (n + 1), (c.2.2 j).1 ∈ (negGradientFlow g hf).orbit (O j))
    (hexit : ∀ j : Fin (n + 1), (c.2.2 j).2 ∈ (negGradientFlow g hf).orbit (O (j + 1)))
    (hO₀ : O 0 ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hO : ∀ k, 1 ≤ k → k ≤ n → O k ∈ (negGradientFlow g hf).unstableSet (D.c k) ∩
      (negGradientFlow g hf).stableSet (D.c (k + 1)))
    (hOn : O (n + 1) ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    (hcc : ∀ k, 1 ≤ k → k ≤ n → D.c k ≠ D.c (k + 1))
    (hlv : ∀ k, 1 ≤ k → k ≤ n + 1 → lv i ≠ f (D.c k)) {k : ℕ} (hk : k ≤ n + 1) {m : M}
    (hm : m ∈ (negGradientFlow g hf).orbit (O k)) (hfm : f m = lv i) :
    D.chainLevelPoints c lv a b i = m := by
  set φ := negGradientFlow g hf
  have hanti : ∀ p, Antitone fun t ↦ f (φ t p) := antitone_negGradientFlow g hf
  have hcont : ∀ p, ContinuousAt f p := fun _ ↦ hf.continuous.continuousAt
  have horb {p z : M} (t : ℝ) (hp : p ∈ φ.orbit z) : φ t p ∈ φ.orbit z :=
    Flow.isInvariant_orbit _ _ t hp
  have hsymm {q z p : M} (hq : q ∈ φ.orbit z) (hp : p ∈ φ.orbit z) : p ∈ φ.orbit q := by
    obtain ⟨s, rfl⟩ := (Flow.mem_orbit_iff _).1 hq
    obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hp
    exact (Flow.mem_orbit_iff _).2 ⟨t - s, by rw [← Flow.map_add, sub_add_cancel]⟩
  -- Along an orbit, `f` lies above the limit in forward time and below that in backward time.
  have hst {z p q : M} (hz : z ∈ φ.stableSet q) (hp : p ∈ φ.orbit z) : f q ≤ f p := by
    obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hp
    exact Flow.le_of_mem_stableSet_of_antitone ((Flow.apply_mem_stableSet_iff φ t).2 hz)
      (hcont _) (hanti _)
  have hun {z p q : M} (hz : z ∈ φ.unstableSet q) (hp : p ∈ φ.orbit z) : f p ≤ f q := by
    obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hp
    exact Flow.le_of_mem_unstableSet_of_antitone ((Flow.apply_mem_unstableSet_iff φ t).2 hz)
      (hcont _) (hanti _)
  -- The orbit of `O k` meets the level `lv i` only between `f (D.c (k + 1))` and `f (D.c k)`.
  have hband : ∀ k ≤ n + 1, ∀ p ∈ φ.orbit (O k), f p = lv i →
      (1 ≤ k → lv i < f (D.c k)) ∧ (k ≤ n → f (D.c (k + 1)) < lv i) := by
    intro k hk p hp hfp
    rw [← hfp]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact ⟨by omega, fun _ ↦ (hst hO₀ hp).lt_of_ne fun h ↦
        hlv 1 le_rfl (by omega) (hfp.symm.trans h.symm)⟩
    rcases hk.lt_or_eq with hkn | rfl
    · obtain ⟨hu, hs⟩ := hO k hk1 (by omega)
      exact ⟨fun _ ↦ (hun hu hp).lt_of_ne fun h ↦ hlv k hk1 hk (hfp.symm.trans h),
        fun _ ↦ (hst hs hp).lt_of_ne fun h ↦
          hlv (k + 1) (by omega) (by omega) (hfp.symm.trans h.symm)⟩
    · exact ⟨fun _ ↦ (hun hOn hp).lt_of_ne fun h ↦ hlv (n + 1) (by omega) le_rfl
        (hfp.symm.trans h), fun h ↦ absurd h (by omega)⟩
  -- The values `f (D.c k)` decrease with `k`.
  have hdec : ∀ k, 1 ≤ k → k ≤ n → f (D.c (k + 1)) < f (D.c k) := fun k hk1 hkn ↦
    Flow.lt_of_mem_unstableSet_inter_stableSet_of_antitone (hcc k hk1 hkn) (hcont _) (hcont _)
      hanti (fun _ hy t ↦ Flow.apply_eq_self_of_forall_apply_eq_of_strictAnti
        (strictAnti_negGradientFlow g hf) hy t) (hO k hk1 hkn)
  have hle : ∀ k k', 1 ≤ k → k ≤ k' → k' ≤ n + 1 → f (D.c k') ≤ f (D.c k) := by
    intro k k' hk1 hkk' hk'
    induction k', hkk' using Nat.le_induction with
    | base => exact le_rfl
    | succ k' hkk' ih => exact (hdec k' (by omega) (by omega)).le.trans (ih (by omega))
  -- Every point of the chain's orbits on the level lies on one of the orbits `O k`.
  have hclass : ∀ p ∈ D.chainOrbits c, f p = lv i → ∃ k ≤ n + 1, p ∈ φ.orbit (O k) := by
    intro p hp hfp
    rcases D.mem_chainOrbits_iff.1 hp with ⟨t, rfl⟩ | ⟨j, ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl⟩
    · exact ⟨0, by omega, horb t hfst⟩
    · exact ⟨j, by omega, horb t (hent j)⟩
    · exact ⟨j + 1, by omega, horb t (hexit j)⟩
    · exact (hlv _ (by omega) (by omega) hfp.symm).elim
  have hmc : m ∈ D.chainOrbits c := by
    rcases hk.lt_or_eq with hkn | rfl
    · obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 (hsymm (hent ⟨k, hkn⟩) hm)
      exact D.negGradientFlow_entrance_mem_chainOrbits c _ t
    · obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1
        (hsymm (by simpa using hexit (Fin.last n)) hm)
      exact D.negGradientFlow_exit_mem_chainOrbits c _ t
  refine D.chainLevelPoints_eq hmc hfm fun m' hm' hfm' ↦ ?_
  obtain ⟨k', hk', hm'k⟩ := hclass m' hm' hfm'
  have hb := hband k hk m hm hfm
  have hb' := hband k' hk' m' hm'k hfm'
  obtain rfl : k' = k := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · linarith [hle (k' + 1) k (by omega) h hk, hb'.2 (by omega), hb.1 (by omega)]
    · linarith [hle (k + 1) k' (by omega) h hk', hb.2 (by omega), hb'.1 (by omega)]
  exact eq_of_mem_orbit_negGradientFlow_of_apply_eq hf hm'k hm (hfm'.trans hfm.symm)

/-- **The point on a level of a chain along a broken trajectory.** Let `c` be a chain through
`n + 1` boxes along any piece sets (`BoxChainData.pieceChains`), so that each entrance point is the
image under the flow of the previous exit point. Let its first point and its entrance point into
box `0` lie on the orbit of a point `z₀` that tends to `D.c 1` in forward time, its exit point
from box `j < n` on the orbit of `x j`, which runs from `D.c (j + 1)` to `D.c (j + 2) ≠ D.c (j + 1)`,
and its last exit point on the orbit of a point `zₙ` that comes from `D.c (n + 1)` in backward
time. Then on a level `lv i` that is none of the values `f (D.c (j + 1))`, `j ≤ n`, the point of
the chain at `i` is the point `m` of any of these orbits on that level. -/
theorem chainLevelPoints_eq_of_mem_pieceChains
    {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I : Set ℝ}
    {c : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1)) {z₀ zₙ : M} {x : ℕ → M}
    (hfst : c.1 ∈ (negGradientFlow g hf).orbit z₀)
    (hent₀ : (c.2.2 0).1 ∈ (negGradientFlow g hf).orbit z₀)
    (hexit : ∀ j : Fin n, (c.2.2 j.castSucc).2 ∈ (negGradientFlow g hf).orbit (x j))
    (hlast : (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).orbit zₙ)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hx : ∀ j < n, x j ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
      (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)))
    (hzₙ : zₙ ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    (hlv : ∀ j ≤ n, lv i ≠ f (D.c (j + 1))) {m : M}
    (hm : m ∈ (negGradientFlow g hf).orbit z₀ ∨ (∃ j < n, m ∈ (negGradientFlow g hf).orbit (x j)) ∨
      m ∈ (negGradientFlow g hf).orbit zₙ)
    (hfm : f m = lv i) :
    D.chainLevelPoints c lv a b i = m := by
  set O : ℕ → M := fun k ↦ if k = 0 then z₀ else if k ≤ n then x (k - 1) else zₙ with hOdef
  have hO0 : O 0 = z₀ := by simp [hOdef]
  have hOs : ∀ j < n, O (j + 1) = x j := fun j hj ↦ by
    simp [hOdef, Nat.succ_le_of_lt hj]
  have hOl : O (n + 1) = zₙ := by simp [hOdef]
  have hsub : ∀ k, 1 ≤ k → k ≤ n → O k = x (k - 1) ∧ k - 1 + 1 = k := fun k hk1 hkn ↦
    ⟨by simpa [Nat.sub_add_cancel hk1] using hOs (k - 1) (by omega), Nat.sub_add_cancel hk1⟩
  have key : ∀ k ≤ n + 1, m ∈ (negGradientFlow g hf).orbit (O k) →
      D.chainLevelPoints c lv a b i = m := by
    refine fun k hk hmk ↦ D.chainLevelPoints_eq_of_mem_orbit (O := O) (by rwa [hO0])
      (fun j ↦ ?_) (fun j ↦ ?_) (by rwa [hO0]) (fun k hk1 hkn ↦ ?_) (by rwa [hOl])
      (fun k hk1 hkn ↦ ?_) (fun k hk1 hkn ↦ ?_) hk hmk hfm
    · induction j using Fin.cases with
      | zero => simpa [hO0] using hent₀
      | succ j =>
        rw [(D.mem_pieceChains_iff.1 hc j.succ).2.2]
        refine Flow.isInvariant_orbit _ _ _ ?_
        have h := hexit j
        rw [← hOs j j.isLt] at h
        convert h using 1
        all_goals first | rw [Fin.val_succ] | exact chainEnd_succ c.1 _
    · induction j using Fin.lastCases with
      | last => simpa [hOl] using hlast
      | cast j => simpa [hOs j j.isLt] using hexit j
    · obtain ⟨h, hk⟩ := hsub k hk1 hkn
      have := hx (k - 1) (by omega)
      rw [h]
      rwa [hk] at this
    · obtain ⟨-, hk⟩ := hsub k hk1 hkn
      simpa [hk] using hcc (k - 1) (by omega)
    · simpa [Nat.sub_add_cancel hk1] using hlv (k - 1) (by omega)
  rcases hm with hm | ⟨j, hj, hm⟩ | hm
  · exact key 0 (by omega) (by rwa [hO0])
  · exact key (j + 1) (by omega) (by rwa [hOs j hj])
  · exact key (n + 1) le_rfl (by rwa [hOl])

section GluingTower

open Filter Metric Topology

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ}

/-- **At the broken chain, the points on the levels are those of the broken trajectory.** Let `P`
be the chart through `n + 1` boxes of the induction along the points `x j`
(`BoxChainData.IsGluingTower`), and `P (0, s, v₀)` a chain broken along the trajectory, as
`BoxChainData.exists_isParamChart_of_brokenChain` gives it for a stable vector `y₀` of box `0`:
its first point on the orbit of `(D.B 0).read (y₀, 0)`, which it enters box `0` at, its exit
point from box `j < n` the exit point `w j` of the induction, and its last exit point
`(D.B n).read (0, v₀)`. Let `(D.B 0).read (y₀, 0)` tend to `D.c 1` in forward time, `x j` run from
`D.c (j + 1)` to `D.c (j + 2) ≠ D.c (j + 1)` for `j < n`, and `(D.B n).read (0, v₀)` come from
`D.c (n + 1)` in backward time. Then on a level `lv i` that is none of the values `f (D.c (j + 1))`,
`j ≤ n`, the point of `P (0, s, v₀)` at `i` is the point `m` on that level of the orbit of
`(D.B 0).read (y₀, 0)`, of one of the orbits of the points `x j`, `j < n`, or of the orbit of
`(D.B n).read (0, v₀)`.

The chain `P (0, s, v₀)` is the value at `(0, s, v₀)` of the homeomorphism of
`BoxChainData.exists_homeomorph_brokenEndChains` (by `Fin.padEnds_zero`). -/
theorem IsGluingTower.chainLevelPoints_eq_of_mem_orbit
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀) {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hs : s ∈ S) (hv₀r : v₀ ∈ closedBall 0 (r n)) {t : ℝ}
    (hfst : (P (0, s, v₀)).1 = negGradientFlow g hf t ((D.B 0).read (y₀, 0)))
    (hent₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0))
    (hexit : ∀ j : Fin n, ((P (0, s, v₀)).2.2 j.castSucc).2 = w j)
    (hlast : ((P (0, s, v₀)).2.2 (Fin.last n)).2 = (D.B n).read (0, v₀))
    (hy₀ : (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hx : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)))
    (hx' : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1))))
    (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    (hv₀ : (D.B n).read (0, v₀) ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    (hlv : ∀ j ≤ n, lv i ≠ f (D.c (j + 1))) {p : M}
    (hp : p ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, p ∈ (negGradientFlow g hf).orbit (x j)) ∨
      p ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)))
    (hfp : f p = lv i) :
    D.chainLevelPoints (P (0, s, v₀)) lv a b i = p := by
  have hq : ((0 : Fin (n + 1) → ℝ), s, v₀) ∈
      (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ (S ×ˢ closedBall 0 (r n)) :=
    ⟨fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩, hs, hv₀r⟩
  have hc := ht.isGluingChart.isParamChart.mem_paramChains _ hq
  exact ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).chainLevelPoints_eq_of_mem_pieceChains
    hc (z₀ := (D.B 0).read (y₀, 0)) (zₙ := (D.B n).read (0, v₀)) (x := x)
    ((Flow.mem_orbit_iff _).2 ⟨t, hfst.symm⟩) (hent₀ ▸ Flow.mem_orbit_self _ _)
    (fun j ↦ by
      obtain ⟨t, ht'⟩ := ht.exists_eq_negGradientFlow j.isLt
      rw [hexit j, ht']
      exact Flow.isInvariant_orbit _ _ t (Flow.mem_orbit_self _ _))
    (hlast ▸ Flow.mem_orbit_self _ _) hy₀ (fun j hj ↦ ⟨hx j hj, Flow.mem_stableSet.2 (hx' j hj)⟩) hv₀ hcc hlv hp hfp

end GluingTower

end BoxChainData

end SymplecticGeometry

end
