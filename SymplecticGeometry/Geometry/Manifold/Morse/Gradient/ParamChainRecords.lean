/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.Basic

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

end BoxChainData

end SymplecticGeometry

end
