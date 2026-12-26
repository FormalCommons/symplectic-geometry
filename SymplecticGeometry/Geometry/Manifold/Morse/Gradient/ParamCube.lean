/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The cube of box parameters

A parametrization of chains through the boxes of `SymplecticGeometry.BoxChainData` takes three
arguments: the box parameters `τ`, one for each box, a point `y` of a set `S`, and a vector `v`
of norm at most a radius `r`, an unstable vector of the last box. This file names the set of
such triples, `SymplecticGeometry.paramCube I S r = (univ.pi fun _ ↦ I) ×ˢ (S ×ˢ closedBall 0 r)`,
with the interval `I` of each box parameter as an argument. The charts of the gluing take
`I = Icc 0 a`, and `I = Ioc 0 a` for the positive part of the cube.

## Main definitions and results

* `SymplecticGeometry.paramCube`: the set `I ^ ι × S × closedBall 0 r`.
* `SymplecticGeometry.mem_paramCube`, `SymplecticGeometry.mk_mem_paramCube`: membership.
* `SymplecticGeometry.paramCube_mono`: monotonicity in `I`, `S` and `r`.
* `SymplecticGeometry.isCompact_paramCube`, `SymplecticGeometry.closure_paramCube`: compactness
  and closure.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Set Metric

namespace SymplecticGeometry

variable {ι Y V : Type*} [SeminormedAddCommGroup V]

/-- The cube of box parameters: the triples `(τ, y, v)` with every box parameter `τ i` in `I`,
`y ∈ S` and `‖v‖ ≤ r`. -/
def paramCube (I : Set ℝ) (S : Set Y) (r : ℝ) : Set ((ι → ℝ) × Y × V) :=
  (univ.pi fun _ ↦ I) ×ˢ (S ×ˢ closedBall 0 r)

/-- The cube of box parameters as a product of sets. -/
theorem paramCube_def (I : Set ℝ) (S : Set Y) (r : ℝ) :
    (paramCube I S r : Set ((ι → ℝ) × Y × V)) = (univ.pi fun _ ↦ I) ×ˢ (S ×ˢ closedBall 0 r) :=
  (rfl)

/-- A triple lies in the cube of box parameters if and only if its three entries lie in the
three factors. -/
@[simp]
theorem mem_paramCube {I : Set ℝ} {S : Set Y} {r : ℝ} {q : (ι → ℝ) × Y × V} :
    q ∈ paramCube I S r ↔ q.1 ∈ univ.pi (fun _ ↦ I) ∧ q.2.1 ∈ S ∧ q.2.2 ∈ closedBall 0 r := by
  rw [paramCube_def, mem_prod, mem_prod]

/-- The triple `(τ, y, v)` lies in the cube of box parameters if and only if `τ i ∈ I` for
every `i`, `y ∈ S` and `v ∈ closedBall 0 r`. -/
theorem mk_mem_paramCube {I : Set ℝ} {S : Set Y} {r : ℝ} {τ : ι → ℝ} {y : Y} {v : V} :
    (τ, y, v) ∈ paramCube I S r ↔ τ ∈ univ.pi (fun _ ↦ I) ∧ y ∈ S ∧ v ∈ closedBall 0 r :=
  mem_paramCube

/-- The cube of box parameters grows with the interval, the set and the radius. -/
@[gcongr]
theorem paramCube_mono {I I' : Set ℝ} {S S' : Set Y} {r r' : ℝ} (hI : I ⊆ I') (hS : S ⊆ S')
    (hr : r ≤ r') : (paramCube I S r : Set ((ι → ℝ) × Y × V)) ⊆ paramCube I' S' r' := by
  simp only [paramCube_def]
  exact prod_mono (pi_mono fun _ _ ↦ hI) (prod_mono hS (closedBall_subset_closedBall hr))

/-- The cube of box parameters over a compact interval and a compact set is compact, for any type
of indices and a proper space of vectors. -/
theorem isCompact_paramCube [TopologicalSpace Y] [ProperSpace V] {I : Set ℝ} {S : Set Y}
    (hI : IsCompact I) (hS : IsCompact S) (r : ℝ) :
    IsCompact (paramCube I S r : Set ((ι → ℝ) × Y × V)) := by
  rw [paramCube_def]
  exact (isCompact_univ_pi fun _ ↦ hI).prod (hS.prod (isCompact_closedBall 0 r))

/-- The closure of the cube of box parameters is the cube over the closures of `I` and `S`,
with the same radius. -/
theorem closure_paramCube [TopologicalSpace Y] (I : Set ℝ) (S : Set Y) (r : ℝ) :
    closure (paramCube I S r : Set ((ι → ℝ) × Y × V)) = paramCube (closure I) (closure S) r := by
  simp only [paramCube_def, closure_prod_eq, closure_pi_set, isClosed_closedBall.closure_eq]

end SymplecticGeometry

end
