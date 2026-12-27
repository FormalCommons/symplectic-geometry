/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.Combinatorics.PosetPolytope.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.OrderClosed
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic

/-!
# The directions of the face of the order polytope through a point

For a point `p : ι → ℝ`, `faceDirections p` is the space of the vectors `v : ι → ℝ` that vanish
on each coordinate where `p` is `0` or `1`, and take equal values on any two coordinates where
`p` takes equal values. When `ι` is linearly ordered, such as `Fin n`, and `p` lies in Tau Ceti's
order polytope `TauCeti.orderPolytope ι`, these are the directions of the smallest face of the
polytope that contains `p`: a curve in the polytope through `p` has its velocity there
(`HasDerivAt.apply_eq_zero_of_mem_orderPolytope`, `HasDerivAt.apply_eq_apply_of_mem_orderPolytope`).
For other orders this can fail: the face ties two coordinates of equal value only when a chain
of coordinates with that value, each comparable to the next, joins them, while `faceDirections p`
ties any two with equal values. For an antichain and `p` constant in `(0, 1)`, the face is larger.

Conversely, for `p` in the order polytope of any finite preorder, each `c ∈ faceDirections p` is
the direction of a short segment through `p` inside the polytope: for `|t|` small, `p + t • c`
stays in the polytope and has `0` and `1` on the same coordinates as `p`, since the finitely many
strict inequalities among the coordinates of `p`, and between them and `0` and `1`, survive a
small perturbation, while the equalities are kept by the definition of `faceDirections p`.

If every coordinate of `p` lies in `[0, 1]`, such a vector is determined by its values on the
coordinates of `p` in `(0, 1)`, one value for each distinct value of `p` there, and these values
can be chosen freely. So the space has a basis indexed by the distinct values of `p` in `(0, 1)`.

## Main definitions

* `SymplecticGeometry.faceDirections p`: the vectors that vanish where `p` is `0` or `1` and
  are constant where `p` is.
* `SymplecticGeometry.faceDirectionsEquiv`: for `p` with coordinates in `[0, 1]`, the linear
  equivalence with the functions on the distinct values of `p` in `(0, 1)`, which sends `g` to
  `fun k ↦ Function.extend Subtype.val g 0 (p k)`.

## Main results

* `SymplecticGeometry.finrank_faceDirections`: its dimension is the number of distinct values of
  `p` in `(0, 1)`.
* `SymplecticGeometry.exists_pos_add_smul_mem_orderPolytope`: for `p` in the order polytope and
  `c ∈ faceDirections p`, the points `p + t • c` with `|t|` small lie in the polytope and keep the
  coordinates of `p` that are `0` or `1`, and no others.
-/

public section

open Finset Set

namespace SymplecticGeometry

variable {ι : Type*}

/-- The vectors `v` that vanish on each coordinate where `p` is `0` or `1`, and take equal values
on any two coordinates where `p` takes equal values. For a linearly ordered `ι` and `p` in the
order polytope, these are the directions of the smallest face of the polytope that contains `p`. -/
def faceDirections (p : ι → ℝ) : Submodule ℝ (ι → ℝ) where
  carrier := {v | (∀ k, p k = 0 ∨ p k = 1 → v k = 0) ∧ ∀ j k, p j = p k → v j = v k}
  add_mem' ha hb :=
    ⟨fun k hk ↦ by simp [ha.1 k hk, hb.1 k hk], fun j k hjk ↦ by simp [ha.2 j k hjk, hb.2 j k hjk]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  smul_mem' r _ ha := ⟨fun k hk ↦ by simp [ha.1 k hk], fun j k hjk ↦ by simp [ha.2 j k hjk]⟩

theorem mem_faceDirections_iff {p v : ι → ℝ} :
    v ∈ faceDirections p ↔ (∀ k, p k = 0 ∨ p k = 1 → v k = 0) ∧ ∀ j k, p j = p k → v j = v k :=
  Iff.rfl

open Filter Topology TauCeti in
/-- **Short segments along a face direction stay in the face.** Let `p` be a point of the order
polytope of a finite preorder `ι` and `c ∈ faceDirections p`. Then for every `t` small enough,
`p + t • c` lies in the order polytope, and its coordinates that are `0`, or `1`, are exactly
those of `p`. -/
theorem exists_pos_add_smul_mem_orderPolytope [Preorder ι] [Finite ι] {p c : ι → ℝ}
    (hp : p ∈ orderPolytope ι) (hc : c ∈ faceDirections p) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → p + t • c ∈ orderPolytope ι ∧
      ∀ k, (p k + t * c k = 0 ↔ p k = 0) ∧ (p k + t * c k = 1 ↔ p k = 1) := by
  have hcont : ∀ k, Continuous fun t : ℝ ↦ p k + t * c k := fun k ↦ by fun_prop
  -- The finitely many strict inequalities that `p` satisfies hold near `t = 0`.
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ k, p k ∈ Set.Ioo 0 1 → p k + t * c k ∈ Set.Ioo 0 1) ∧
      ∀ j k, p j < p k → p j + t * c j < p k + t * c k := by
    refine (eventually_all.2 fun k ↦ ?_).and
      (eventually_all.2 fun j ↦ eventually_all.2 fun k ↦ ?_)
    · by_cases hk : p k ∈ Set.Ioo 0 1
      · filter_upwards [continuous_const.continuousAt.eventually_lt (hcont k).continuousAt
          (by simpa using hk.1), (hcont k).continuousAt.eventually_lt
          continuous_const.continuousAt (by simpa using hk.2)] with t h0 h1 _ using ⟨h0, h1⟩
      · exact Eventually.of_forall fun _ h ↦ absurd h hk
    · by_cases hjk : p j < p k
      · filter_upwards [(hcont j).continuousAt.eventually_lt (hcont k).continuousAt
          (by simpa using hjk)] with t h _ using h
      · exact Eventually.of_forall fun _ h ↦ absurd h hjk
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  obtain ⟨hIoo, hlt⟩ := h (by rwa [Real.dist_eq, sub_zero])
  -- Each coordinate is either kept, where `p` is `0` or `1`, or stays in `(0, 1)`.
  have hcoord : ∀ k, p k + t * c k = p k ∨
      p k ∈ Set.Ioo 0 1 ∧ p k + t * c k ∈ Set.Ioo 0 1 := fun k ↦ by
    by_cases hk : p k = 0 ∨ p k = 1
    · exact .inl (by rw [hc.1 k hk, mul_zero, add_zero])
    · have hk' : p k ∈ Set.Ioo 0 1 := ⟨(apply_mem_Icc_of_mem_orderPolytope hp k).1.lt_of_ne'
        fun h ↦ hk (.inl h), (apply_mem_Icc_of_mem_orderPolytope hp k).2.lt_of_ne
        fun h ↦ hk (.inr h)⟩
      exact .inr ⟨hk', hIoo k hk'⟩
  refine ⟨mem_orderPolytope.2 ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩, fun k ↦ ?_⟩
  · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hcoord k with he | ⟨-, he⟩
    · rw [he]
      exact apply_mem_Icc_of_mem_orderPolytope hp k
    · exact Set.Ioo_subset_Icc_self he
  · rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases (monotone_of_mem_orderPolytope hp hjk).eq_or_lt with he | he
    · rw [he, hc.2 j k he]
    · exact (hlt j k he).le
  · rcases hcoord k with he | ⟨hk, he⟩
    · rw [he]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · exact ⟨iff_of_false he.1.ne' hk.1.ne', iff_of_false he.2.ne hk.2.ne⟩

variable [Fintype ι] {p : ι → ℝ}

/-- The map that sends a function `g` on the distinct values of `p` in `(0, 1)` to the vector
that takes the value `g r` on the coordinates where `p` is `r`, and `0` on the others. -/
private noncomputable abbrev extendAlong (p : ι → ℝ) :
    (({k | p k ∈ Ioo (0 : ℝ) 1} : Finset ι).image p → ℝ) →ₗ[ℝ] ι → ℝ :=
  LinearMap.funLeft ℝ ℝ p ∘ₗ Function.ExtendByZero.linearMap ℝ ℝ Subtype.val

private theorem extendAlong_apply (g : ({k | p k ∈ Ioo (0 : ℝ) 1} : Finset ι).image p → ℝ)
    (k : ι) : extendAlong p g k = Function.extend Subtype.val g 0 (p k) := by
  rw [LinearMap.comp_apply, LinearMap.funLeft_apply, Function.ExtendByZero.linearMap_apply]

private theorem exists_val_eq_iff (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) {k : ι} :
    (∃ r : ({k | p k ∈ Ioo (0 : ℝ) 1} : Finset ι).image p, r.val = p k) ↔ ¬(p k = 0 ∨ p k = 1) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hk ↦ ⟨⟨_, mem_image_of_mem _ ?_⟩, rfl⟩⟩
  · obtain ⟨j, hj, hjr⟩ := mem_image.1 r.property
    rw [← hr, ← hjr]
    rintro (h | h) <;> simp_all
  · have := hp k
    simp only [mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo]
    exact ⟨(this.1.lt_of_ne' fun h ↦ hk (.inl h)), this.2.lt_of_ne fun h ↦ hk (.inr h)⟩

private theorem injective_extendAlong : Function.Injective (extendAlong p) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg ↦ funext fun r ↦ ?_
  obtain ⟨k, -, hk⟩ := mem_image.1 r.property
  have h := congrFun hg k
  rw [extendAlong_apply, hk, Subtype.val_injective.extend_apply] at h
  exact h

private theorem range_extendAlong (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) :
    LinearMap.range (extendAlong p) = faceDirections p := by
  ext v
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    refine ⟨fun k hk ↦ ?_, fun j k hjk ↦ by simp only [extendAlong_apply, hjk]⟩
    rw [extendAlong_apply,
      Function.extend_apply' _ _ _ (mt (exists_val_eq_iff hp).1 (not_not.2 hk)), Pi.zero_apply]
  · choose j hj using fun r : ({k | p k ∈ Ioo (0 : ℝ) 1} : Finset ι).image p ↦
      mem_image.1 r.property
    refine ⟨fun r ↦ v (j r), funext fun k ↦ ?_⟩
    rw [extendAlong_apply]
    by_cases hk : ∃ r : ({k | p k ∈ Ioo (0 : ℝ) 1} : Finset ι).image p, r.val = p k
    · obtain ⟨r, hr⟩ := hk
      rw [← hr, Subtype.val_injective.extend_apply]
      exact hv.2 _ _ ((hj r).2.trans hr)
    · rw [Function.extend_apply' _ _ _ hk, Pi.zero_apply]
      exact (hv.1 k (not_not.1 (mt (exists_val_eq_iff hp).2 hk))).symm

/-- For `p` with coordinates in `[0, 1]`, the linear equivalence between the functions `g` on
the distinct values of `p` in `(0, 1)` and `faceDirections p`, which sends `g` to the vector that
takes the value `g r` on the coordinates where `p` is `r`, and `0` on the others. -/
noncomputable def faceDirectionsEquiv (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) :
    (({k | p k ∈ Ioo (0 : ℝ) 1} : Finset ι).image p → ℝ) ≃ₗ[ℝ] faceDirections p :=
  (LinearEquiv.ofInjective _ injective_extendAlong).trans
    (LinearEquiv.ofEq _ _ (range_extendAlong hp))

@[simp]
theorem faceDirectionsEquiv_apply (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1)
    (g : ({k | p k ∈ Ioo (0 : ℝ) 1} : Finset ι).image p → ℝ) (k : ι) :
    (faceDirectionsEquiv hp g : ι → ℝ) k = Function.extend Subtype.val g 0 (p k) := by
  rw [faceDirectionsEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply, extendAlong_apply]

/-- **The dimension of the face directions.** For `p` with coordinates in `[0, 1]`, the space
`faceDirections p` has dimension the number of distinct values of `p` in `(0, 1)`. -/
theorem finrank_faceDirections (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) :
    Module.finrank ℝ (faceDirections p) = #(({k | p k ∈ Ioo (0 : ℝ) 1} : Finset ι).image p) := by
  rw [← (faceDirectionsEquiv hp).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end SymplecticGeometry

end
