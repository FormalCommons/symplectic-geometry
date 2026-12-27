/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted

/-!
# The dimension of the flow-line directions of a thickened trajectory

For a thickened trajectory `x` over `σ : JHSimplex ω n`, the space `x.flowLineDirections` of
`Sobolev/Weighted.lean` is, for each flow line `i`, the space of directions of the smallest face
of the order polytope that contains the starting point `x.flowLine i 0`. This file computes its
dimension: the number of distinct values in `(0, 1)` of the coordinates of `x.flowLine i 0`,
added up over the lines.

The coordinates of `x.flowLine i 0` in `(0, 1)` number the difference of the start and end
vertices of the line (`SimplexFlowLine.card_filter_apply_mem_Ioo`), and these differences add up
to `n` along the chain of lines, which runs from the vertex `n` to the vertex `0`. So the
dimension is at most `n`, and it is `n` exactly when no line has two equal coordinates in
`(0, 1)`. It can be smaller: two coordinates that are equal at one time are equal along the whole
line, which then lies in a face of the simplex of smaller dimension than the difference of its
vertices (`SimplexFlowLine.card_image_filter_through_half_apply_mem_Ioo`).

## Main results

* `ThickenedTrajectory.finrank_flowLineDirections`: the dimension of `x.flowLineDirections` is
  the sum over the lines of the number of distinct values in `(0, 1)` of their starting points.
* `ThickenedTrajectory.finrank_flowLineDirections_le`: it is at most `n`.
* `ThickenedTrajectory.finrank_flowLineDirections_eq_iff`: it is `n` exactly when, on each line,
  the coordinates of the starting point in `(0, 1)` are distinct.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 (flow lines on the simplex)
-/

public section

open Finset Set TauCeti

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-- The values in `(0, 1)` of the coordinates of the starting point of the flow line `i`. -/
private noncomputable abbrev movingValues (i : Fin (x.domain.length + 1)) : Finset ℝ :=
  ({k | x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)).image (x.flowLine i 0)

/-- The vector of `x.flowLineDirections` that takes, on each flow line `i`, the value `g i r` on
the coordinates where the starting point is `r`, and `0` on those where it is `0` or `1`. -/
private noncomputable def ofMovingValues :
    (∀ i, x.movingValues i → ℝ) →ₗ[ℝ] Fin (x.domain.length + 1) → Fin n → ℝ where
  toFun g i k := Function.extend Subtype.val (g i) 0 (x.flowLine i 0 k)
  map_add' g g' := by
    ext i k
    by_cases hk : ∃ r : x.movingValues i, r.val = x.flowLine i 0 k
    · obtain ⟨r, hr⟩ := hk
      simp only [← hr, Subtype.val_injective.extend_apply, Pi.add_apply]
    · simp [Function.extend_apply' _ _ _ hk]
  map_smul' a g := by
    ext i k
    by_cases hk : ∃ r : x.movingValues i, r.val = x.flowLine i 0 k
    · obtain ⟨r, hr⟩ := hk
      simp only [← hr, Subtype.val_injective.extend_apply, Pi.smul_apply, RingHom.id_apply]
    · simp [Function.extend_apply' _ _ _ hk]

private theorem mem_movingValues_iff {i : Fin (x.domain.length + 1)} {k : Fin n} :
    (∃ r : x.movingValues i, r.val = x.flowLine i 0 k) ↔ x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hk ↦ ⟨⟨_, mem_image_of_mem _ (by simpa using hk)⟩, rfl⟩⟩
  obtain ⟨j, hj, hjr⟩ := mem_image.1 r.property
  rw [← hr, ← hjr]
  simpa using hj

private theorem injective_ofMovingValues : Function.Injective x.ofMovingValues := by
  refine (injective_iff_map_eq_zero _).2 fun g hg ↦ funext fun i ↦ funext fun r ↦ ?_
  obtain ⟨k, -, hk⟩ := mem_image.1 r.property
  have h := congrFun (congrFun hg i) k
  simp only [ofMovingValues, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [hk, Subtype.val_injective.extend_apply] at h
  simpa using h

private theorem range_ofMovingValues : LinearMap.range x.ofMovingValues = x.flowLineDirections := by
  ext d
  refine ⟨?_, fun hd ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    refine x.mem_flowLineDirections_iff.2 fun i ↦ ⟨fun k hk ↦ ?_, fun j k hjk ↦ ?_⟩
    · have hk' : ¬∃ r : x.movingValues i, r.val = x.flowLine i 0 k := by
        rw [mem_movingValues_iff]
        rintro ⟨h₀, h₁⟩
        rcases hk with hk | hk <;> simp_all
      simp [ofMovingValues, Function.extend_apply' _ _ _ hk']
    · simp [ofMovingValues, hjk]
  · have hd' := x.mem_flowLineDirections_iff.1 hd
    choose j hj using fun i (r : x.movingValues i) ↦ mem_image.1 r.property
    refine ⟨fun i r ↦ d i (j i r), funext fun i ↦ funext fun k ↦ ?_⟩
    simp only [ofMovingValues, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hk : ∃ r : x.movingValues i, r.val = x.flowLine i 0 k
    · obtain ⟨r, hr⟩ := hk
      rw [← hr, Subtype.val_injective.extend_apply]
      exact (hd' i).2 _ _ ((hj i r).2.trans hr)
    · rw [Function.extend_apply' _ _ _ hk, Pi.zero_apply]
      have hIcc := (x.flowLine i).apply_mem_Icc 0 k
      refine ((hd' i).1 k ?_).symm
      rw [mem_movingValues_iff] at hk
      rcases hIcc.1.eq_or_lt with h₀ | h₀
      · exact .inl h₀.symm
      · exact .inr (le_antisymm hIcc.2 (not_lt.1 fun h₁ ↦ hk ⟨h₀, h₁⟩))

/-- **The dimension of the flow-line directions**: the sum over the flow lines `i` of the number
of distinct values in `(0, 1)` taken by the coordinates of the starting point `x.flowLine i 0`. -/
theorem finrank_flowLineDirections :
    Module.finrank ℝ x.flowLineDirections =
      ∑ i, #(({k | x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)).image (x.flowLine i 0)) := by
  rw [← x.range_ofMovingValues, LinearMap.finrank_range_of_inj x.injective_ofMovingValues,
    Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The coordinates of the starting points of the flow lines that lie in `(0, 1)` number `n` in
all: on each line they number the difference of its vertices, and the lines run in a chain from
the vertex `n` to the vertex `0`. -/
theorem sum_card_filter_flowLine_apply_mem_Ioo :
    ∑ i, #({k | x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)) = n := by
  have h := SimplexFlowLine.sum_startVertex_sub_endVertex x.flowLine x.startVertex_flowLine_zero
    x.startVertex_flowLine_succ x.endVertex_flowLine_last
  have key (i) : (#({k | x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)) : ℤ) =
      ((x.flowLine i).startVertex : ℕ) - ((x.flowLine i).endVertex : ℕ) := by
    rw [SimplexFlowLine.card_filter_apply_mem_Ioo,
      Nat.cast_sub (Fin.le_iff_val_le_val.1 (x.flowLine i).endVertex_le_startVertex)]
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [Finset.sum_congr rfl fun i _ ↦ key i, h, Fin.val_last, Fin.val_zero, Nat.cast_zero,
    sub_zero]

/-- The flow-line directions of a thickened trajectory over an `n`-simplex have dimension at
most `n`. -/
theorem finrank_flowLineDirections_le : Module.finrank ℝ x.flowLineDirections ≤ n :=
  x.finrank_flowLineDirections.trans_le
    ((sum_le_sum fun _ _ ↦ card_image_le).trans_eq x.sum_card_filter_flowLine_apply_mem_Ioo)

/-- The flow-line directions of a thickened trajectory over an `n`-simplex have dimension `n`
exactly when, on each flow line, no two coordinates of the starting point in `(0, 1)` are equal,
that is, when each line lies in the open face of the simplex spanned by the vertices from its
end vertex to its start vertex. -/
theorem finrank_flowLineDirections_eq_iff :
    Module.finrank ℝ x.flowLineDirections = n ↔
      ∀ i, Set.InjOn (x.flowLine i 0) {k | x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1} := by
  have h := x.sum_card_filter_flowLine_apply_mem_Ioo
  rw [finrank_flowLineDirections]
  calc _ ↔ ∑ i, #(({k | x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)).image
          (x.flowLine i 0)) = ∑ i, #({k | x.flowLine i 0 k ∈ Ioo (0 : ℝ) 1} : Finset (Fin n)) := by
        rw [h]
    _ ↔ _ := by
        rw [sum_eq_sum_iff_of_le fun _ _ ↦ card_image_le]
        refine forall_congr' fun i ↦ ?_
        rw [card_image_iff, coe_filter]
        simp

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
