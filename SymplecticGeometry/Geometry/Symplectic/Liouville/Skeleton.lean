/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Liouville.Domain
public import TauCeti.Geometry.Symplectic.Liouville.Flow.Out
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Truncation

/-!
# The flow-out of the boundary in the completion of a strong filling

Let `(W, σ, Y)` be a strong filling whose field `Y` is Liouville on all of `W`, with `W` compact.
Its completion `Ŵ` (`SymplecticGeometry.IsStrongFilling.Completion`, after McDuff–Salamon, the
completion on p. 148) is a completion in Tau Ceti's sense of the image of `W`
(`SymplecticGeometry.IsStrongFilling.isLiouvilleCompletion_completion`), with Liouville field
`Ŷ = completionField`, which is complete. Write `ι x = completionEnd (0, x)` for the inclusion of
the boundary `∂W`, and `ψ` for the flow of `Ŷ`. Tau Ceti's results on the flow-out
`(u, x) ↦ ψ_u (ι x)` of the boundary of a completion then apply to `ι`: it is injective
(`TauCeti.IsLiouvilleDomain.injective_flowOf_comp`), an open embedding of `ℝ × ∂W`
(`TauCeti.IsLiouvilleDomain.isOpenEmbedding_flowOf_comp`), a diffeomorphism of `(0, ∞) × ∂W`
onto the complement of `W` (`TauCeti.IsLiouvilleCompletion.cylindricalEndPartialDiffeomorph`),
and it pulls the primitive back to `e^u` times its restriction to the boundary
(`TauCeti.mpullback_globalFlow_comp_eq_symplectization`). Those results ask of `ι` that it be a
smooth injective immersion, which holds for every slice `x ↦ (T, x)`, `T > -ε`, of the end
(`SymplecticGeometry.IsStrongFilling.contMDiff_completionEnd_mk`,
`SymplecticGeometry.IsStrongFilling.injective_mfderiv_completionEnd_mk`,
`SymplecticGeometry.IsStrongFilling.injective_completionEnd_mk`), and that its range be the
frontier of the image of `W` (`SymplecticGeometry.IsStrongFilling.range_completionEnd_zero`). On
the end, for `u > -ε`, the flow-out sends `(u, x)` to the point `(u, x)` of the end
(`SymplecticGeometry.IsStrongFilling.flowOf_completionField_completionEnd`).

It also identifies the range of the flow-out of the boundary of any Tau Ceti completion, for all
times: it is the set of points whose forward trajectory leaves `W`
(`TauCeti.IsLiouvilleCompletion.range_flowOf_comp`). Its complement, the set of points whose
forward trajectory stays in `W`, is the skeleton of the Liouville domain; the file defines no
skeleton, and shares its name with `Weinstein/Complement/Skeleton.lean` only in its basename.

## Main results

* `TauCeti.IsLiouvilleCompletion.range_flowOf_comp`: on a completion of `W`, the flow-out of a
  parametrization of the boundary of `W` has as range the complement of the points whose forward
  trajectory stays in `W`.
* `SymplecticGeometry.IsStrongFilling.range_flowOf_completionField_completionEnd_zero`: the range
  of the flow-out of `ι` is the complement of the points whose forward trajectory stays in the
  image of `W`.
* `SymplecticGeometry.IsStrongFilling.injective_flowOf_completionField_completionEnd_zero` and
  `SymplecticGeometry.IsStrongFilling.isLocalDiffeomorph_flowOf_completionField_completionEnd_zero`:
  the flow-out of `ι` is injective and a local diffeomorphism.
* `SymplecticGeometry.IsStrongFilling.completionHeight_flowOf_completionEnd_zero_lt`: before a
  time `T > 0`, the flow-out of `ι` stays below the height `T`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  the completion on p. 148.
-/

public section

open Function Module Set TauCeti
open scoped Manifold

namespace TauCeti.IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x} {S : Type*} {ι : S → M}

/-- **The range of the flow-out of the boundary.** Let `M` be a completion of the Liouville
domain `W`, with Liouville flow `ψ`, and let `ι : S → M` have the boundary of `W` as range. Then
the points `ψₜ (ι s)`, `t ∈ ℝ`, are exactly those whose forward trajectory leaves `W`: those `x`
with `ψₜ x ∉ W` for some `t ≥ 0`. -/
theorem range_flowOf_comp (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hιW : range ι = frontier W) :
    range (fun p : ℝ × S ↦ flowOf Z p.1 (ι p.2)) = {x | ∀ t, 0 ≤ t → flowOf Z t x ∈ W}ᶜ := by
  ext x
  simp only [mem_range, mem_compl_iff, mem_ofPred_eq, not_forall, exists_prop]
  constructor
  · -- After time `|t| + 1`, the point `ψₜ (ι s)` is at the positive time `|t| + 1 + t` from the
    -- boundary, so it has left `W`.
    rintro ⟨⟨t, s⟩, rfl⟩
    refine ⟨|t| + 1, by positivity, ?_⟩
    rw [h.flowOf_flowOf hZ, h.flowOf_mem_iff_of_mem_frontier hZ (hιW ▸ mem_range_self s),
      not_le]
    linarith [neg_abs_le t]
  · rintro ⟨t, -, ht⟩
    obtain ⟨r, -, s, hs⟩ := h.exists_flowOf_eq_of_notMem hZ hιW.ge ht
    refine ⟨(-t + r, s), ?_⟩
    simp only
    rw [← h.flowOf_flowOf hZ, hs, h.flowOf_flowOf hZ, neg_add_cancel, flowOf_zero]

end TauCeti.IsLiouvilleCompletion

open scoped ContDiff

namespace SymplecticGeometry

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)]

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W}
  {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

namespace IsStrongFilling

/-- **The range of the flow-out of the boundary.** For a strong filling `(W, σ, Y)` with `Y`
Liouville on all of `W` and `W` compact, the points `ψ_u (0, x)` of the completion, `u ∈ ℝ`,
`x ∈ ∂W`, where `ψ` is the flow of its Liouville field, are exactly those whose forward
trajectory leaves the image of `W`. -/
theorem range_flowOf_completionField_completionEnd_zero [CompactSpace W]
    (h : IsStrongFilling σ univ Y) :
    range (fun p : ℝ × (𝓡∂ (n + 1)).boundary W ↦
        flowOf h.completionField p.1 (h.completionEnd (0, p.2))) =
      {z | ∀ t, 0 ≤ t → flowOf h.completionField t z ∈ range h.toCompletion}ᶜ :=
  h.isLiouvilleCompletion_completion.range_flowOf_comp h.interior_completionField_completionForm
    h.range_completionEnd_zero

/-- **The flow-out of the boundary is injective.** For a strong filling `(W, σ, Y)` with `Y`
Liouville on all of `W` and `W` compact, the map `(u, x) ↦ ψ_u (0, x)` from `ℝ × ∂W` to the
completion, where `ψ` is the flow of its Liouville field, is injective. -/
theorem injective_flowOf_completionField_completionEnd_zero [CompactSpace W]
    (h : IsStrongFilling σ univ Y) :
    Injective (fun p : ℝ × (𝓡∂ (n + 1)).boundary W ↦
        flowOf h.completionField p.1 (h.completionEnd (0, p.2))) :=
  h.isLiouvilleCompletion_completion.injective_flowOf_comp
    h.interior_completionField_completionForm h.isCompleteVectorField_completionField
    (h.injective_completionEnd_mk (neg_lt_zero.2 h.collarWidth_pos))
    fun x ↦ h.range_completionEnd_zero ▸ mem_range_self x

/-- **The flow-out of the boundary is a local diffeomorphism.** For a strong filling `(W, σ, Y)`
with `Y` Liouville on all of `W` and `W` compact, the map `(u, x) ↦ ψ_u (0, x)` from `ℝ × ∂W` to
the completion, where `ψ` is the flow of its Liouville field, is a smooth local
diffeomorphism. -/
theorem isLocalDiffeomorph_flowOf_completionField_completionEnd_zero [CompactSpace W]
    (h : IsStrongFilling σ univ Y) :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞
      (fun p : ℝ × (𝓡∂ (n + 1)).boundary W ↦
        flowOf h.completionField p.1 (h.completionEnd (0, p.2))) :=
  h.isLiouvilleCompletion_completion.isLocalDiffeomorph_flowOf_comp
    h.interior_completionField_completionForm h.isCompleteVectorField_completionField
    (h.contMDiff_completionEnd_mk (neg_lt_zero.2 h.collarWidth_pos))
    (h.injective_mfderiv_completionEnd_mk (neg_lt_zero.2 h.collarWidth_pos))
    (fun x ↦ h.range_completionEnd_zero ▸ mem_range_self x) (by simp)

/-- **The flow-out of the boundary stays below a positive height before that time.** For a
strong filling `(W, σ, Y)` with `Y` Liouville on all of `W` and `W` compact, `ψ` the flow of the
Liouville field of its completion, and `0 < T`, the point `ψ_u (0, x)` with `u < T` lies in the
strict sublevel `{completionHeight < T}`. -/
theorem completionHeight_flowOf_completionEnd_zero_lt [CompactSpace W]
    (h : IsStrongFilling σ univ Y) {T u : ℝ} (hT : 0 < T) (hu : u < T)
    (x : (𝓡∂ (n + 1)).boundary W) :
    h.completionHeight (flowOf h.completionField u (h.completionEnd (0, x))) < T := by
  rcases le_or_gt u 0 with hu0 | hu0
  · -- Up to time `0` the flow stays in the image of `W`, where the height is nonpositive.
    obtain ⟨p, hp⟩ := (h.isLiouvilleCompletion_completion.flowOf_mem_iff_of_mem_frontier
      h.interior_completionField_completionForm
      (h.range_completionEnd_zero ▸ mem_range_self x)).2 hu0
    rw [← hp]
    exact (completionHeight_toCompletion_nonpos p).trans_lt hT
  · have hε := h.collarWidth_pos
    rw [h.flowOf_completionField_completionEnd (neg_lt_zero.2 hε) (by linarith), zero_add,
      completionHeight_completionEnd (by linarith)]
    exact hu

end IsStrongFilling

end SymplecticGeometry

end
