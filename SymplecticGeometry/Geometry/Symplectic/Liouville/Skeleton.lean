/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Liouville.Domain
public import TauCeti.Geometry.Symplectic.Liouville.Flow.Out
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Symplectic.Liouville.Truncation
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology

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
(`TauCeti.mpullback_globalFlow_comp_eq_symplectization`). This file proves what those results
ask of `ι`, and how the flow-out reads in the coordinates of the end:

* `ι` is smooth, an immersion and injective, since the end map is an injective local
  diffeomorphism on `(-ε, ∞) × ∂W`, `ε = collarWidth`;
* its range is the frontier of the image of `W`: that image is the sublevel `{f ≤ 0}` of the
  function `f = completionHeight`, at the regular value `0`, whose level is the slice `{0} × ∂W`;
* for `u > -ε`, `ψ_u (ι x)` is the point `(u, x)` of the end, since the lines of the end are
  integral curves of `Ŷ`.

It also identifies the range of the flow-out of the boundary of any Tau Ceti completion, for all
times: it is the set of points whose forward trajectory leaves `W`
(`TauCeti.IsLiouvilleCompletion.range_flowOf_comp`). Its complement, the set of points whose
forward trajectory stays in `W`, is the skeleton of the Liouville domain; the file defines no
skeleton, and shares its name with `Weinstein/Complement/Skeleton.lean` only in its basename.

## Main results

* `TauCeti.IsLiouvilleCompletion.range_flowOf_comp`: on a completion of `W`, the flow-out of an
  injective parametrization of the boundary of `W` has as range the complement of the points
  whose forward trajectory stays in `W`.
* `SymplecticGeometry.IsStrongFilling.contMDiff_completionEnd_zero`,
  `SymplecticGeometry.IsStrongFilling.injective_mfderiv_completionEnd_zero`,
  `SymplecticGeometry.IsStrongFilling.injective_completionEnd_zero`: `ι` is a smooth injective
  immersion.
* `SymplecticGeometry.IsStrongFilling.range_completionEnd_zero`: its range is the frontier of the
  image of `W`.
* `SymplecticGeometry.IsStrongFilling.flowOf_completionField_completionEnd_zero`: for `u > -ε`,
  the flow of `Ŷ` takes `ι x` to the point `(u, x)` of the end in time `u`.
* `SymplecticGeometry.IsStrongFilling.range_flowOf_completionField_completionEnd_zero`: the range
  of the flow-out of `ι` is the complement of the points whose forward trajectory stays in the
  image of `W`.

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

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {U : Set W}
  {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

namespace IsStrongFilling

variable (h : IsStrongFilling σ U Y)

/-- The inclusion `x ↦ (0, x)` of the boundary of `W` into its completion is smooth. -/
theorem contMDiff_completionEnd_zero :
    ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ fun x : (𝓡∂ (n + 1)).boundary W ↦ h.completionEnd (0, x) :=
  h.contMDiffOn_completionEnd.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    fun x ↦ ⟨(neg_lt_zero.2 h.collarWidth_pos : (0 : ℝ) ∈ Ioi (-h.collarWidth)), mem_univ x⟩

/-- The inclusion `x ↦ (0, x)` of the boundary of `W` into its completion is an immersion: its
differential is injective at every point. -/
theorem injective_mfderiv_completionEnd_zero (x : (𝓡∂ (n + 1)).boundary W) :
    Injective (mfderiv (𝓡 n) (𝓡 (n + 1))
      (fun x : (𝓡∂ (n + 1)).boundary W ↦ h.completionEnd (0, x)) x) := by
  have hε : (0 : ℝ) ∈ Ioi (-h.collarWidth) := neg_lt_zero.2 h.collarWidth_pos
  have hd := h.isLocalDiffeomorphOn_completionEnd ⟨(0, x), hε, mem_univ x⟩
  obtain ⟨e, he⟩ := hd.isInvertible_mfderiv (by simp)
  have hm := hd.mdifferentiableAt (by simp)
  intro v w hvw
  rw [← hm.mfderiv_apply_zero_mk, ← hm.mfderiv_apply_zero_mk, ← he] at hvw
  exact congrArg Prod.snd (e.injective hvw)

/-- The inclusion `x ↦ (0, x)` of the boundary of `W` into its completion is injective. -/
theorem injective_completionEnd_zero :
    Injective fun x : (𝓡∂ (n + 1)).boundary W ↦ h.completionEnd (0, x) := fun x y hxy ↦ by
  have hε : (0 : ℝ) ∈ Ioi (-h.collarWidth) := neg_lt_zero.2 h.collarWidth_pos
  exact congrArg Prod.snd (h.injOn_completionEnd ⟨hε, mem_univ x⟩ ⟨hε, mem_univ y⟩ hxy)

/-- The boundary of `W`, included in the completion as the slice `{0} × ∂W` of the end, is the
frontier of the image of `W`. -/
theorem range_completionEnd_zero :
    range (fun x : (𝓡∂ (n + 1)).boundary W ↦ h.completionEnd (0, x)) =
      frontier (range h.toCompletion) := by
  rw [← h.setOf_completionHeight_nonpos, IsRegularValue.frontier_setOfPred_le
    (isRegularValue_completionHeight le_rfl) h.contMDiff_completionHeight.continuous,
    setOf_completionHeight_eq (by linarith [h.collarWidth_pos]), singleton_prod, image_image,
    image_univ]

/-- **The flow-out of the boundary along the end.** For `u > -ε`, `ε = collarWidth`, the flow
of the Liouville field of the completion takes the boundary point `(0, x)` in time `u` to the
point `(u, x)` of the end. -/
theorem flowOf_completionField_completionEnd_zero {u : ℝ} (hu : -h.collarWidth < u)
    (x : (𝓡∂ (n + 1)).boundary W) :
    flowOf h.completionField u (h.completionEnd (0, x)) = h.completionEnd (u, x) := by
  have hε := h.collarWidth_pos
  simpa using ((h.isMIntegralCurveOn_completionEnd x).mono Ioo_subset_Ioi_self).flowOf_sub_eq
    (a := -h.collarWidth) (b := |u| + 1) (t₀ := 0) (t := u)
    (h.contMDiff_completionField.of_le (by simp)) ⟨by linarith, by positivity⟩
    ⟨hu, by linarith [le_abs_self u]⟩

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

end IsStrongFilling

end SymplecticGeometry

end
