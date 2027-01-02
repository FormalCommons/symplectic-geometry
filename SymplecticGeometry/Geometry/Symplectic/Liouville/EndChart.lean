/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Liouville.Collar
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Truncation
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# The end chart of the completion of a strong filling

Let `(W, σ, U, Y)` be a strong filling with compact boundary and `Ŵ` its completion
(`SymplecticGeometry.IsStrongFilling.Completion`), with the end map
`completionEnd : ℝ × ∂W → Ŵ` in the Liouville time and `ε = collarWidth`. The end map is an
injective local diffeomorphism on `(-ε, ∞) × ∂W` (`injOn_completionEnd`,
`isLocalDiffeomorphOn_completionEnd`). This file makes it a diffeomorphism of the open set
`(-ε, ∞) × ∂W` onto an open set of `Ŵ`, with Tau Ceti's
`IsLocalDiffeomorph.diffeomorphOfInjective`, and shows that this diffeomorphism is a Liouville
collar (`SymplecticGeometry.IsLiouvilleCollar`) of the boundary `x ↦ toCompletion x` for the form
`ω̂`, the field `Ŷ` and the contact form `α = fillingContactForm σ Y`: its lines are the integral
curves of `Ŷ` (`isMIntegralCurveOn_completionEnd`), and it pulls `ω̂` and `ι_Ŷ ω̂ = -λ̂` back to
the symplectization forms `-d(eˢ α)` and `-eˢ α`.

It also shows that the time coordinate of the end goes to infinity in `Ŵ`. The smooth function
`completionHeight` of `Liouville/Truncation.lean` is the time `s` at the points `(s, x)` with
`s ≥ -ε / 4`, so the time of a point of the end is at most the larger of `-ε / 4` and its height
(`fst_le_max_completionHeight_completionEnd`). Hence a compact set, on which the height is
bounded, meets the end only at bounded times, and so does a convergent filter of points of the
end. Intersected with a sublevel of the height, the image of `[T, ∞) × K`, for `T > -ε` and
closed `K ⊆ ∂W`, lies in the compact image of some `[T, C] × K`; so it is closed.

## Main definitions

* `SymplecticGeometry.IsStrongFilling.completionEndDomain`: the open set `(-ε, ∞) × ∂W`.
* `SymplecticGeometry.IsStrongFilling.completionEndRange`: its open image in the completion.
* `SymplecticGeometry.IsStrongFilling.completionEndDiffeomorph`: the end map, as a diffeomorphism
  between them.

## Main results

* `SymplecticGeometry.IsStrongFilling.isLiouvilleCollar_completionEndDiffeomorph`: the end chart
  is a Liouville collar of `∂W` for `ω̂`, `Ŷ` and `α`.
* `SymplecticGeometry.IsStrongFilling.isClosed_completionEnd_image_Ici_prod`: for `T > -ε` and
  closed `K ⊆ ∂W`, the image of `[T, ∞) × K` is closed in the completion.
* `SymplecticGeometry.IsStrongFilling.exists_fst_le_of_completionEnd_mem`: a compact set of the
  completion meets the end only at bounded times.
* `SymplecticGeometry.IsStrongFilling.isBoundedUnder_le_fst_of_tendsto`: if points `(tᵢ, xᵢ)` of
  the end converge in the completion, then the times `tᵢ` are eventually bounded above.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  the completion on p. 148.
-/

public section

open Set Function TopologicalSpace Filter TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)]

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {U : Set W}
  {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

namespace IsStrongFilling

variable (h : IsStrongFilling σ U Y)

/-! ### The end map as a diffeomorphism -/

/-- The domain `(-ε, ∞) × ∂W` of the end chart, `ε = collarWidth`, as an open set. -/
noncomputable def completionEndDomain : Opens (ℝ × (𝓡∂ (n + 1)).boundary W) :=
  ⟨Ioi (-h.collarWidth) ×ˢ univ, isOpen_Ioi.prod isOpen_univ⟩

@[simp] theorem mem_completionEndDomain {q : ℝ × (𝓡∂ (n + 1)).boundary W} :
    q ∈ h.completionEndDomain ↔ -h.collarWidth < q.1 := by
  simp [completionEndDomain]

theorem coe_completionEndDomain :
    (h.completionEndDomain : Set (ℝ × (𝓡∂ (n + 1)).boundary W)) =
      Ioi (-h.collarWidth) ×ˢ univ :=
  (rfl)

/-- The end map, restricted to `(-ε, ∞) × ∂W`, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_completionEnd_comp_val :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞
      (fun q : h.completionEndDomain ↦ h.completionEnd q) :=
  IsLocalDiffeomorphOn.comp_subtypeVal (U := h.completionEndDomain)
    h.isLocalDiffeomorphOn_completionEnd

/-- The end map, restricted to `(-ε, ∞) × ∂W`, is injective. -/
theorem injective_completionEnd_comp_val :
    Injective (fun q : h.completionEndDomain ↦ h.completionEnd q) := fun _ _ hpq ↦
  Subtype.ext (h.injOn_completionEnd (Subtype.property _) (Subtype.property _) hpq)

/-- The image of `(-ε, ∞) × ∂W` under the end map, an open set of the completion. -/
noncomputable def completionEndRange : Opens h.Completion :=
  h.isLocalDiffeomorph_completionEnd_comp_val.image

theorem coe_completionEndRange :
    (h.completionEndRange : Set h.Completion) =
      h.completionEnd '' (Ioi (-h.collarWidth) ×ˢ univ) := by
  rw [image_eq_range]
  -- Mathlib states `IsLocalDiffeomorph.image_coe` for the carrier of the open set.
  exact h.isLocalDiffeomorph_completionEnd_comp_val.image_coe

/-- The image of `(-ε, ∞) × ∂W` under the end map is open in the completion. -/
theorem isOpen_completionEnd_image :
    IsOpen (h.completionEnd '' (Ioi (-h.collarWidth) ×ˢ univ)) :=
  h.coe_completionEndRange ▸ h.completionEndRange.isOpen

/-- The **end chart** of the completion: the end map as a diffeomorphism from `(-ε, ∞) × ∂W`
onto its open image. -/
noncomputable def completionEndDiffeomorph :
    h.completionEndDomain ≃ₘ⟮𝓘(ℝ).prod (𝓡 n), 𝓡 (n + 1)⟯ h.completionEndRange :=
  h.isLocalDiffeomorph_completionEnd_comp_val.diffeomorphOfInjective
    h.injective_completionEnd_comp_val

@[simp] theorem coe_completionEndDiffeomorph_apply (q : h.completionEndDomain) :
    (h.completionEndDiffeomorph q : h.Completion) = h.completionEnd q :=
  IsLocalDiffeomorph.coe_diffeomorphOfInjective_apply _ _ q

/-- Pulling a form back along the end chart, read in the completion, is pulling it back along the
end map and restricting to `(-ε, ∞) × ∂W`. -/
private theorem mpullback_completionEndDiffeomorph {k : ℕ}
    (γ : RoughForm (𝓡 (n + 1)) h.Completion ℝ k) :
    mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1))
        (fun q ↦ (h.completionEndDiffeomorph q : h.Completion)) γ =
      mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n))
        (Subtype.val : h.completionEndDomain → ℝ × (𝓡∂ (n + 1)).boundary W)
        (mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) h.completionEnd γ) := by
  funext q
  have hq : q.val ∈ Ioi (-h.collarWidth) ×ˢ univ :=
    ⟨h.mem_completionEndDomain.1 q.property, trivial⟩
  have hΦ : (fun q ↦ (h.completionEndDiffeomorph q : h.Completion)) =
      h.completionEnd ∘ Subtype.val :=
    funext h.coe_completionEndDiffeomorph_apply
  rw [hΦ]
  exact mpullback_comp_at mdifferentiableAt_subtypeVal
    ((h.isLocalDiffeomorphOn_completionEnd ⟨q.val, hq⟩).mdifferentiableAt (by simp)) γ

/-- **The end chart is a Liouville collar.** The end map, as a diffeomorphism from
`(-ε, ∞) × ∂W` onto its open image, is a Liouville collar of the boundary `x ↦ toCompletion x`
for the form `ω̂` and the field `Ŷ` of the completion and the contact form
`α = fillingContactForm σ Y`: it starts on the boundary, its lines are integral curves of `Ŷ`,
and it pulls `ω̂` back to `-d(eˢ α)` and `ι_Ŷ ω̂` back to `-eˢ α`. -/
theorem isLiouvilleCollar_completionEndDiffeomorph :
    IsLiouvilleCollar h.completionForm h.completionField
      (fun x : (𝓡∂ (n + 1)).boundary W ↦ h.toCompletion x)
      (fillingContactForm σ h.fieldSection) h.completionEndDiffeomorph h.completionEnd where
  zero_mem x := by simp [h.collarWidth_pos]
  mem_of_mem p hp s hs := by
    rw [mem_completionEndDomain] at hp ⊢
    rcases le_total 0 p.1 with h0 | h0
    · rw [uIcc_of_le h0] at hs
      linarith [h.collarWidth_pos, hs.1]
    · rw [uIcc_of_ge h0] at hs
      linarith [hs.1]
  coe_apply := h.coe_completionEndDiffeomorph_apply
  apply_zero := h.completionEnd_zero
  isMIntegralCurveOn x := (h.isMIntegralCurveOn_completionEnd x).mono fun _ ht ↦
    (h.mem_completionEndDomain).1 ht
  mpullback_eq := by
    rw [mpullback_completionEndDiffeomorph]
    funext q
    rw [mpullback_subtype_val_apply, mpullback_subtype_val_apply,
      h.mpullback_completionEnd_completionForm q.val
        ⟨h.mem_completionEndDomain.1 q.property, trivial⟩]
  mpullback_interior_eq := by
    rw [mpullback_completionEndDiffeomorph, interior_completionField_completionForm]
    funext q
    rw [mpullback_subtype_val_apply, mpullback_subtype_val_apply, NegMemClass.coe_neg, map_neg,
      Pi.neg_apply, h.mpullback_completionEnd_completionPrimitive q.val
        ⟨h.mem_completionEndDomain.1 q.property, trivial⟩,
      SmoothForm.symplectization_neg, NegMemClass.coe_neg, Pi.neg_apply]

/-! ### Times along the end -/

variable {h}

/-- The time `s` of a point `(s, x)` of the end is at most the larger of `-ε / 4` and the value of
`completionHeight` at it. -/
theorem fst_le_max_completionHeight_completionEnd (q : ℝ × (𝓡∂ (n + 1)).boundary W) :
    q.1 ≤ max (h.completionHeight (h.completionEnd q)) (-h.collarWidth / 4) := by
  rcases le_or_gt (-h.collarWidth / 4) q.1 with hq | hq
  · exact (completionHeight_completionEnd hq).ge.trans (le_max_left _ _)
  · exact hq.le.trans (le_max_right _ _)

/-- **The time goes to infinity along the end.** A compact set of the completion meets the end
only at bounded times. -/
theorem exists_fst_le_of_completionEnd_mem {K : Set h.Completion} (hK : IsCompact K) :
    ∃ T, ∀ q : ℝ × (𝓡∂ (n + 1)).boundary W, h.completionEnd q ∈ K → q.1 ≤ T := by
  obtain ⟨C, hC⟩ := (hK.bddAbove_image h.contMDiff_completionHeight.continuous.continuousOn)
  exact ⟨max C (-h.collarWidth / 4), fun q hq ↦ (fst_le_max_completionHeight_completionEnd q).trans
    (max_le_max_right _ (hC (mem_image_of_mem _ hq)))⟩

/-- **The time goes to infinity along the end.** If points `(tᵢ, xᵢ)` of the end converge in the
completion, then the times `tᵢ` are eventually bounded above. -/
theorem isBoundedUnder_le_fst_of_tendsto {ι : Type*} {l : Filter ι}
    {q : ι → ℝ × (𝓡∂ (n + 1)).boundary W} {z : h.Completion}
    (hq : Tendsto (fun i ↦ h.completionEnd (q i)) l (𝓝 z)) :
    IsBoundedUnder (· ≤ ·) l fun i ↦ (q i).1 := by
  have hz := (h.contMDiff_completionHeight.continuous.tendsto z).comp hq
  obtain ⟨C, hC⟩ := hz.isBoundedUnder_le
  refine ⟨max C (-h.collarWidth / 4), eventually_map.2 ?_⟩
  filter_upwards [eventually_map.1 hC] with i (hi : h.completionHeight (h.completionEnd (q i)) ≤ C)
  exact (fst_le_max_completionHeight_completionEnd (q i)).trans (max_le_max_right _ hi)

/-! ### Closed flow-outs -/

/-- **Closed flow-outs.** For `T > -ε` and a closed set `K ⊆ ∂W`, the image of `[T, ∞) × K`
under the end map is closed in the completion. -/
theorem isClosed_completionEnd_image_Ici_prod {T : ℝ} (hT : -h.collarWidth < T)
    {K : Set ((𝓡∂ (n + 1)).boundary W)} (hK : IsClosed K) :
    IsClosed (h.completionEnd '' (Ici T ×ˢ K)) := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  set C := max (h.completionHeight z) (-h.collarWidth / 4) + 1
  -- Below the level `C` of the height, the flow-out lies in the image of `[T, C] × K`.
  have hA : IsCompact (h.completionEnd '' (Icc T C ×ˢ K)) :=
    (isCompact_Icc.prod hK.isCompact).image_of_continuousOn
      (h.contMDiffOn_completionEnd.continuousOn.mono
        (prod_mono (fun _ hs ↦ hT.trans_le hs.1) (subset_univ K)))
  have hV : IsOpen {w | h.completionHeight w < C} :=
    isOpen_lt h.contMDiff_completionHeight.continuous continuous_const
  have hzV : z ∈ {w | h.completionHeight w < C} := by
    rw [mem_ofPred_eq]
    linarith [le_max_left (h.completionHeight z) (-h.collarWidth / 4)]
  have hsub : {w | h.completionHeight w < C} ∩ h.completionEnd '' (Ici T ×ˢ K) ⊆
      h.completionEnd '' (Icc T C ×ˢ K) := by
    rintro _ ⟨hw, q, ⟨hqT, hqK⟩, rfl⟩
    refine ⟨q, ⟨⟨hqT, ?_⟩, hqK⟩, rfl⟩
    have := fst_le_max_completionHeight_completionEnd (h := h) q
    have hC : -h.collarWidth / 4 < C := by
      linarith [le_max_right (h.completionHeight z) (-h.collarWidth / 4)]
    exact this.trans (max_le hw.le hC.le)
  have hz' := closure_mono hsub (hV.inter_closure ⟨hzV, hz⟩)
  rw [hA.isClosed.closure_eq] at hz'
  exact image_mono (prod_mono Icc_subset_Ici_self subset_rfl) hz'

end IsStrongFilling

end SymplecticGeometry

end
