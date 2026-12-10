/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.ConnectedSum.Annulus

import SymplecticGeometry.Geometry.Manifold.Orientation.Sign
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Radial
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-!
# Connected sums along balls given near the closed unit ball

McDuff and Salamon form the connected sum from embeddings of the closed unit ball `B` of the
model space `E`, each the restriction of a smooth embedding of an open neighbourhood `U` of `B`.
The library's `SymplecticGeometry.ConnectedSum.AnnulusSum` takes instead balls `ι : E → M` that
are open embeddings and smooth local diffeomorphisms on all of `E`, although it reads them only
on the open unit ball. This file closes the gap.

A map `ι : E → M` that is injective on an open set `U ⊇ B` and a smooth local diffeomorphism at
each point of `U` agrees on a ball of radius `r > 1` with a ball `κ : E → M` defined on all of
`E` (`SymplecticGeometry.ConnectedSum.exists_eqOn_ball_of_injOn`): `κ = ι ∘ σ` for a radial
smooth embedding `σ` of `E` onto a ball inside `U` that is the identity on the smaller ball, by
the library's `SymplecticGeometry.exists_isSmoothEmbedding_eqOn_ball_of_injOn`. The extension
`SymplecticGeometry.ConnectedSum.extendBall ι` is such a `κ`, chosen once for all.

The connected sum `AnnulusSum` along the extensions of `ι₁` and `ι₂` is then the connected sum of
the book along `ι₁` and `ι₂` themselves: its pieces are `M_i \ ι_i (closedBall 0 ε²)`
(`SymplecticGeometry.ConnectedSum.mem_piece_extendBall_iff`), and it identifies `ι₁ ξ` with
`ι₂ (Φ (inversion 0 ε ξ))` for `ξ` in the annulus `ε² < ‖ξ‖ < 1`
(`SymplecticGeometry.ConnectedSum.AnnulusSum.inl_eq_inr_extendBall_iff`), with no reference to the
values of the extensions outside `B`. The independence of the oriented connected sum from its
choices, `AnnulusSum.exists_diffeomorph_isOrientationPreservingAt`, therefore holds for balls given
on neighbourhoods of `B` (`AnnulusSum.exists_diffeomorph_extendBall_isOrientationPreservingAt`).

## Main definitions and results

* `SymplecticGeometry.ConnectedSum.exists_eqOn_ball_of_injOn`: a ball defined on all of `E` that
  agrees with `ι` on a ball of radius greater than `1`.
* `SymplecticGeometry.ConnectedSum.extendBall`: a chosen such ball, with
  `isOpenEmbedding_extendBall`, `isLocalDiffeomorph_extendBall`,
  `extendBall_eventuallyEq` (it agrees with `ι` near each point of `B`) and
  `isOrientationPreservingAt_extendBall`.
* `AnnulusSum.exists_diffeomorph_extendBall_isOrientationPreservingAt`, in the namespace
  `SymplecticGeometry.ConnectedSum`: for connected summands, the oriented connected sums for
  two choices of balls given on neighbourhoods of `B`, of `Φ` and of `ε` are diffeomorphic by an
  orientation-preserving diffeomorphism.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1, Exercise 7.1.4.
-/

public section

universe u

open Function Metric Set EuclideanGeometry
open scoped Manifold ContDiff Topology
open TauCeti.Manifold.Orientation Topology

namespace SymplecticGeometry.ConnectedSum

section Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : E → M} {U : Set E}

/-- Let `ι : E → M` be injective on an open set `U` containing the closed unit ball, and a smooth
local diffeomorphism at each point of `U`. Then some ball `κ : E → M`, an open embedding and a
smooth local diffeomorphism of all of `E`, agrees with `ι` on a ball of radius `r > 1`. -/
theorem exists_eqOn_ball_of_injOn (hU : IsOpen U) (hBU : closedBall 0 1 ⊆ U)
    (hinj : InjOn ι U) (hι : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι x) :
    ∃ κ : E → M, IsOpenEmbedding κ ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ κ ∧
      ∃ r, 1 < r ∧ EqOn κ ι (ball 0 r) := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : E) 1).exists_cthickening_subset_open hU hBU
  rw [cthickening_closedBall hδ.le zero_le_one] at hδU
  obtain ⟨σ, -, -, hσ, hemb, -⟩ := exists_isSmoothEmbedding_eqOn_ball_of_injOn hU
    (fun x hx ↦ (hι x hx).contMDiffAt.contMDiffWithinAt) (r := 1 + δ / 2) (by positivity)
    (by linarith) hδU (hinj.mono hδU) fun x hx ↦ by
      obtain ⟨e, he⟩ := (hι x (hδU hx)).isInvertible_mfderiv (by simp)
      rw [← he]
      exact e.injective
  have hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ι ∘ σ) :=
    hemb.isImmersion.isLocalDiffeomorph rfl (by simp)
  exact ⟨ι ∘ σ, hd.isLocalHomeomorph.isOpenEmbedding_of_injective hemb.isEmbedding.injective, hd,
    1 + δ / 2, by linarith, fun x hx ↦ by simp [hσ hx]⟩

open scoped Classical in
/-- A ball defined on all of `E` that extends `ι` from a neighbourhood of the closed unit ball:
an open embedding and smooth local diffeomorphism of `E` that agrees with `ι` on a ball of radius
greater than `1`, chosen once for all. Such a ball exists when `ι` is injective on an open set
containing the closed unit ball and a smooth local diffeomorphism at each of its points
(`exists_eqOn_ball_of_injOn`); otherwise `extendBall ι` is `ι`. -/
noncomputable def extendBall (ι : E → M) : E → M :=
  if h : ∃ κ : E → M, IsOpenEmbedding κ ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ κ ∧
      ∃ r, 1 < r ∧ EqOn κ ι (ball 0 r) then h.choose else ι

variable (hU : IsOpen U) (hBU : closedBall 0 1 ⊆ U) (hinj : InjOn ι U)
  (hι : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι x)
include hU hBU hinj hι

/-- For `ι` injective on an open set containing the closed unit ball and a smooth local
diffeomorphism at each of its points, `extendBall ι` is an open embedding and a smooth local
diffeomorphism of `E` that agrees with `ι` on a ball of radius greater than `1`. -/
theorem extendBall_spec :
    IsOpenEmbedding (extendBall ι) ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extendBall ι) ∧
      ∃ r, 1 < r ∧ EqOn (extendBall ι) ι (ball 0 r) := by
  have h := exists_eqOn_ball_of_injOn hU hBU hinj hι
  simp only [extendBall, h, ↓reduceDIte]
  exact h.choose_spec

/-- The extension of a ball given near the closed unit ball is an open embedding. -/
theorem isOpenEmbedding_extendBall : IsOpenEmbedding (extendBall ι) :=
  (extendBall_spec hU hBU hinj hι).1

/-- The extension of a ball given near the closed unit ball is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_extendBall :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extendBall ι) :=
  (extendBall_spec hU hBU hinj hι).2.1

/-- The extension of a ball given near the closed unit ball agrees with it near each point of
the closed unit ball. -/
theorem extendBall_eventuallyEq {ξ : E} (hξ : ξ ∈ closedBall (0 : E) 1) :
    extendBall ι =ᶠ[𝓝 ξ] ι := by
  obtain ⟨r, hr, h⟩ := (extendBall_spec hU hBU hinj hι).2.2
  exact h.eventuallyEq_of_mem (isOpen_ball.mem_nhds (closedBall_subset_ball hr hξ))

/-- The extension of a ball given near the closed unit ball agrees with it on that ball. -/
theorem extendBall_apply {ξ : E} (hξ : ξ ∈ closedBall (0 : E) 1) : extendBall ι ξ = ι ξ :=
  (extendBall_eventuallyEq hU hBU hinj hι hξ).eq_of_nhds

/-- The extension of a ball given near the closed unit ball preserves orientation at each point
of that ball where the ball does. -/
theorem isOrientationPreservingAt_extendBall {ι' : Type*} [Fintype ι']
    {oE : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E ι'} {o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M ι'}
    {ξ : E} (hξ : ξ ∈ closedBall (0 : E) 1) (h : IsOrientationPreservingAt oE o ι ξ) :
    IsOrientationPreservingAt oE o (extendBall ι) ξ :=
  h.congr_of_eventuallyEq (extendBall_eventuallyEq hU hBU hinj hι hξ).symm

/-- For `ε² ≤ 1`, a point lies in the piece of the extension of a ball given near the closed unit
ball exactly when it is not the image under the ball itself of a point of norm at most `ε²`. -/
theorem mem_piece_extendBall_iff {ε : ℝ} (hε : ε ^ 2 ≤ 1) {x : M} :
    x ∈ piece (extendBall ι) ε (isOpenEmbedding_extendBall hU hBU hinj hι).continuous ↔
      x ∉ ι '' closedBall 0 (ε ^ 2) := by
  rw [mem_piece_iff, Set.image_congr fun ξ hξ ↦ extendBall_apply hU hBU hinj hι
    (closedBall_subset_closedBall hε hξ)]

end Extension

section Gluing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E M₁] [IsManifold 𝓘(ℝ, E) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace E M₂] [IsManifold 𝓘(ℝ, E) ∞ M₂] [T2Space M₁] [T2Space M₂]
  {ι₁ : E → M₁} {ι₂ : E → M₂} {U₁ U₂ : Set E}
  (hU₁ : IsOpen U₁) (hBU₁ : closedBall 0 1 ⊆ U₁) (hinj₁ : InjOn ι₁ U₁)
  (hι₁ : ∀ x ∈ U₁, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι₁ x)
  (hU₂ : IsOpen U₂) (hBU₂ : closedBall 0 1 ⊆ U₂) (hinj₂ : InjOn ι₂ U₂)
  (hι₂ : ∀ x ∈ U₂, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι₂ x)
  (Φ : E ≃ₗᵢ[ℝ] E) {ε : ℝ} (hε : ε ≠ 0)

/-- In the connected sum along the extensions of balls `ι₁` and `ι₂` given near the closed unit
ball, a point `x` of the first piece and a point `y` of the second are equal exactly when
`x = ι₁ ξ` and `y = ι₂ (Φ (inversion 0 ε ξ))` for some `ξ` with `ε² < ‖ξ‖ < 1`. -/
theorem AnnulusSum.inl_eq_inr_extendBall_iff
    {x : piece (extendBall ι₁) ε (isOpenEmbedding_extendBall hU₁ hBU₁ hinj₁ hι₁).continuous}
    {y : piece (extendBall ι₂) ε (isOpenEmbedding_extendBall hU₂ hBU₂ hinj₂ hι₂).continuous} :
    GluedAlong.inl (overlapDiffeomorph (isOpenEmbedding_extendBall hU₁ hBU₁ hinj₁ hι₁)
        (isLocalDiffeomorph_extendBall hU₁ hBU₁ hinj₁ hι₁)
        (isOpenEmbedding_extendBall hU₂ hBU₂ hinj₂ hι₂)
        (isLocalDiffeomorph_extendBall hU₂ hBU₂ hinj₂ hι₂) Φ hε).toHomeomorph x =
      GluedAlong.inr (overlapDiffeomorph (isOpenEmbedding_extendBall hU₁ hBU₁ hinj₁ hι₁)
        (isLocalDiffeomorph_extendBall hU₁ hBU₁ hinj₁ hι₁)
        (isOpenEmbedding_extendBall hU₂ hBU₂ hinj₂ hι₂)
        (isLocalDiffeomorph_extendBall hU₂ hBU₂ hinj₂ hι₂) Φ hε).toHomeomorph y ↔
      ∃ ξ : E, ξ ∈ annulus E (ε ^ 2) 1 ∧ (x : M₁) = ι₁ ξ ∧
        (y : M₂) = ι₂ (Φ (inversion 0 ε ξ)) := by
  rw [AnnulusSum.inl_eq_inr_iff]
  refine exists_congr fun ξ ↦ and_congr_right fun hξ ↦ ?_
  have hξ1 : ξ ∈ closedBall (0 : E) 1 := by
    simpa using (mem_annulus.1 hξ).2.le
  have hη1 : Φ (inversion 0 ε ξ) ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact (mem_annulus.1 ((inversion_mem_annulus_iff hε).2 hξ)).2.le
  rw [extendBall_apply hU₁ hBU₁ hinj₁ hι₁ hξ1, extendBall_apply hU₂ hBU₂ hinj₂ hι₂ hη1]

end Gluing

section Orientation


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {ι : Type*} [Fintype ι]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E M₁] [IsManifold 𝓘(ℝ, E) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace E M₂] [IsManifold 𝓘(ℝ, E) ∞ M₂] [T2Space M₁] [T2Space M₂]
  [PreconnectedSpace M₁] [PreconnectedSpace M₂]
  {o₁ : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M₁ ι}
  {o₂ : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M₂ ι}

/-- **The connected sum of McDuff–Salamon does not depend on its choices, for balls given near
the closed unit ball.** Let `M₁` and `M₂` be connected Hausdorff smooth manifolds modelled on a
nontrivial finite-dimensional real inner product space `E`, with orientations `o₁` and `o₂`. For
`i = 1, 2` let `ι_i : E → M_i` be injective on an open set `U_i` containing the closed unit ball,
a smooth local diffeomorphism at each point of `U_i`, and orientation-preserving on the open unit
ball from an orientation `oE` of `E`; let `Φ` be a linear isometry of `E` of negative determinant
and `0 < ε` with `ε² < 1`. Take another such choice `ι₁'`, `ι₂'` (on `U₁'`, `U₂'`), `Φ'`, `ε'`,
for an orientation `oE'` of `E`. Then the two connected sums `AnnulusSum` along the extensions
`extendBall ι_i` and `extendBall ι_i'`, which are the connected sums of the book along the given
balls (`AnnulusSum.inl_eq_inr_extendBall_iff`, `mem_piece_extendBall_iff`), with their orientations
`AnnulusSum.orientation`, are diffeomorphic by an orientation-preserving diffeomorphism.

Milestone: *Disc theorem*. -/
theorem AnnulusSum.exists_diffeomorph_extendBall_isOrientationPreservingAt
    {ι₁ ι₁' : E → M₁} {ι₂ ι₂' : E → M₂} {U₁ U₂ U₁' U₂' : Set E}
    (hU₁ : IsOpen U₁) (hBU₁ : closedBall 0 1 ⊆ U₁) (hinj₁ : InjOn ι₁ U₁)
    (hι₁ : ∀ x ∈ U₁, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι₁ x)
    (hU₂ : IsOpen U₂) (hBU₂ : closedBall 0 1 ⊆ U₂) (hinj₂ : InjOn ι₂ U₂)
    (hι₂ : ∀ x ∈ U₂, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι₂ x)
    (Φ : E ≃ₗᵢ[ℝ] E) (hΦ : LinearMap.det (Φ.toLinearEquiv : E →ₗ[ℝ] E) < 0) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ^ 2 < 1) (oE : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E ι)
    (ho₁ : ∀ ξ ∈ ball (0 : E) 1, IsOrientationPreservingAt oE o₁ ι₁ ξ)
    (ho₂ : ∀ ξ ∈ ball (0 : E) 1, IsOrientationPreservingAt oE o₂ ι₂ ξ)
    (hU₁' : IsOpen U₁') (hBU₁' : closedBall 0 1 ⊆ U₁') (hinj₁' : InjOn ι₁' U₁')
    (hι₁' : ∀ x ∈ U₁', IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι₁' x)
    (hU₂' : IsOpen U₂') (hBU₂' : closedBall 0 1 ⊆ U₂') (hinj₂' : InjOn ι₂' U₂')
    (hι₂' : ∀ x ∈ U₂', IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι₂' x)
    (Φ' : E ≃ₗᵢ[ℝ] E) (hΦ' : LinearMap.det (Φ'.toLinearEquiv : E →ₗ[ℝ] E) < 0) {ε' : ℝ}
    (hε' : 0 < ε') (hε₁' : ε' ^ 2 < 1) (oE' : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E ι)
    (ho₁' : ∀ ξ ∈ ball (0 : E) 1, IsOrientationPreservingAt oE' o₁ ι₁' ξ)
    (ho₂' : ∀ ξ ∈ ball (0 : E) 1, IsOrientationPreservingAt oE' o₂ ι₂' ξ) :
    ∃ Ψ : AnnulusSum (isOpenEmbedding_extendBall hU₁ hBU₁ hinj₁ hι₁)
        (isLocalDiffeomorph_extendBall hU₁ hBU₁ hinj₁ hι₁)
        (isOpenEmbedding_extendBall hU₂ hBU₂ hinj₂ hι₂)
        (isLocalDiffeomorph_extendBall hU₂ hBU₂ hinj₂ hι₂) Φ hε.ne' ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯
        AnnulusSum (isOpenEmbedding_extendBall hU₁' hBU₁' hinj₁' hι₁')
          (isLocalDiffeomorph_extendBall hU₁' hBU₁' hinj₁' hι₁')
          (isOpenEmbedding_extendBall hU₂' hBU₂' hinj₂' hι₂')
          (isLocalDiffeomorph_extendBall hU₂' hBU₂' hinj₂' hι₂') Φ' hε'.ne', ∀ p,
      IsOrientationPreservingAt
        (AnnulusSum.orientation o₁ o₂ oE _ _ _ _ Φ hΦ hε hε₁
          (fun ξ hξ ↦ isOrientationPreservingAt_extendBall hU₁ hBU₁ hinj₁ hι₁
            (ball_subset_closedBall hξ) (ho₁ ξ hξ))
          (fun ξ hξ ↦ isOrientationPreservingAt_extendBall hU₂ hBU₂ hinj₂ hι₂
            (ball_subset_closedBall hξ) (ho₂ ξ hξ)))
        (AnnulusSum.orientation o₁ o₂ oE' _ _ _ _ Φ' hΦ' hε' hε₁'
          (fun ξ hξ ↦ isOrientationPreservingAt_extendBall hU₁' hBU₁' hinj₁' hι₁'
            (ball_subset_closedBall hξ) (ho₁' ξ hξ))
          (fun ξ hξ ↦ isOrientationPreservingAt_extendBall hU₂' hBU₂' hinj₂' hι₂'
            (ball_subset_closedBall hξ) (ho₂' ξ hξ))) Ψ p :=
  AnnulusSum.exists_diffeomorph_isOrientationPreservingAt o₁ o₂ oE _ _ _ _ Φ hΦ hε hε₁ _ _ _ _ _ _
    Φ' hΦ' hε' hε₁' oE' _ _

end Orientation

end SymplecticGeometry.ConnectedSum

end
