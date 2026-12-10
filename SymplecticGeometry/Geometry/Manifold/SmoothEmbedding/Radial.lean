/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Radial
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Neighborhood
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Smooth embeddings of a vector space from injective immersions of a ball

Let `F` be a finite-dimensional real inner product space and `h : F → M` a map to a Hausdorff
manifold without boundary that is smooth near the closed ball `closedBall 0 R`, injective on it,
with injective differential at each of its points. Then for `r < R` there is a radial smooth
embedding `σ` of `F` onto `ball 0 R`, the identity on `ball 0 r`, such that `h ∘ σ` is a
smooth embedding of all of `F`. Being radial means `σ x = (g ‖x‖ / ‖x‖) • x` for a strictly
increasing `g : ℝ → ℝ` with `g 0 = 0`, so that `σ` maps each ray from `0` increasingly into
itself. The embedding `σ` is returned, not only `h ∘ σ`, so that properties of `h` along its
differential, such as total reality, can be carried to `h ∘ σ`.

The proof has two stages. First, `h` is a smooth embedding of an open set around the compact
ball (`TauCeti.exists_isOpen_isSmoothEmbedding_of_injOn`); the library's
`TauCeti.MorseChart.exists_isSmoothEmbedding_globalFlow_toChart_symm`
(`Morse/Core/FlowOut.lean`) uses the same stage for the flow-out of a ball. Second, a step
added here: precomposing with a radial smooth embedding of `F` onto `ball 0 R` that is the
identity on `ball 0 r` (`SymplecticGeometry.exists_isSmoothEmbedding_range_eq_ball_eqOn_id`)
gives a smooth embedding of all of `F`. Precomposing with Mathlib's `univBall` instead
(`Manifold.IsSmoothEmbedding.comp_univBall`) also gives a smooth embedding of `F`, but not one
that agrees with `h` on a smaller ball.

When `M` has the dimension of `F`, a map `h : F → M` that is injective on `closedBall 0 R` and a
smooth local diffeomorphism at each of its points therefore agrees on a larger ball with an open
embedding of `F` that is a smooth local diffeomorphism everywhere: `h ∘ σ` for a `σ` as above,
after enlarging the ball inside an open set on which `h` is injective and a local diffeomorphism
(`Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn`, `IsOpen.exists_gt_closedBall_subset`).

## Main results

* `SymplecticGeometry.exists_isSmoothEmbedding_eqOn_ball_of_injOn`: a radial smooth embedding
  `σ` of `F` onto `ball 0 R`, the identity on `ball 0 r`, with `h ∘ σ` a smooth embedding.
* `SymplecticGeometry.exists_isOpenEmbedding_isLocalDiffeomorph_eqOn_ball_of_injOn`: in equal
  dimension, an open embedding and smooth local diffeomorphism of `F` that agrees with `h` on a
  ball of radius greater than `R`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 1, §3, for immersions and
  embeddings.
-/

public section

open Function Metric Set Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A smooth embedding of `F` from an injective immersion of a ball.** Let `h : F → M` be
smooth on an open set `O` containing `closedBall 0 R`, with `0 < R`, injective on that ball and
with injective differential at each of its points, and let `r < R`. There is a smooth embedding
`σ : F → F` with range `ball 0 R` that is the identity on `ball 0 r`, such that `h ∘ σ` is a
smooth embedding of `F` in `M`. It is radial: there is a strictly increasing `g : ℝ → ℝ` with
`g 0 = 0` and `σ x = (g ‖x‖ / ‖x‖) • x` for every `x`. -/
theorem exists_isSmoothEmbedding_eqOn_ball_of_injOn {h : F → M} {O : Set F} (hO : IsOpen O)
    (hh : ContMDiffOn 𝓘(ℝ, F) I ∞ h O) {r R : ℝ} (hR : 0 < R) (hrR : r < R)
    (hRO : closedBall 0 R ⊆ O) (hinj : InjOn h (closedBall 0 R))
    (himm : ∀ x ∈ closedBall (0 : F) R, Injective (mfderiv 𝓘(ℝ, F) I h x)) :
    ∃ σ : F → F, Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ σ ∧ range σ = ball 0 R ∧
      EqOn σ id (ball 0 r) ∧ Manifold.IsSmoothEmbedding 𝓘(ℝ, F) I ∞ (h ∘ σ) ∧
      ∃ g : ℝ → ℝ, StrictMono g ∧ g 0 = 0 ∧ ∀ x, σ x = (g ‖x‖ / ‖x‖) • x := by
  -- `h` embeds an open set `V` around the closed ball.
  obtain ⟨V, hKV, -, hV⟩ := TauCeti.exists_isOpen_isSmoothEmbedding_of_injOn hO hh
    (isCompact_closedBall (0 : F) R) hRO hinj himm
  -- A radial embedding of `F` onto `ball 0 R`, the identity on `ball 0 r`.
  obtain ⟨σ, hσ, hσR, hσr, hσg⟩ :=
    exists_isSmoothEmbedding_range_eq_ball_eqOn_id (E := F) hR hrR
  have hσV (x : F) : σ x ∈ V := hKV (ball_subset_closedBall (hσR ▸ mem_range_self x))
  exact ⟨σ, hσ, hσR, hσr, hV.comp_of_boundaryless (hσ.codRestrict V hσV) (by simp), hσg⟩

/-- **A local diffeomorphism of all of `F` that agrees with `h` near a closed ball.** Let
`M` be a manifold modelled on `F`, and `h : F → M` injective on `closedBall 0 R`, with `0 ≤ R`,
and a smooth local diffeomorphism at each point of that ball. Then some open embedding
`κ : F → M` that is a smooth local diffeomorphism agrees with `h` on a ball of radius `r > R`. -/
theorem exists_isOpenEmbedding_isLocalDiffeomorph_eqOn_ball_of_injOn {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] {h : F → M}
    {R : ℝ} (hR : 0 ≤ R) (hinj : InjOn h (closedBall 0 R))
    (hh : IsLocalDiffeomorphOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h (closedBall 0 R)) :
    ∃ κ : F → M, IsOpenEmbedding κ ∧ IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ κ ∧
      ∃ r, R < r ∧ EqOn κ h (ball 0 r) := by
  -- `h` is injective and a local diffeomorphism on an open set `U` around the closed ball, and
  -- `U` contains a larger closed ball.
  obtain ⟨U, hU, hKU, hinjU, hhU⟩ := hinj.exists_isOpen_superset_isLocalDiffeomorphOn
    (isCompact_closedBall 0 R) fun x hx ↦ hh ⟨x, hx⟩
  obtain ⟨R', hR', hR'U⟩ := hU.exists_gt_closedBall_subset hKU
  obtain ⟨σ, -, -, hσ, hemb, -⟩ := exists_isSmoothEmbedding_eqOn_ball_of_injOn
    hU hhU.contMDiffOn (r := (R + R') / 2) (by linarith) (by linarith) hR'U (hinjU.mono hR'U)
    fun x hx ↦ ((hhU ⟨x, hR'U hx⟩).isInvertible_mfderiv (by simp)).injective
  have hd : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (h ∘ σ) :=
    hemb.isImmersion.isLocalDiffeomorph rfl (by simp)
  exact ⟨h ∘ σ, hd.isLocalHomeomorph.isOpenEmbedding_of_injective hemb.isEmbedding.injective, hd,
    (R + R') / 2, by linarith, fun x hx ↦ by simp [hσ hx]⟩

end SymplecticGeometry

end
