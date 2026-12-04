/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Radial
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Neighborhood
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Smooth embeddings of a vector space from injective immersions of a ball

Let `F` be a finite-dimensional real inner product space and `h : F → M` a map to a Hausdorff
manifold without boundary that is smooth near the closed ball `closedBall 0 R`, injective on it,
with injective differential at each of its points. Then for `r < R` there is a smooth embedding
`ι` of all of `F` that agrees with `h` on `ball 0 r`, and has the same range as `h` on
`ball 0 R`. It is `h` after a radial reparametrization: `ι x = h ((g ‖x‖ / ‖x‖) • x)` for a
strictly increasing `g : ℝ → ℝ` with `g 0 = 0`, so that on each ray from `0` it is `h` after an
increasing map of that ray into itself.

The proof has two stages. First, `h` is a smooth embedding of an open set around the compact
ball (`TauCeti.exists_isOpen_isSmoothEmbedding_of_injOn`); the library's
`TauCeti.MorseChart.exists_isSmoothEmbedding_globalFlow_toChart_symm`
(`Morse/Core/FlowOut.lean`) uses the same stage for the flow-out of a ball. Second, a step
added here: precomposing with a radial smooth embedding of `F` onto `ball 0 R` that is the
identity on `ball 0 r` (`SymplecticGeometry.exists_isSmoothEmbedding_range_eq_ball_eqOn_id`)
gives a smooth embedding of all of `F`. Precomposing with Mathlib's `univBall` instead
(`Manifold.IsSmoothEmbedding.comp_univBall`) also gives a smooth embedding of `F`, but not one
that agrees with `h` on a smaller ball.

## Main results

* `SymplecticGeometry.exists_isSmoothEmbedding_eqOn_ball_of_injOn`: a smooth embedding of `F`
  that agrees with `h` on `ball 0 r`, has range `h '' ball 0 R`, and is `h` after a radial
  reparametrization.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 1, §3, for immersions and
  embeddings.
-/

public section

open Function Metric Set
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A smooth embedding of `F` from an injective immersion of a ball.** Let `h : F → M` be
smooth on an open set `O` containing `closedBall 0 R`, with `0 < R`, injective on that ball and
with injective differential at each of its points. For `r < R` there is a smooth embedding
`ι : F → M` that agrees with `h` on `ball 0 r` and has range `h '' ball 0 R`. It is radial:
there is a strictly increasing `g : ℝ → ℝ` with `g 0 = 0` and `ι x = h ((g ‖x‖ / ‖x‖) • x)` for
every `x`. -/
theorem exists_isSmoothEmbedding_eqOn_ball_of_injOn {h : F → M} {O : Set F} (hO : IsOpen O)
    (hh : ContMDiffOn 𝓘(ℝ, F) I ∞ h O) {r R : ℝ} (hR : 0 < R) (hrR : r < R)
    (hRO : closedBall 0 R ⊆ O) (hinj : InjOn h (closedBall 0 R))
    (himm : ∀ x ∈ closedBall (0 : F) R, Injective (mfderiv 𝓘(ℝ, F) I h x)) :
    ∃ ι : F → M, Manifold.IsSmoothEmbedding 𝓘(ℝ, F) I ∞ ι ∧ EqOn ι h (ball 0 r) ∧
      range ι = h '' ball 0 R ∧
      ∃ g : ℝ → ℝ, StrictMono g ∧ g 0 = 0 ∧ ∀ x, ι x = h ((g ‖x‖ / ‖x‖) • x) := by
  -- `h` embeds an open set `V` around the closed ball.
  obtain ⟨V, hKV, -, hV⟩ := TauCeti.exists_isOpen_isSmoothEmbedding_of_injOn hO hh
    (isCompact_closedBall (0 : F) R) hRO hinj himm
  -- A radial embedding of `F` onto `ball 0 R`, the identity on `ball 0 r`.
  obtain ⟨σ, hσ, hσR, hσr, g, hg, hg0, hσg⟩ :=
    exists_isSmoothEmbedding_range_eq_ball_eqOn_id (E := F) hR hrR
  have hσV (x : F) : σ x ∈ V := hKV (ball_subset_closedBall (hσR ▸ mem_range_self x))
  refine ⟨h ∘ σ, hV.comp_of_boundaryless (hσ.codRestrict V hσV) (by simp),
    fun x hx ↦ by rw [comp_apply, hσr hx, id], by rw [range_comp, hσR], g, hg, hg0,
    fun x ↦ by rw [comp_apply, hσg]⟩

end SymplecticGeometry

end
