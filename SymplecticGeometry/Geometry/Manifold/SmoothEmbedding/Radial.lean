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
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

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
smooth local diffeomorphism near it therefore agrees on a larger ball with an open embedding of
`F` that is a smooth local diffeomorphism everywhere: `h ∘ σ` for a `σ` as above, after
thickening the ball inside an open set that `h` embeds.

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
`M` be a manifold modelled on `F`, and `h : F → M` a smooth local diffeomorphism on an open set
`U` containing `closedBall 0 R`, with `0 ≤ R`, and injective on that ball. Then some open
embedding `κ : F → M` that is a smooth local diffeomorphism agrees with `h` on a ball of radius
`r > R`. -/
theorem exists_isOpenEmbedding_isLocalDiffeomorph_eqOn_ball_of_injOn {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] {h : F → M}
    {U : Set F} (hU : IsOpen U) {R : ℝ} (hR : 0 ≤ R) (hRU : closedBall 0 R ⊆ U)
    (hinj : InjOn h (closedBall 0 R)) (hh : IsLocalDiffeomorphOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h U) :
    ∃ κ : F → M, IsOpenEmbedding κ ∧ IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ κ ∧
      ∃ r, R < r ∧ EqOn κ h (ball 0 r) := by
  have himm (x : F) (hx : x ∈ U) : Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h x) :=
    ((hh ⟨x, hx⟩).isInvertible_mfderiv (by simp)).injective
  -- `h` is injective on an open set `V` around the closed ball, which contains a larger one.
  obtain ⟨V, hKV, hVU, hV⟩ := TauCeti.exists_isOpen_isSmoothEmbedding_of_injOn hU hh.contMDiffOn
    (isCompact_closedBall 0 R) hRU hinj fun x hx ↦ himm x (hRU hx)
  have hinjV : InjOn h V := fun x hx y hy hxy ↦
    congrArg Subtype.val (hV.isEmbedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : F) R).exists_cthickening_subset_open
    V.isOpen hKV
  rw [cthickening_closedBall hδ.le hR] at hδV
  obtain ⟨σ, -, -, hσ, hemb, -⟩ := exists_isSmoothEmbedding_eqOn_ball_of_injOn hU hh.contMDiffOn
    (r := R + δ / 2) (by positivity) (by linarith) (hδV.trans hVU) (hinjV.mono hδV)
    fun x hx ↦ himm x (hVU (hδV hx))
  have hd : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (h ∘ σ) :=
    hemb.isImmersion.isLocalDiffeomorph rfl (by simp)
  exact ⟨h ∘ σ, hd.isLocalHomeomorph.isOpenEmbedding_of_injective hemb.isEmbedding.injective, hd,
    R + δ / 2, by linarith, fun x hx ↦ by simp [hσ hx]⟩

end SymplecticGeometry

end
