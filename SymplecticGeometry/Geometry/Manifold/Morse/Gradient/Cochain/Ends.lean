/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Breaks
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
import SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Charts
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Corners

/-!
# The ends of the one-dimensional spaces of broken trajectories

Let the negative gradient of a Morse function `f` for a metric `g` on a compact manifold `M` be
Morse–Smale, and let `x` and `y` be critical points with `ind x = ind y + 2`. The space of broken
trajectories from `x` to `y` is then a compact one-dimensional manifold with boundary, whose
boundary points are the broken trajectories, once broken. This file studies its ends: their local
shape, and, by the oriented count of the ends of such a space, the cancellation of the products of
Weber's signs of the pairs of rigid trajectories through an intermediate critical point, which
gives `δ² = 0` for the Morse coboundary.

## The local shape

The charts of
`SymplecticGeometry.IsMorseSmaleGradient.exists_openPartialHomeomorph_brokenTrajectorySpace`
(`Morse/Gradient/Corners.lean`), with values in the half-line `EuclideanQuadrant 1`, have the
number of breaks of a point as the depth of its image. So a point with a break is sent to `0`, and
a point without a break to a positive number (`EuclideanQuadrant.depthAt_pos_iff_val_eq_zero`).
Read in `EuclideanHalfSpace 1`, which has the same points, these charts give, by the lemmas of
`Instances/HalfLine/Charts.lean`, the two local models that Tau Ceti's
`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico` takes
as hypotheses:

* `IsMorseSmaleGradient.exists_homeomorph_Ico_brokenTrajectorySpace`: a point with a break has a
  neighbourhood `N` with a homeomorphism `[0, ε) ≃ₜ N` sending `0` to it;
* `IsMorseSmaleGradient.exists_homeomorph_isOpen_brokenTrajectorySpace`: a point without a break
  has a neighbourhood homeomorphic to an open subset of `ℝ`.

That theorem also asks for a compact Hausdorff space: the space of broken trajectories is compact
by `SymplecticGeometry.compactSpace_brokenTrajectorySpace_negGradientFlow`, and Hausdorff as a
subspace of the functions into `M`.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*][Weber2006], Proposition 4.4.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], Theorem 2.3.
-/

public section

open Set Topology TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- At a point `γ` of a one-dimensional space of broken trajectories, a chart with values in the
half-line `EuclideanHalfSpace 1` whose source contains `γ` and that sends `γ` to a point of
coordinate `0` exactly when `γ` has a break. -/
private theorem IsMorseSmaleGradient.exists_openPartialHomeomorph_halfLine_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y) :
    ∃ e : OpenPartialHomeomorph ((negGradientFlow g hf).brokenTrajectorySpace f lv x y)
        (EuclideanHalfSpace 1), γ ∈ e.source ∧
      ((e γ).val 0 = 0 ↔
        (negGradientBrokenTrajectoryBreaks g hf lv x y
          (γ : lv ⁻¹' Ioo (f y) (f x) → M)).Nonempty) := by
  obtain ⟨e, he, hdep⟩ := hMS.exists_openPartialHomeomorph_brokenTrajectorySpace hmorse hg hf
    (n := 1) (by omega) hdense hlv γ
  -- `EuclideanQuadrant 1` and `EuclideanHalfSpace 1` are the same subset of `ℝ¹`.
  refine ⟨e.transHomeomorph ((Homeomorph.refl _).subtype fun _ ↦ by simp [Fin.forall_fin_one]),
    he, ?_⟩
  rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
    Homeomorph.subtype_apply_coe, Homeomorph.refl_apply, id_eq,
    ← EuclideanQuadrant.depthAt_pos_iff_val_eq_zero, hdep γ he]
  exact negGradientBrokenTrajectoryNumBreaks_pos_iff g hf
    (fun q _ ↦ hmorse.eventually_eq_of_mem_criticalPoints q) _

/-- **The points with a break of a one-dimensional space of broken trajectories are ends.** Let the
negative gradient of a Morse function `f` for `g` be Morse–Smale, with the Riemannian structure of
`g`, let `x` and `y` be points with `ind x = ind y + 2`, and let `lv` be levels dense between
`f y` and `f x`, none of those strictly between `f y` and `f x` a critical value. Then every broken
trajectory `γ` from `x` to `y` with a break has a neighbourhood `N` in the space of broken
trajectories with a homeomorphism `[0, ε) ≃ₜ N`, for some `ε > 0`, that sends `0` to `γ`. -/
theorem IsMorseSmaleGradient.exists_homeomorph_Ico_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y)
    (hbr : (negGradientBrokenTrajectoryBreaks g hf lv x y
      (γ : lv ⁻¹' Ioo (f y) (f x) → M)).Nonempty) :
    ∃ N ∈ 𝓝 γ, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y) = γ := by
  obtain ⟨e, he, hiff⟩ :=
    hMS.exists_openPartialHomeomorph_halfLine_brokenTrajectorySpace hmorse hg hf hk hdense hlv γ
  exact e.exists_homeomorph_Ico_of_val_zero_eq_zero he (hiff.2 hbr)

/-- **The points without a break of a one-dimensional space of broken trajectories are interior
points.** Under the hypotheses of
`IsMorseSmaleGradient.exists_homeomorph_Ico_brokenTrajectorySpace`,
every broken trajectory from `x` to `y` without a break has a neighbourhood in the space of broken
trajectories homeomorphic to an open subset of `ℝ`. -/
theorem IsMorseSmaleGradient.exists_homeomorph_isOpen_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y)
    (hbr : ¬(negGradientBrokenTrajectoryBreaks g hf lv x y
      (γ : lv ⁻¹' Ioo (f y) (f x) → M)).Nonempty) :
    ∃ N ∈ 𝓝 γ, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  obtain ⟨e, he, hiff⟩ :=
    hMS.exists_openPartialHomeomorph_halfLine_brokenTrajectorySpace hmorse hg hf hk hdense hlv γ
  exact e.exists_homeomorph_isOpen_of_val_zero_pos he
    (lt_of_le_of_ne (e γ).property (Ne.symm (mt hiff.1 hbr)))

end SymplecticGeometry

end
