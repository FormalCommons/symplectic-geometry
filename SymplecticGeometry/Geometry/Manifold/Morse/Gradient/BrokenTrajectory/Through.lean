/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Through
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic

/-!
# Broken trajectories of a negative gradient flow as records through chains

Let `M` be a compact boundaryless manifold, `g` a smooth Riemannian metric on `M` and `f` a `C²`
function. On levels `lv` dense between `f y` and `f x`, none of them a critical value, every
broken trajectory of the negative gradient flow `SymplecticGeometry.negGradientFlow g hf` from `x`
to `y` is the record `Flow.brokenRecordThrough` through a chain of critical points
`x = c 0, …, c (k + 1) = y` and points `z s` of the sets `Wᵘ(c s) ∩ Wˢ(c (s + 1))`. This is the
case of the negative gradient flow of
`Flow.exists_eq_brokenRecordThrough_of_mem_brokenTrajectorySpace`, with the hypotheses in the form
that `SymplecticGeometry.IsMorseSmaleGradient.exists_levelChart` takes, so that the level chart
of that theorem exists at every point of the space of broken trajectories.

## Main declarations

* `SymplecticGeometry.exists_eq_brokenRecordThrough_negGradientFlow`: every broken trajectory of
  the negative gradient flow is the record through a chain of critical points.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **Every broken trajectory of the negative gradient flow is the record through a chain of
critical points.** Let `lv` be levels dense between `f y` and `f x`, none of those strictly between
`f y` and `f x` a critical value. Every point `w` of the space of broken trajectories of the
negative gradient flow from `x` to `y` on the levels of `lv` is the record through a chain: there
are critical points `c 0 = x, …, c (k + 1) = y`, consecutive ones distinct, and points
`z s ∈ Wᵘ(c s) ∩ Wˢ(c (s + 1))` such that `w` is `Flow.brokenRecordThrough _ f lv c z`, whose
domain is that of `w` through `c 0 = x` and `c (k + 1) = y`.

The broken trajectory has `k + 1` pieces and `k` breaks. -/
theorem exists_eq_brokenRecordThrough_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {x y : M} {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    {w : lv ⁻¹' Ioo (f y) (f x) → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv x y) :
    ∃ (k : ℕ) (c : Fin (k + 2) → M) (z : Fin (k + 1) → M) (hc₀ : c 0 = x)
      (hcl : c (Fin.last (k + 1)) = y), (∀ j, c j ∈ criticalPoints 𝓘(ℝ, E) f) ∧
      (∀ s : Fin (k + 1), c s.castSucc ≠ c s.succ) ∧
      (∀ s, z s ∈ (negGradientFlow g hf).unstableSet (c s.castSucc) ∩
        (negGradientFlow g hf).stableSet (c s.succ)) ∧
      w = hc₀ ▸ hcl ▸ Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z := by
  obtain ⟨k, c, z, hc₀, hcl, -, hcc, hz, hrec⟩ :=
    Flow.exists_eq_brokenRecordThrough_of_mem_brokenTrajectorySpace hf.continuous
      (fun _ ↦ strictAnti_negGradientFlow g hf) hdense
      (fun i q hq ↦ (hlv i q ((forall_negGradientFlow_eq_self_iff g hf).1 hq)).symm) hw
  exact ⟨k, c, z, hc₀, hcl, mem_criticalPoints_of_chain g hf hz, hcc, hz, hrec⟩

end SymplecticGeometry

end
