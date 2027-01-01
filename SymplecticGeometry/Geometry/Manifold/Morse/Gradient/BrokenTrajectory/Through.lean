/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Through
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Basic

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

A composite `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp` at a critical point `y`, on
levels dense between the ends none of which is a critical value, has the level points of its first
factor on the levels `≥ f y` and those of its second factor on the levels `≤ f y`: this is the case
of the negative gradient flow of `Flow.brokenTrajectoryLevelPoint_concatLevelRecords_of_le` and
`Flow.brokenTrajectoryLevelPoint_concatLevelRecords_of_ge`, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le` and
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/TrajectorySpace.lean`) are for the flow of an
adapted pseudo-gradient.

## Main declarations

* `SymplecticGeometry.exists_eq_brokenRecordThrough_negGradientFlow`: every broken trajectory of
  the negative gradient flow is the record through a chain of critical points.
* `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientBrokenTrajectorySpaceComp_of_le`,
  `SymplecticGeometry.brokenTrajectoryLevelPoint_negGradientBrokenTrajectorySpaceComp_of_ge`: the
  level points of a composite are those of its factors.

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

section Comp

variable (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {ι : Type*} {lv : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), lv i ≠ f x) {x y z : criticalPoints 𝓘(ℝ, E) f}
  (hdense : Ioo (f z) (f x) ⊆ closure (range lv))
  (w : (negGradientFlow g hf).brokenTrajectorySpace f lv x y ×
    (negGradientFlow g hf).brokenTrajectorySpace f lv y z) {a : ℝ}
include hdense

/-- **The level points of a composite above the middle critical point are those of its first
factor.** On levels `lv` dense between `f z` and `f x`, none of which is a critical value, the
point of the composite of `w` at `y` on a level `a ≥ f y` is the point of the first factor
`w.1`. -/
theorem brokenTrajectoryLevelPoint_negGradientBrokenTrajectorySpaceComp_of_le (ha : f y ≤ a) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x z
        ((lv ⁻¹' Ioo (f z) (f x)).domRestrict lv)
        (negGradientBrokenTrajectorySpaceComp g hf hc x y z w) a =
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) w.1 a := by
  rw [coe_negGradientBrokenTrajectorySpaceComp_apply]
  exact Flow.brokenTrajectoryLevelPoint_concatLevelRecords_of_le hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) _ hdense
    (Flow.mem_brokenTrajectorySpace.1 w.1.property).2
    (Flow.mem_brokenTrajectorySpace.1 w.2.property).2 ha

/-- **The level points of a composite below the middle critical point are those of its second
factor.** On levels `lv` dense between `f z` and `f x`, none of which is a critical value, the
point of the composite of `w` at `y` on a level `a ≤ f y` is the point of the second factor
`w.2`. -/
theorem brokenTrajectoryLevelPoint_negGradientBrokenTrajectorySpaceComp_of_ge (ha : a ≤ f y) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x z
        ((lv ⁻¹' Ioo (f z) (f x)).domRestrict lv)
        (negGradientBrokenTrajectorySpaceComp g hf hc x y z w) a =
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f y z
        ((lv ⁻¹' Ioo (f z) (f y)).domRestrict lv) w.2 a := by
  rw [coe_negGradientBrokenTrajectorySpaceComp_apply]
  exact Flow.brokenTrajectoryLevelPoint_concatLevelRecords_of_ge hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) _ hdense
    (Flow.mem_brokenTrajectorySpace.1 w.1.property).2
    (Flow.mem_brokenTrajectorySpace.1 w.2.property).2 ha

end Comp

end SymplecticGeometry

end
