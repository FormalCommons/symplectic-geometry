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

The file also states, for the negative gradient flow, the facts on the record through a chain of
critical points that `Dynamics/Flow/BrokenTrajectory/Through.lean` proves for any flow with a
continuous strict Lyapunov function: it is a broken trajectory, its point on the level of `z s` is
`z s`, and a broken trajectory whose points on some levels lie in the sets
`Wᵘ(c s) ∩ Wˢ(c (s + 1))` is the record through them. Here the hypotheses on the flow are
discharged once: `f` is continuous, it decreases strictly along each orbit that is not a rest
point, and critical points are rest points.

A composite `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp` at a critical point `y`, on
levels dense between the ends none of which is a critical value, has the level points of its first
factor on the levels `≥ f y` and those of its second factor on the levels `≤ f y`: this is the case
of the negative gradient flow of `Flow.brokenTrajectoryLevelPoint_brokenTrajectorySpaceConcat_of_le`
and `Flow.brokenTrajectoryLevelPoint_brokenTrajectorySpaceConcat_of_ge`, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le` and
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge`
(`TauCeti/Geometry/Manifold/Morse/Stable/Broken/TrajectorySpace.lean`) are for the flow of an
adapted pseudo-gradient.

## Main declarations

* `SymplecticGeometry.exists_eq_brokenRecordThrough_negGradientFlow`: every broken trajectory of
  the negative gradient flow is the record through a chain of critical points.
* `SymplecticGeometry.brokenRecordThrough_negGradientFlow_mem_brokenTrajectorySpace`,
  `SymplecticGeometry.brokenTrajectoryLevelPoint_brokenRecordThrough_negGradientFlow_of_apply_eq`,
  `SymplecticGeometry.eq_brokenRecordThrough_negGradientFlow_of_brokenTrajectoryLevelPoint_mem`:
  the record through a chain of critical points is a broken trajectory of the negative gradient
  flow, with point `z s` on the level `f (z s)`, and a broken trajectory whose points on some
  levels lie in the strata is the record through them.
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

section Through

variable (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {ι : Type*} {c : ι → ℝ} {k : ℕ}
  {x : Fin (k + 2) → M} {z : Fin (k + 1) → M}
  (hxc : ∀ j, x j ∈ criticalPoints 𝓘(ℝ, E) f) (hxne : ∀ s : Fin (k + 1), x s.castSucc ≠ x s.succ)
  (hc : ∀ i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)), ∀ j, c i ≠ f (x j))

include hxne hc

include hxc in
/-- **The record through a chain of critical points is a broken trajectory of the negative
gradient flow.** Let `x 0, …, x (k + 1)` be critical points of `f`, consecutive ones distinct, and
`z s ∈ Wᵘ(x s) ∩ Wˢ(x (s + 1))` for each `s`. If no level of `c` between the ends is a value
`f (x j)`, the record through the points `z s` lies in the space of broken trajectories of the
negative gradient flow from `x 0` to `x (k + 1)` on the levels of `c`. -/
theorem brokenRecordThrough_negGradientFlow_mem_brokenTrajectorySpace
    (hz : ∀ s, z s ∈ (negGradientFlow g hf).unstableSet (x s.castSucc) ∩
      (negGradientFlow g hf).stableSet (x s.succ)) :
    Flow.brokenRecordThrough (negGradientFlow g hf) f c x z ∈
      (negGradientFlow g hf).brokenTrajectorySpace f c (x 0) (x (Fin.last (k + 1))) :=
  Flow.brokenRecordThrough_mem_brokenTrajectorySpace hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) hxne (fun j ↦ negGradientFlow_eq_self g hf (hxc j))
    hz hc

variable (hdense : Ioo (f (x (Fin.last (k + 1)))) (f (x 0)) ⊆ closure (range c))
include hdense

include hxc in
/-- **The point of the record through a chain of critical points on the level of one of its
points.** Under the hypotheses of
`SymplecticGeometry.brokenRecordThrough_negGradientFlow_mem_brokenTrajectorySpace`, for levels `c`
dense between the ends: if `f (z s) = a`, the point on the level `a` of the record through the
points `z` is `z s`. -/
theorem brokenTrajectoryLevelPoint_brokenRecordThrough_negGradientFlow_of_apply_eq
    (hz : ∀ s, z s ∈ (negGradientFlow g hf).unstableSet (x s.castSucc) ∩
      (negGradientFlow g hf).stableSet (x s.succ))
    {s : Fin (k + 1)} {a : ℝ} (ha : f (z s) = a) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
      ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c)
      (Flow.brokenRecordThrough (negGradientFlow g hf) f c x z) a = z s := by
  subst ha
  exact Flow.brokenTrajectoryLevelPoint_brokenRecordThrough_value_point hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) hxne hdense
    (fun j ↦ negGradientFlow_eq_self g hf (hxc j)) hz hc s

/-- **A broken trajectory of the negative gradient flow through points of the strata is the record
through them.** Let `x 0, …, x (k + 1)` be points of `M`, consecutive ones distinct, and `c`
levels dense between `f (x (k + 1))` and `f (x 0)`, none of which is a value `f (x j)`. Let `w` be
a broken trajectory of the negative gradient flow from `x 0` to `x (k + 1)` on the levels of `c`
whose point on the level `b s` lies in `Wᵘ(x s) ∩ Wˢ(x (s + 1))` for each `s`. Then `w` is the
record through these points. -/
theorem eq_brokenRecordThrough_negGradientFlow_of_brokenTrajectoryLevelPoint_mem
    {w : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)) → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c (x 0) (x (Fin.last (k + 1))))
    {b : Fin (k + 1) → ℝ}
    (hb : ∀ s, (negGradientFlow g hf).brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
      ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c) w (b s) ∈
        (negGradientFlow g hf).unstableSet (x s.castSucc) ∩
          (negGradientFlow g hf).stableSet (x s.succ)) :
    w = Flow.brokenRecordThrough (negGradientFlow g hf) f c x fun s ↦
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
        ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c) w (b s) :=
  Flow.eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) hxne hdense hc hw hb

end Through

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
  rw [negGradientBrokenTrajectorySpaceComp_def]
  exact Flow.brokenTrajectoryLevelPoint_brokenTrajectorySpaceConcat_of_le hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) _ _ _ hdense w ha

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
  rw [negGradientBrokenTrajectorySpaceComp_def]
  exact Flow.brokenTrajectoryLevelPoint_brokenTrajectorySpaceConcat_of_ge hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) _ _ _ hdense w ha

end Comp

end SymplecticGeometry

end
