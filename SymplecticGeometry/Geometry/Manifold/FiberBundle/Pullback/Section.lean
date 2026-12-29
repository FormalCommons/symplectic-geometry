/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic
public import SymplecticGeometry.Topology.FiberBundle.Pullback
public import TauCeti.Topology.FiberBundle.Pullback.Section

/-!
# Pulled-back sections of a pull-back bundle

Let `E` be a fibre bundle over a manifold `B` whose model fibre `F` is a manifold, let `f : B' → B`
be a map of manifolds, and let `s` be a section of `E`. Its pull-back `y ↦ s (f y)`, Tau Ceti's
`TauCeti.sectionPullback f s`, is a section of the pull-back bundle `f *ᵖ E`. This file shows that
it is `C^n` within `f ⁻¹' t` at `y`, at a point or on `f ⁻¹' t`, when `f` is `C^n` and `s` is
`C^n` within `t`, at `f y` or on `t`, both sections read as maps into Tau Ceti's charted total
spaces `TauCeti.ManifoldTotalSpace`. It follows from Tau Ceti's universal property of the
pull-back, `TauCeti.ManifoldTotalSpace.contMDiffWithinAt_pullback_iff`.

Since the canonical map `Bundle.Pullback.lift f` carries the section `y ↦ s (f y)` to `s ∘ f`, the
chain rule `TauCeti.mpullback_comp_at` shows that pulling a form on the total space of `E` back
along `Bundle.Pullback.lift f` and then along this section is, pointwise, pulling it back along `s`
and then along `f`.

## Main results

* `TauCeti.ManifoldTotalSpace.contMDiffWithinAt_pullback_comp`,
  `TauCeti.ManifoldTotalSpace.contMDiffAt_pullback_comp`,
  `TauCeti.ManifoldTotalSpace.contMDiffOn_pullback_comp`: the pulled-back section is `C^n`.
* `TauCeti.ManifoldTotalSpace.mpullback_mpullback_pullbackLift`: the pull-back of forms along it.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 2 (induced bundles and their universal property).
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.ManifoldTotalSpace

variable {n : ℕ∞ω} {𝕜 B B' F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] {HB' : Type*} [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [∀ b, Nonempty (E b)]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K) {s : ∀ x, E x}

/-- If `f` is `C^n` at `y` and the section `s` of `E` is `C^n` within `t` at `f y`, then the
section `y' ↦ s (f y')` of `f *ᵖ E` is `C^n` within `f ⁻¹' t` at `y`. -/
theorem contMDiffWithinAt_pullback_comp {t : Set B} {y : B'} (hf : ContMDiffAt IB' IB n f y)
    (hs : ContMDiffWithinAt IB (IB.prod IF) n (fun x ↦ homeomorph F E ⟨x, s x⟩) t (f y)) :
    ContMDiffWithinAt IB' (IB'.prod IF) n
      (fun y' ↦ homeomorph F ((f : B' → B) *ᵖ E) ⟨y', sectionPullback f s y'⟩)
      ((f : B' → B) ⁻¹' t) y := by
  refine (contMDiffWithinAt_pullback_iff f hf).2 ⟨contMDiffWithinAt_id, ?_⟩
  simpa only [Pullback.lift_mk, sectionPullback_apply, Function.comp_def] using
    hs.comp y hf.contMDiffWithinAt (mapsTo_preimage _ _)

/-- If `f` is `C^n` at `y` and the section `s` of `E` is `C^n` at `f y`, then the section
`y' ↦ s (f y')` of `f *ᵖ E` is `C^n` at `y`. -/
theorem contMDiffAt_pullback_comp {y : B'} (hf : ContMDiffAt IB' IB n f y)
    (hs : ContMDiffAt IB (IB.prod IF) n (fun x ↦ homeomorph F E ⟨x, s x⟩) (f y)) :
    ContMDiffAt IB' (IB'.prod IF) n
      (fun y' ↦ homeomorph F ((f : B' → B) *ᵖ E) ⟨y', sectionPullback f s y'⟩) y := by
  simpa only [← contMDiffWithinAt_univ, preimage_univ] using
    contMDiffWithinAt_pullback_comp f hf hs.contMDiffWithinAt (t := univ)

/-- If `f` is `C^n` and the section `s` of `E` is `C^n` on `t`, then the section
`y ↦ s (f y)` of `f *ᵖ E` is `C^n` on `f ⁻¹' t`. -/
theorem contMDiffOn_pullback_comp {t : Set B} (hf : ContMDiff IB' IB n f)
    (hs : ContMDiffOn IB (IB.prod IF) n (fun x ↦ homeomorph F E ⟨x, s x⟩) t) :
    ContMDiffOn IB' (IB'.prod IF) n
      (fun y ↦ homeomorph F ((f : B' → B) *ᵖ E) ⟨y, sectionPullback f s y⟩)
      ((f : B' → B) ⁻¹' t) :=
  fun y hy ↦ contMDiffWithinAt_pullback_comp f (hf y) (hs _ hy)


section Forms

variable {B B' F W : Type*} {E : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] {HB' : Type*} [TopologicalSpace HB']
  {IB' : ModelWithCorners ℝ EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [∀ b, Nonempty (E b)] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [ContinuousAdd W] [ContinuousConstSMul ℝ W]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K) {s : ∀ x, E x}

/-- Let `f` be `C^1` at `b` and `s` a section of `E` that is `C^1` at `f b`. Pulling a form `β`
on the total space of `E` back along the canonical map `Bundle.Pullback.lift f`, and then along
the section `y ↦ s (f y)` of `f *ᵖ E`, gives at `b` the pull-back along `f` of `s^* β`. -/
theorem mpullback_mpullback_pullbackLift {k : ℕ} {b : B'} (hf : ContMDiffAt IB' IB 1 f b)
    (hs : ContMDiffAt IB (IB.prod IF) 1 (fun x ↦ homeomorph F E ⟨x, s x⟩) (f b))
    (β : RoughForm (IB.prod IF) (ManifoldTotalSpace F E) W k) :
    mpullback IB' (IB'.prod IF)
        (fun y ↦ homeomorph F ((f : B' → B) *ᵖ E) ⟨y, sectionPullback f s y⟩)
        (mpullback (IB'.prod IF) (IB.prod IF)
          (fun z : ManifoldTotalSpace F ((f : B' → B) *ᵖ E) ↦
            homeomorph F E (Pullback.lift f ((homeomorph F ((f : B' → B) *ᵖ E)).symm z))) β) b =
      mpullback IB' IB f
        (mpullback IB (IB.prod IF) (fun x ↦ homeomorph F E ⟨x, s x⟩) β) b := by
  have hlift : ContMDiffAt (IB'.prod IF) (IB.prod IF) 1
      (fun z : ManifoldTotalSpace F ((f : B' → B) *ᵖ E) ↦
        homeomorph F E (Pullback.lift f ((homeomorph F ((f : B' → B) *ᵖ E)).symm z)))
      (homeomorph F ((f : B' → B) *ᵖ E) ⟨b, sectionPullback f s b⟩) :=
    ((contMDiffAt_pullback_iff f (by simpa using hf)).1
      (contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun z ↦ by simp))).2
  rw [← mpullback_comp_at
      ((contMDiffAt_pullback_comp f hf hs).mdifferentiableAt one_ne_zero)
      (hlift.mdifferentiableAt one_ne_zero),
    ← mpullback_comp_at (hf.mdifferentiableAt one_ne_zero) (hs.mdifferentiableAt one_ne_zero)]
  exact congrArg (fun g ↦ mpullback IB' (IB.prod IF) g β b) (funext fun y ↦ by simp)

end Forms

end TauCeti.ManifoldTotalSpace

end
