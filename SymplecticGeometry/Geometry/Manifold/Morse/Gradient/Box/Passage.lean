/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic

/-!
# Passages of orbits through the open box of a box chart

Let `B` be a box chart at a critical point of a `C²` function `f`, with chart `q = B.q`, and `φ`
the negative gradient flow. Several results on box charts suppose that the orbit of a point
`B.read x` stays, over a set `s` of times, in the source of `q`, with readings
`B.addLEquiv.symm (q (φ u (B.read x)))` in the open box `ball 0 δ ×ˢ ball 0 δ` of
`B.stable × B.unstable`. This file names that hypothesis.

## Main declarations

* `SymplecticGeometry.NegGradientBoxChart.MapsToBox`: the orbit of `B.read x` over the times of
  `s` stays in the source of `q`, with readings in the open box of radius `δ`.
* `SymplecticGeometry.NegGradientBoxChart.MapsToBox.mono`: a passage over a set of times through
  the box of radius `δ` is one over any smaller set of times, through the box of any larger
  radius.
-/

public section

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **A passage through the open box of a box chart.** For a radius `δ`, a set `s` of times and
`x : B.stable × B.unstable`, the orbit `φ u (B.read x)` of the negative gradient flow `φ` stays,
for every `u ∈ s`, in the source of the chart `q = B.q`, and its reading
`B.addLEquiv.symm (q (φ u (B.read x)))` lies in the open box `ball 0 δ ×ˢ ball 0 δ` of
`B.stable × B.unstable`. -/
def MapsToBox (δ : ℝ) (s : Set ℝ) (x : B.stable × B.unstable) : Prop :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  ∀ u ∈ s, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
    B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
      ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ

variable {B} {δ δ' : ℝ} {s s' : Set ℝ} {x : B.stable × B.unstable} {u : ℝ}

theorem mapsToBox_iff :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    B.MapsToBox δ s x ↔ ∀ u ∈ s, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
        ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ := Iff.rfl

/-- On a passage through the box, the orbit lies in the source of the chart. -/
theorem MapsToBox.mem_source (h : B.MapsToBox δ s x) (hu : u ∈ s) :
    negGradientFlow g hf u (B.read x) ∈ B.q.source :=
  (h u hu).1

/-- On a passage through the box, the orbit is read in the open box. -/
theorem MapsToBox.mem_box (h : B.MapsToBox δ s x) (hu : u ∈ s) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
      ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ :=
  (h u hu).2

/-- A passage through the box of radius `δ` over the times of `s` is one through the box of any
radius `δ' ≥ δ` over the times of any subset `s'` of `s`. -/
theorem MapsToBox.mono (h : B.MapsToBox δ s x) (hs : s' ⊆ s) (hδ : δ ≤ δ') :
    B.MapsToBox δ' s' x :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  fun _ hu ↦ ⟨h.mem_source (hs hu), ball_subset_ball hδ (h.mem_box (hs hu)).1,
    ball_subset_ball hδ (h.mem_box (hs hu)).2⟩

/-- A passage through the box over the times of `s` is one over the times of any subset of
`s`. -/
theorem MapsToBox.mono_set (h : B.MapsToBox δ s x) (hs : s' ⊆ s) : B.MapsToBox δ s' x :=
  h.mono hs le_rfl

end NegGradientBoxChart

end SymplecticGeometry

end
