/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic

/-!
# Passages of orbits through a box chart

Let `B` be a box chart at a critical point of a `C²` function `f`, with chart `q = B.q`, and `φ`
the negative gradient flow. Many results on box charts suppose that the orbit of a point `y` stays,
over a set `s` of times, in the source of `q`, with readings `B.addLEquiv.symm (q (φ u y))` in a
set `K` of `B.stable × B.unstable`: the open box `ball 0 δ ×ˢ ball 0 δ`, the closed box
`closedBall 0 δ ×ˢ closedBall 0 δ`, or a part of the open box. This file names that hypothesis,
as a `Set.MapsTo` of the orbit, so that Mathlib's API on `Set.MapsTo` applies to it through
`mapsToReading_def`, and names its most frequent case, the passage of the orbit of `B.read x`
through the open box.

## Main declarations

* `SymplecticGeometry.NegGradientBoxChart.MapsToReading`: the orbit of `y` over the times of `s`
  stays in the source of `q`, with readings in `K`.
* `SymplecticGeometry.NegGradientBoxChart.MapsToBox`: the orbit of `B.read x` over the times of
  `s` stays in the source of `q`, with readings in the open box of radius `δ`.
* `SymplecticGeometry.NegGradientBoxChart.MapsToReading.mono`,
  `SymplecticGeometry.NegGradientBoxChart.MapsToBox.mono`: a passage over a set of times is one
  over any smaller set of times, through any larger set of readings.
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

/-- **A passage of an orbit through a set of readings of a box chart.** For a set `K` of
`B.stable × B.unstable`, a set `s` of times and `y : M`, the orbit `u ↦ φ u y` of the negative
gradient flow `φ` maps `s` into the points of the source of the chart `q = B.q` whose reading
`B.addLEquiv.symm (q _)` lies in `K`. -/
def MapsToReading (K : Set (B.stable × B.unstable)) (s : Set ℝ) (y : M) : Prop :=
  MapsTo (fun u ↦ negGradientFlow g hf u y) s (B.q.source ∩ B.q ⁻¹' (B.addLEquiv.symm ⁻¹' K))

/-- **A passage through the open box of a box chart.** For a radius `δ`, a set `s` of times and
`x : B.stable × B.unstable`, the orbit `φ u (B.read x)` of the negative gradient flow `φ` stays,
for every `u ∈ s`, in the source of the chart `q = B.q`, and its reading
`B.addLEquiv.symm (q (φ u (B.read x)))` lies in the open box `ball 0 δ ×ˢ ball 0 δ` of
`B.stable × B.unstable`, whose norms are those of the metric `g` at the critical point. -/
def MapsToBox (δ : ℝ) (s : Set ℝ) (x : B.stable × B.unstable) : Prop :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  B.MapsToReading (ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) s (B.read x)

variable {B} {δ δ' : ℝ} {s s' : Set ℝ} {x : B.stable × B.unstable} {u : ℝ}
  {K K' : Set (B.stable × B.unstable)} {y : M}

theorem mapsToReading_def :
    B.MapsToReading K s y ↔ MapsTo (fun u ↦ negGradientFlow g hf u y) s
      (B.q.source ∩ B.q ⁻¹' (B.addLEquiv.symm ⁻¹' K)) := Iff.rfl

theorem mapsToReading_iff : B.MapsToReading K s y ↔ ∀ u ∈ s,
    negGradientFlow g hf u y ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u y)) ∈ K := Iff.rfl

/-- On a passage through `K`, the orbit lies in the source of the chart. -/
theorem MapsToReading.mem_source (h : B.MapsToReading K s y) (hu : u ∈ s) :
    negGradientFlow g hf u y ∈ B.q.source :=
  (h hu).1

/-- On a passage through `K`, the orbit is read in `K`. -/
theorem MapsToReading.mem (h : B.MapsToReading K s y) (hu : u ∈ s) :
    B.addLEquiv.symm (B.q (negGradientFlow g hf u y)) ∈ K :=
  (h hu).2

/-- A passage through `K` over the times of `s` is one through any superset `K'` of `K` over the
times of any subset `s'` of `s`. -/
theorem MapsToReading.mono (h : B.MapsToReading K s y) (hs : s' ⊆ s) (hK : K ⊆ K') :
    B.MapsToReading K' s' y :=
  (mapsToReading_def.1 h).mono hs (inter_subset_inter_right _ (preimage_mono (preimage_mono hK)))

/-- Two passages over the same times, through `K` and through `K'`, make one through
`K ∩ K'`. -/
theorem MapsToReading.inter (h : B.MapsToReading K s y) (h' : B.MapsToReading K' s y) :
    B.MapsToReading (K ∩ K') s y :=
  fun _ hu ↦ ⟨h.mem_source hu, h.mem hu, h'.mem hu⟩

theorem mapsToBox_iff_mapsToReading :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    B.MapsToBox δ s x ↔
      B.MapsToReading (ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) s (B.read x) :=
  Iff.rfl

theorem mapsToBox_iff :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    B.MapsToBox δ s x ↔ ∀ u ∈ s, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
        ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ := Iff.rfl

/-- On a passage through the box, the orbit lies in the source of the chart. -/
theorem MapsToBox.mem_source (h : B.MapsToBox δ s x) (hu : u ∈ s) :
    negGradientFlow g hf u (B.read x) ∈ B.q.source :=
  MapsToReading.mem_source h hu

/-- On a passage through the box, the orbit is read in the open box. -/
theorem MapsToBox.mem_box (h : B.MapsToBox δ s x) (hu : u ∈ s) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
      ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ :=
  MapsToReading.mem h hu

/-- A passage through the box of radius `δ` over the times of `s` is one through the box of any
radius `δ' ≥ δ` over the times of any subset `s'` of `s`. -/
theorem MapsToBox.mono (h : B.MapsToBox δ s x) (hs : s' ⊆ s) (hδ : δ ≤ δ') :
    B.MapsToBox δ' s' x :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  MapsToReading.mono h hs (prod_mono (ball_subset_ball hδ) (ball_subset_ball hδ))

/-- A passage through the box over the times of `s` is one over the times of any subset of
`s`. -/
theorem MapsToBox.mono_set (h : B.MapsToBox δ s x) (hs : s' ⊆ s) : B.MapsToBox δ s' x :=
  h.mono hs le_rfl

end NegGradientBoxChart

end SymplecticGeometry

end
