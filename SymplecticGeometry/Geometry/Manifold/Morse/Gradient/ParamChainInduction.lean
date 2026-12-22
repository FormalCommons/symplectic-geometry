/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainChart

/-!
# The gluing through several boxes: restricting a chart to fewer slices

The gluing through several boxes of `SymplecticGeometry.BoxChainData` is built by induction on
the number of boxes, by the step `SymplecticGeometry.BoxChainData.IsParamChart.exists_succ`. At
each box the induction keeps only a compact part of the slices that the step produces. This
file shows that the hypotheses that the induction carries restrict to a compact set `S₀ ⊆ S` of
slices.

## Main results

* `SymplecticGeometry.BoxChainData.IsParamChart.mono`: a parametrization of chains by the cube
  `[0, a] ^ (k + 1) × S × closedBall 0 (r k)` restricts, for a compact `S₀ ⊆ S`, to one by
  `[0, a] ^ (k + 1) × S₀ × closedBall 0 (r k)` of the image of the positive part of that cube.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.mono`: exit graphs along a
  parametrization over `S` are exit graphs along it over any `S₀ ⊆ S`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

/-- A parametrization `P` of chains through the first `k + 1` boxes by the cube
`[0, a] ^ (k + 1) × S × closedBall 0 (r k)` (`BoxChainData.IsParamChart`) restricts, for a
compact set `S₀ ⊆ S`, to a parametrization by `[0, a] ^ (k + 1) × S₀ × closedBall 0 (r k)` of
the image under `P` of the positive part `(0, a] ^ (k + 1) × S₀ × closedBall 0 (r k)`. -/
theorem IsParamChart.mono {Y : Type*} [TopologicalSpace Y] {k : ℕ} {a : ℝ}
    {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    (hP : D.IsParamChart Γ k a S G P) {S₀ : Set Y} (hS₀ : IsCompact S₀) (hS : S₀ ⊆ S) :
    D.IsParamChart Γ k a S₀
      (P '' ((univ.pi fun _ ↦ Ioc 0 a) ×ˢ (S₀ ×ˢ closedBall 0 (D.r k)))) P := by
  have hK : (univ.pi fun _ : Fin (k + 1) ↦ Icc 0 a) ×ˢ (S₀ ×ˢ closedBall 0 (D.r k)) ⊆
      (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (D.r k)) :=
    prod_mono subset_rfl (prod_mono hS subset_rfl)
  exact
    { isCompact := hS₀
      pos := hP.pos
      continuousOn := hP.continuousOn.mono hK
      injOn := hP.injOn.mono hK
      mem_paramChains := fun q hq ↦ hP.mem_paramChains q (hK hq)
      snd_fst := fun q hq ↦ hP.snd_fst q (hK hq)
      image_eq := rfl
      eq_zero_iff := fun τ hτ y hy ↦ hP.eq_zero_iff τ hτ y (hS hy) }

/-- Exit graphs along a parametrization of chains over the set of slices `S`
(`BoxChainData.HasChainExitGraphs`) are exit graphs along it over any `S₀ ⊆ S`, with the same
compact set, member maps, discs, graphs and bound. -/
theorem HasChainExitGraphs.mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {a : ℝ} {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {S₀ : Set Y} (hS : S₀ ⊆ S) :
    D.HasChainExitGraphs k a S₀ P A m μ γ h T₀ where
  isCompact := hE.isCompact
  nonneg := hE.nonneg
  isBoxExitGraphs := hE.isBoxExitGraphs
  continuousOn := hE.continuousOn.mono (prod_mono subset_rfl hS)
  mapsTo := hE.mapsTo.mono_left (prod_mono subset_rfl hS)
  read_exit := fun τ hτ y hy ↦ hE.read_exit τ hτ y (hS hy)
  apply_eq := fun τ hτ y hy ↦ hE.apply_eq τ hτ y (hS hy)

end BoxChainData

end SymplecticGeometry

end
