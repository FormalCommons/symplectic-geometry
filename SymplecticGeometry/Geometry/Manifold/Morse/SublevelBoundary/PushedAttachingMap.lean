/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TrajectoryPoints
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.LevelSlice
public import Mathlib.CategoryTheory.Preadditive.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# The attaching sphere pushed down to a lower level

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M`, `φ` a Morse
chart of `f` at a critical point `p` of index `k` in which `X` is the linear field of the chart,
`ψ` its normalized chart, and `ε > 0` such that the closed disc of radius `√ε` in the first `k`
coordinates lies in the target of `ψ`. The attaching map
`OpenPartialHomeomorph.morseAttachingMap` of the cell of `p` sends `w ∈ ∂Dᵏ` to
`ψ⁻¹(√ε • (w, 0))` on the level `f p - ε`. Let `d ≤ f p - ε` be a level such that no critical
value of `f` lies in `[d, f p - ε]`. Flowing each point of the attaching sphere down to the level
`d` gives a map `∂Dᵏ ⟶ M_d` into the sublevel `M_d = {f ≤ d}`. We show that, followed by the
inclusion `M_d ⊆ M_{f p - ε}`, it is homotopic to the attaching map, so that both induce the same
map on singular homology.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.pushedMorseAttachingMap`: the attaching sphere flowed down to
  the level `d`, as a map `∂Dᵏ ⟶ M_d` in `TopCat`.
* `TauCeti.IsAdaptedPseudoGradient.homotopic_morseAttachingMap_pushedMorseAttachingMap`: the
  attaching map is homotopic to the pushed-down map followed by the inclusion
  `M_d ⊆ M_{f p - ε}`.
* `TauCeti.IsAdaptedPseudoGradient.homologyMap_morseAttachingMap_eq`: hence both induce the same
  map `Hₙ(∂Dᵏ) ⟶ Hₙ(M_{f p - ε})` on singular homology, and
  `TauCeti.IsAdaptedPseudoGradient.homologyMap_morseAttachingMap_comp_singularHomologyπ` gives the
  same for the maps into the relative homology `Hₙ(M_{f p - ε}, M_a)` for `a ≤ f p - ε`.

The homotopy flows the point `ψ⁻¹(√ε • (w, 0))` for the time `t τ(w)`, `t ∈ [0, 1]`, where `τ(w)`
is the time at which its orbit crosses the level `d`. The crossing time is continuous and
nonnegative on the level slice of `W^u(p)`
(`TauCeti.IsAdaptedPseudoGradient.continuousOn_levelCrossingTime_unstableSet_inter_level` and
`TauCeti.IsAdaptedPseudoGradient.levelCrossingTime_nonneg_of_mem_unstableSet_inter_level`), which
contains the attaching sphere, and `f` decreases along the flow, so the homotopy stays in
`M_{f p - ε}`. It is built by Tau Ceti's `Flow.homotopic_of_eq_apply`.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
-/

public section

open CategoryTheory Function Metric Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {p : M} (φ : MorseChart E f p)
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  {k : ℕ} (hk : k ≤ Module.finrank ℝ E) (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = k) {ε : ℝ}
  (hε : 0 < ε)
  (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
    φ.normalizedChart.toOpenPartialHomeomorph.target)
  {d : ℝ} (hd : d ≤ f p - ε) (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d (f p - ε))

include hφ hkp hε hdisc hd hgap

/-- **The attaching sphere pushed down to a lower level.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.continuousOn_pushedMorseCellMap_sphere`, the map
`∂Dᵏ ⟶ M_d` into the sublevel `{f ≤ d}` that sends `w` to the point on the level `d` of the orbit
of `ψ⁻¹(√ε • (w, 0))`, where `ψ` is the normalized chart of `φ`: the map
`TauCeti.IsAdaptedPseudoGradient.pushedMorseSphereMap` with its values in `M_d`. -/
noncomputable def pushedMorseAttachingMap : TopCat.diskBoundary.{u} k ⟶ TopCat.of {x | f x ≤ d} :=
  TopCat.ofHom
    { toFun w := ⟨hX.pushedMorseSphereMap φ hk ε d w.down,
        (hX.apply_pushedMorseSphereMap φ hφ hk hkp hε hdisc hd hgap w.down).le⟩
      continuous_toFun := ((hX.continuous_pushedMorseSphereMap φ hφ hk hkp hε hdisc hd
        hgap).comp continuous_uliftDown).subtype_mk _ }

-- The codomain is written as `{x | f x ≤ d}`, not `TopCat.of {x | f x ≤ d}`: `simp` reduces
-- `(TopCat.of S).carrier` to `S` in a goal but not in a lemma's keys, so it would never try the
-- lemma in the form that the coercion elaborates to.
/-- The pushed-down attaching map sends `w` to `σ_d w`, the point on the level `d` of the orbit
of `ψ⁻¹(√ε • (w, 0))`. -/
@[simp]
theorem coe_pushedMorseAttachingMap_apply (w : TopCat.diskBoundary.{u} k) :
    (DFunLike.coe (F := C(TopCat.diskBoundary.{u} k, {x | f x ≤ d}))
      (hX.pushedMorseAttachingMap φ hφ hk hkp hε hdisc hd hgap).hom w : M) =
      hX.pushedMorseSphereMap φ hk ε d w.down :=
  (rfl)

/-- **Pushing the attaching sphere down does not change its homotopy class.** Under the hypotheses
of `TauCeti.IsAdaptedPseudoGradient.continuousOn_pushedMorseCellMap_sphere`, with `hf` the
quadratic form of `f` in the normalized chart `ψ` of `φ`, the attaching map
`∂Dᵏ ⟶ M_{f p - ε}` of the cell of `p` is homotopic to the attaching sphere pushed down to the
level `d`, followed by the inclusion `M_d ⊆ M_{f p - ε}`. -/
theorem homotopic_morseAttachingMap_pushedMorseAttachingMap
    (hf : ∀ y ∈ φ.normalizedChart.toOpenPartialHomeomorph.source,
      f y = f p + ∑ j, (if j.val < k then -1 else 1) *
        φ.normalizedChart.toOpenPartialHomeomorph y j ^ 2) :
    (OpenPartialHomeomorph.morseAttachingMap φ.normalizedChart.toOpenPartialHomeomorph hk hε.le
        hdisc hf).hom.Homotopic
      (hX.pushedMorseAttachingMap φ hφ hk hkp hε hdisc hd hgap ≫
        TopCat.ofHom (sublevelInclusion f d (f p - ε) hd)).hom := by
  set cell := φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε
  have hbij := hX.bijOn_morseCellMap_sphere_unstableSet_inter_level φ hφ hk hkp hε hdisc
  have hcp : f p - ε < f p := by linarith
  have hτ := hX.continuousOn_levelCrossingTime_unstableSet_inter_level hd hcp hgap
  have hcell : Continuous fun w : TopCat.diskBoundary.{u} k ↦ cell w.down :=
    ((OpenPartialHomeomorph.morseAttachingMap _ hk hε.le hdisc hf).hom.continuous.subtypeVal.congr
      fun w ↦ OpenPartialHomeomorph.coe_morseAttachingMap_apply hdisc hf hk hε.le w)
  refine hX.flow.homotopic_of_eq_apply Topology.IsEmbedding.subtypeVal hcell continuous_const
    (τ₀ := fun _ ↦ 0) (hτ.comp_continuous hcell fun w ↦ hbij.mapsTo w.down.property)
    (fun w ↦ ?_) (fun w ↦ ?_) fun w t ht ↦ ?_
  · rw [OpenPartialHomeomorph.coe_morseAttachingMap_apply]
    exact (Flow.map_zero_apply _ _).symm
  · rw [TopCat.hom_comp, ContinuousMap.comp_apply, TopCat.hom_ofHom, coe_sublevelInclusion_apply,
      coe_pushedMorseAttachingMap_apply, pushedMorseSphereMap_apply, pushedMorseCellMap_apply,
      levelPoint_def, Function.comp_apply]
  -- Along the way, `f` stays below its value `f p - ε` on the attaching sphere.
  have hs : (0 : ℝ) ≤ (1 - t) * 0 + t * Flow.levelCrossingTime hX.flow f d (cell w.down) := by
    simpa using mul_nonneg ht.1 (hX.levelCrossingTime_nonneg_of_mem_unstableSet_inter_level hd hcp
      hgap (hbij.mapsTo w.down.property))
  have hle := hX.antitone_flow (cell w.down) hs
  simp only [Flow.map_zero_apply] at hle
  exact ⟨⟨_, hle.trans_eq (hbij.mapsTo w.down.property).2⟩, rfl⟩

/-- **Pushing the attaching sphere down does not change its class in homology.** Under the
hypotheses of
`TauCeti.IsAdaptedPseudoGradient.homotopic_morseAttachingMap_pushedMorseAttachingMap`, the
attaching map `∂Dᵏ ⟶ M_{f p - ε}` and the attaching sphere pushed down to the level `d` followed
by the inclusion `M_d ⊆ M_{f p - ε}` induce the same map on singular homology. -/
@[reassoc]
theorem homologyMap_morseAttachingMap_eq
    (hf : ∀ y ∈ φ.normalizedChart.toOpenPartialHomeomorph.source,
      f y = f p + ∑ j, (if j.val < k then -1 else 1) *
        φ.normalizedChart.toOpenPartialHomeomorph y j ^ 2)
    {C : Type*} [Category C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (n : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (OpenPartialHomeomorph.morseAttachingMap
        φ.normalizedChart.toOpenPartialHomeomorph hk hε.le hdisc hf)) R n =
      SSet.homologyMap (TopCat.toSSet.map (hX.pushedMorseAttachingMap φ hφ hk hkp hε hdisc hd hgap ≫
        TopCat.ofHom (sublevelInclusion f d (f p - ε) hd))) R n :=
  (hX.homotopic_morseAttachingMap_pushedMorseAttachingMap φ hφ hk hkp hε hdisc hd hgap
    hf).homologyMap_eq R n

/-- **The attaching map and the pushed-down attaching sphere give the same relative classes.**
Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.homotopic_morseAttachingMap_pushedMorseAttachingMap`, for every
level `a ≤ f p - ε` (such as any `a ≤ d`), the attaching map and the attaching sphere pushed down
to the level `d` induce the same map `Hₙ(∂Dᵏ) ⟶ Hₙ(M_{f p - ε}, M_a)` into the relative singular
homology of the sublevel pair. -/
theorem homologyMap_morseAttachingMap_comp_singularHomologyπ
    (hf : ∀ y ∈ φ.normalizedChart.toOpenPartialHomeomorph.source,
      f y = f p + ∑ j, (if j.val < k then -1 else 1) *
        φ.normalizedChart.toOpenPartialHomeomorph y j ^ 2)
    {C : Type*} [Category C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (n : ℕ) {a : ℝ} (ha : a ≤ f p - ε) :
    SSet.homologyMap (TopCat.toSSet.map (OpenPartialHomeomorph.morseAttachingMap
        φ.normalizedChart.toOpenPartialHomeomorph hk hε.le hdisc hf)) R n ≫
        (sublevelPair f ha).singularHomologyπ R n =
      SSet.homologyMap (TopCat.toSSet.map (hX.pushedMorseAttachingMap φ hφ hk hkp hε hdisc hd hgap ≫
        TopCat.ofHom (sublevelInclusion f d (f p - ε) hd))) R n ≫
        (sublevelPair f ha).singularHomologyπ R n :=
  hX.homologyMap_morseAttachingMap_eq_assoc φ hφ hk hkp hε hdisc hd hgap hf R n _

end IsAdaptedPseudoGradient

end TauCeti

end
