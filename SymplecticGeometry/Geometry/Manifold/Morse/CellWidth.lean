/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopPair
public import TauCeti.Geometry.Manifold.Morse.Cell.Map
import SymplecticGeometry.Topology.Category.TopPair

/-!
# Changing the width of a Morse characteristic map of pairs

Let `ψ` be a chart of `M` with values in `ℝⁿ` in which `f = c - Σ_{j < k} yⱼ² + Σ_{j ≥ k} yⱼ²`,
and whose target contains the closed negative-coordinate disc of radius `√ε`. For every width
`0 ≤ ε' ≤ ε`, Tau Ceti's `OpenPartialHomeomorph.morseCharacteristicPairMap` gives the
characteristic map `χ_ε' : (Dᵏ, ∂Dᵏ) ⟶ (M_{c+ε'}, M_{c-ε'})`, `w ↦ ψ⁻¹(√ε' • (w, 0))`, where
`M_a = {f ≤ a}`. The characteristic maps of the two widths cannot be compared in
`(M_{c+ε}, M_{c-ε})`, since `χ_ε'` sends the boundary sphere to the level `c - ε'`, but they can
be compared in `(M_{c+ε}, M_{c-ε'})`: there `χ_ε` and `χ_ε'` are homotopic as maps of pairs
(`OpenPartialHomeomorph.homotopic_morseCharacteristicPairMap_comp_sublevelPairInclusion`).

The homotopy shrinks the disc: at time `t` it is `w ↦ χ_ε (s t • w)` for the factor
`s t = 1 - t (1 - √(ε' / ε))`, which runs from `1` to `√(ε' / ε)`. At the end it is `χ_ε'`, since
scaling the parameter by `a` changes the width to `ε a²`
(`OpenPartialHomeomorph.morseCellMap_smul`). It is a map of pairs at every time, since the
boundary sphere is sent to the level `c - ε (s t)² ≤ c - ε'`.

This adapts Tau Ceti's Morse–Bott comparison of two sizes,
`singularHomologyMap_negativeDiscCharacteristicMap_comp_sublevelPairInclusion` in the namespace
`TauCeti.SmoothEmbedding.IsCriticalSubmanifold`
(`TauCeti/Geometry/Manifold/Morse/Bott/Thom/Shrink.lean`), which also bounds the scaling factor,
moves it linearly and keeps the sphere below the lower level through its square, in the same pair
`(M_{c+ε}, M_{c-ε'})`. The differences: a Morse chart takes the place of a normal form on the
negative disc bundle, and the homotopy shrinks the larger disc onto the smaller one, instead of
widening the smaller disc onto the larger one, so that no rescaling of the source is needed. Since
the source is the disc pair and not a pair of nested subsets, the homotopy of pairs is built from
its map of ambient spaces by `TopPair.homotopic_of_homotopy_fst`.

## Main results

* `OpenPartialHomeomorph.morseCharacteristicPairMap_congr_symm`: the characteristic map of pairs
  of a chart only depends on the inverse of the chart.
* `OpenPartialHomeomorph.homotopic_morseCharacteristicPairMap_comp_sublevelPairInclusion`: for
  `0 ≤ ε' ≤ ε`, the characteristic maps of widths `ε` and `ε'`, followed by the inclusions into
  `(M_{c+ε}, M_{c-ε'})`, are homotopic as maps of pairs.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2.
-/

public section

noncomputable section

open CategoryTheory Set Metric TauCeti

universe u

namespace OpenPartialHomeomorph

variable {M : Type u} [TopologicalSpace M] {n k : ℕ}
  {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {f : M → ℝ} {c ε ε' : ℝ}

/-- The factor `1 - t (1 - √(ε' / ε))` by which the homotopy from the characteristic map of width
`ε` to that of width `ε'` scales the disc: it runs from `1` at `t = 0` to `√(ε' / ε)` at
`t = 1`. -/
private def morseCellShrinkFactor (ε ε' : ℝ) (t : unitInterval) : ℝ :=
  1 - t * (1 - √(ε' / ε))

private theorem morseCellShrinkFactor_mem (hε' : 0 ≤ ε') (hε : ε' ≤ ε) (t : unitInterval) :
    √(ε' / ε) ≤ morseCellShrinkFactor ε ε' t ∧ morseCellShrinkFactor ε ε' t ≤ 1 := by
  have hr : √(ε' / ε) ≤ 1 := Real.sqrt_le_one.2 (div_le_one_of_le₀ hε (hε'.trans hε))
  have ht0 := unitInterval.nonneg t
  have ht1 := unitInterval.le_one t
  constructor <;> simp only [morseCellShrinkFactor] <;> nlinarith

private theorem morseCellShrinkFactor_nonneg (hε' : 0 ≤ ε') (hε : ε' ≤ ε) (t : unitInterval) :
    0 ≤ morseCellShrinkFactor ε ε' t :=
  (Real.sqrt_nonneg _).trans (morseCellShrinkFactor_mem hε' hε t).1

private theorem le_mul_morseCellShrinkFactor_sq (hε' : 0 ≤ ε') (hε : ε' ≤ ε)
    (t : unitInterval) : ε' ≤ ε * morseCellShrinkFactor ε ε' t ^ 2 := by
  rcases (hε'.trans hε).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact (le_antisymm (h ▸ hε) hε').le
  calc ε' = ε * √(ε' / ε) ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hε' h.le), mul_div_cancel₀ _ h.ne']
    _ ≤ ε * morseCellShrinkFactor ε ε' t ^ 2 := by
        gcongr
        exact (morseCellShrinkFactor_mem hε' hε t).1

variable (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target)
  (hf : ∀ y ∈ ψ.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2)
include hdisc hf

/-- The characteristic map of pairs of a chart only depends on the inverse of the chart: two
charts with the same inverse, as functions, have the same characteristic map of pairs. -/
theorem morseCharacteristicPairMap_congr_symm
    {ψ' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hψ : ⇑ψ.symm = ⇑ψ'.symm)
    (hdisc' : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ'.target)
    (hf' : ∀ y ∈ ψ'.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ' y j ^ 2)
    (hk : k ≤ n) (hε : 0 ≤ ε) :
    morseCharacteristicPairMap hdisc hf hk hε = morseCharacteristicPairMap hdisc' hf' hk hε := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun w ↦ Subtype.ext ?_)
  rw [morseCharacteristicPairMap_fst, morseCharacteristicPairMap_fst,
    coe_morseCharacteristicMap_apply, coe_morseCharacteristicMap_apply, morseCellMap_def,
    morseCellMap_def, hψ]

/-- **Characteristic maps of two widths are homotopic in the larger pair.** Let `ψ` be a chart
in which `f = c - Σ_{j < k} yⱼ² + Σ_{j ≥ k} yⱼ²`, whose target contains the closed
negative-coordinate disc of radius `√ε`. For `0 ≤ ε' ≤ ε`, the characteristic map
`(Dᵏ, ∂Dᵏ) ⟶ (M_{c+ε}, M_{c-ε})` of width `ε`, followed by the inclusion into
`(M_{c+ε}, M_{c-ε'})`, is homotopic as a map of pairs to the characteristic map
`(Dᵏ, ∂Dᵏ) ⟶ (M_{c+ε'}, M_{c-ε'})` of width `ε'`, followed by the inclusion into
`(M_{c+ε}, M_{c-ε'})`. -/
theorem homotopic_morseCharacteristicPairMap_comp_sublevelPairInclusion (hk : k ≤ n)
    (hε' : 0 ≤ ε') (hε : ε' ≤ ε) :
    TopPair.Homotopic
      (morseCharacteristicPairMap hdisc hf hk (hε'.trans hε) ≫
        sublevelPairInclusion f (by linarith) (by linarith : c - ε' ≤ c + ε) (by linarith)
          le_rfl)
      (morseCharacteristicPairMap (closedBall_sqrt_inter_subset_of_le hε hdisc) hf hk hε' ≫
        sublevelPairInclusion f (by linarith) (by linarith : c - ε' ≤ c + ε) le_rfl
          (by linarith)) := by
  have hnorm (t : unitInterval) {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ≤ 1) :
      ‖morseCellShrinkFactor ε ε' t • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (morseCellShrinkFactor_nonneg hε' hε t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (morseCellShrinkFactor_mem hε' hε t).2).trans hw
  have hcont : Continuous fun q : unitInterval × TopCat.disk.{u} k ↦
      morseCellMap ψ hk ε (morseCellShrinkFactor ε ε' q.1 • q.2.down.val) :=
    (continuousOn_morseCellMap hdisc hk).comp_continuous
      (by unfold morseCellShrinkFactor; fun_prop) fun q ↦ mem_closedBall_zero_iff.2
        (hnorm q.1 (mem_closedBall_zero_iff.1 q.2.down.property))
  -- The shrinking homotopy, as a homotopy of maps into `M_{c+ε}`.
  let H : C(unitInterval × TopCat.disk.{u} k, {x | f x ≤ c + ε}) :=
    { toFun q := ⟨morseCellMap ψ hk ε (morseCellShrinkFactor ε ε' q.1 • q.2.down.val),
        (apply_morseCellMap_le hdisc hf hk (hnorm q.1 (mem_closedBall_zero_iff.1
          q.2.down.property))).trans (by linarith)⟩
      continuous_toFun := hcont.subtype_mk _ }
  have hH (q : unitInterval × TopCat.disk.{u} k) :
      (H q : M) = morseCellMap ψ hk ε (morseCellShrinkFactor ε ε' q.1 • q.2.down.val) := rfl
  -- Both maps of pairs, read through `TopPair.ofSubsetPreimageValIso`, are maps into a pair of
  -- the form `(X, A)`, to which `TopPair.homotopic_of_homotopy_fst` applies.
  set e := TopPair.ofSubsetPreimageValIso (X := TopCat.of M)
    (sublevel_mono f (by linarith : c - ε' ≤ c + ε))
  suffices h : TopPair.Homotopic
      ((morseCharacteristicPairMap hdisc hf hk (hε'.trans hε) ≫
        sublevelPairInclusion f (by linarith) (by linarith : c - ε' ≤ c + ε) (by linarith)
          le_rfl) ≫ e.inv)
      ((morseCharacteristicPairMap (closedBall_sqrt_inter_subset_of_le hε hdisc) hf hk hε' ≫
        sublevelPairInclusion f (by linarith) (by linarith : c - ε' ≤ c + ε) le_rfl
          (by linarith)) ≫ e.inv) by
    obtain ⟨G⟩ := h
    have G' := (TopPair.Homotopy.refl e.hom).comp G
    rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc,
      Category.assoc, e.inv_hom_id, Category.comp_id] at G'
    exact ⟨G'⟩
  refine TopPair.homotopic_of_homotopy_fst
    { toContinuousMap := H
      map_zero_left w := Subtype.ext ?_
      map_one_left w := Subtype.ext ?_ } ?_
  · simp only [ContinuousMap.toFun_eq_coe, hH, morseCellShrinkFactor, Set.Icc.coe_zero, zero_mul,
      sub_zero, one_smul, TopPair.Hom.fst_comp, e, TopPair.ofSubsetPreimageValIso_inv_fst,
      TopCat.hom_comp, TopCat.hom_id, ContinuousMap.comp_apply, ContinuousMap.id_apply,
      sublevelPairInclusion_fst, TopCat.hom_ofHom, morseCharacteristicPairMap_fst]
    exact ((ContinuousMap.inclusion_apply_coe _ _).trans
      (coe_morseCharacteristicMap_apply _ _ _ _ _)).symm
  · have h1 : morseCellShrinkFactor ε ε' 1 = √(ε' / ε) := by simp [morseCellShrinkFactor]
    have h2 : ε * (ε' / ε) = ε' := by
      rcases (hε'.trans hε).eq_or_lt with h | h
      · rw [← h, div_zero, mul_zero, le_antisymm (h ▸ hε) hε']
      · rw [mul_div_cancel₀ _ h.ne']
    rw [ContinuousMap.toFun_eq_coe, hH, h1, morseCellMap_smul hk (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg hε' (hε'.trans hε)), h2]
    simp only [TopPair.Hom.fst_comp, e, TopPair.ofSubsetPreimageValIso_inv_fst, TopCat.hom_comp,
      TopCat.hom_id, ContinuousMap.comp_apply, ContinuousMap.id_apply, sublevelPairInclusion_fst,
      TopCat.hom_ofHom, morseCharacteristicPairMap_fst]
    exact ((ContinuousMap.inclusion_apply_coe _ _).trans
      (coe_morseCharacteristicMap_apply _ _ _ _ _)).symm
  · intro t w hw
    rw [TauCeti.diskBoundaryPair_map, mem_range_diskBoundaryInclusion_iff] at hw
    have hs := morseCellShrinkFactor_nonneg hε' hε t
    have hw' : ‖morseCellShrinkFactor ε ε' t • w.down.val‖ = morseCellShrinkFactor ε ε' t := by
      rw [norm_smul, Real.norm_of_nonneg hs, hw, mul_one]
    change f (H (t, w)) ≤ c - ε'
    rw [hH, apply_morseCellMap_eq_sub_mul_norm_sq hdisc hf hk (hε'.trans hε)
      (hw'.le.trans (morseCellShrinkFactor_mem hε' hε t).2), hw']
    linarith [le_mul_morseCellShrinkFactor_sq hε' hε t]

end OpenPartialHomeomorph
