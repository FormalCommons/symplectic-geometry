/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve

/-!
# Symplectic trivializations over a neighbourhood of the 1-skeleton

Let `proj : M → B` carry an atlas `A` with model fibre `F` and a two-form `σ` on `F`, such that
every smooth loop of `B` has a symplectic trivialization along it
(`TauCeti.MapFiber.Atlas.HasSymplecticTrivializationsAlongLoops`). This file is about gluing
symplectic trivializations of `proj`, that is trivializations whose coordinate changes with the
charts of `A` preserve `σ`, so as to cover a neighbourhood of the 1-skeleton of a triangulation
of `B`.

The first step is a condition on coordinate changes. For two symplectic trivializations `e` and
`e'`, connected open sets `V` and `W` inside their base sets, and two points `q`, `q'` of
`V ∩ W`, let `g x` be the coordinate change from `e` to `e'` over `x`. Then
`(g q')⁻¹ * g q` lies in the isotopy stabilizer of `σ`
(`TauCeti.MapFiber.Atlas.coordChange_inv_mul_mem_isotopyStabilizer`). Indeed, join `q` to `q'`
by a smooth curve in `V` and `q'` back to `q` by one in `W`, take the loop they form
(`SymplecticGeometry.loopConcat`) and a symplectic trivialization `Φ` along it. Read in `e`, the
slices of `Φ` over the first half of the loop give an isotopy of `F` preserving `σ`, and so do
its slices over the second half, read in `e'`
(`IsSymplecticTrivializationAlong.diffeomorphIn_mul_inv_mem_isotopyStabilizer`). At `q` and `q'`
the two readings differ by `g q` and `g q'`
(`IsSymplecticTrivializationAlong.diffeomorphIn_eq_mul_diffeomorphIn`), so `(g q')⁻¹ * g q` is
the product of the first isotopy's final map and a conjugate, by a diffeomorphism preserving `σ`,
of the second one's (Tau Ceti's `TauCeti.SmoothForm.mul_mul_inv_mem_isotopyStabilizer`).

## Main results

* `TauCeti.MapFiber.Atlas.coordChange_inv_mul_mem_isotopyStabilizer`: the coordinate changes
  between two symplectic trivializations at two points joined inside connected open subsets of
  both base sets differ by an element of the isotopy stabilizer of `σ`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  Exercise 6.5.1.
-/

public section

open Set Function SymplecticGeometry
open scoped Manifold ContDiff

namespace TauCeti

namespace MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [CompleteSpace EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [BoundarylessManifold IF F] {proj : M → B} {A : Atlas F proj}

/-- **Coordinate changes between symplectic trivializations differ by an isotopy.** Suppose every
smooth loop of `B` has a symplectic trivialization along it. Let `e` and `e'` be smooth
trivializations of `proj` whose coordinate changes with the charts of `A` preserve `σ`, `V` and
`W` preconnected open sets inside the base sets of `e` and `e'`, and `q`, `q'` points of `V ∩ W`.
If `g q` and `g q'` are diffeomorphisms of `F` that are the coordinate changes from `e` to `e'`
over `q` and `q'`, then `(g q')⁻¹ * g q` lies in the isotopy stabilizer of `σ`. -/
theorem coordChange_inv_mul_mem_isotopyStabilizer {σ : SmoothTwoForm IF F}
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ) {e e' : Bundle.Trivialization F proj}
    (he : e.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    (he' : e'.IsContMDiffCoordChangeMem IM IB A (SmoothForm.diffeomorphStabilizer σ))
    {V W : Set B} (hVo : IsOpen V) (hV : IsPreconnected V) (hVe : V ⊆ e.baseSet)
    (hWo : IsOpen W) (hW : IsPreconnected W) (hWe : W ⊆ e'.baseSet)
    {g : B → F ≃ₘ⟮IF, IF⟯ F} {q q' : B} (hq : q ∈ V ∩ W) (hq' : q' ∈ V ∩ W)
    (hgq : ⇑(g q) = e.coordChange e' q) (hgq' : ⇑(g q') = e.coordChange e' q') :
    (g q')⁻¹ * g q ∈ SmoothForm.isotopyStabilizer σ := by
  obtain ⟨γ₁, hγ₁, h₁₀, h₁₁, h₁V⟩ :=
    exists_contMDiff_curve_of_isOpen (I := IB) (n := ⊤) hVo hV hq.1 hq'.1
  obtain ⟨γ₂, hγ₂, h₂₀, h₂₁, h₂W⟩ :=
    exists_contMDiff_curve_of_isOpen (I := IB) (n := ⊤) hWo hW hq'.2 hq.2
  set γ := loopConcat γ₁ γ₂ with hγ_def
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ := hγ₁.loopConcat hγ₂
    ((h₁₁ 1 le_rfl).trans (h₂₀ 0 le_rfl).symm) ((h₂₁ 1 le_rfl).trans (h₁₀ 0 le_rfl).symm)
  obtain ⟨Φ, hΦ⟩ := (hasSymplecticTrivializationsAlongLoops_def A σ).1 hL γ hγ
    (loopConcat_periodic _ _)
  have hγ₀ : γ 0 = q := by rw [hγ_def, loopConcat_zero, h₁₀ 0 le_rfl]
  have hγ₁' : γ 1 = q := by rw [hγ_def, loopConcat_one, h₁₀ 0 le_rfl]
  have hγh : γ (1 / 2) = q' := by
    rw [hγ_def, loopConcat_of_le _ _ (by norm_num) le_rfl,
      Real.smoothTransition.one_of_one_le (by norm_num), h₁₁ 1 le_rfl]
  -- The first half of the loop runs in `V`, the second half in `W`.
  have hV' : γ '' uIcc 0 (1 / 2) ⊆ e.baseSet := by
    rintro _ ⟨t, ht, rfl⟩
    rw [uIcc_of_le (by norm_num)] at ht
    rw [hγ_def, loopConcat_of_le _ _ ht.1 ht.2]
    exact hVe (h₁V _)
  have hW' : γ '' uIcc (1 / 2) 1 ⊆ e'.baseSet := by
    rintro _ ⟨t, ht, rfl⟩
    rw [uIcc_of_le (by norm_num)] at ht
    refine hWe ?_
    rcases ht.1.eq_or_lt with rfl | ht₀
    · exact hγh ▸ hq'.2
    rcases ht.2.lt_or_eq with ht₁ | rfl
    · rw [hγ_def, loopConcat_of_lt _ _ ht₀ ht₁]
      exact h₂W _
    · exact hγ₁' ▸ hq.2
  have h₀ : γ 0 ∈ e.baseSet := hγ₀ ▸ hVe hq.1
  have h₁ : γ 1 ∈ e.baseSet := hγ₁' ▸ hVe hq.1
  have h₁' : γ 1 ∈ e'.baseSet := hγ₁' ▸ hWe hq.2
  have hh : γ (1 / 2) ∈ e.baseSet := hγh ▸ hVe hq'.1
  have hh' : γ (1 / 2) ∈ e'.baseSet := hγh ▸ hWe hq'.2
  set c := he.coordChangeMem
  set c' := he'.coordChangeMem
  -- The two readings at `q'` and at `q` differ by `g q'` and `g q`.
  have hgq'' : g q' = hΦ.diffeomorphIn c' (1 / 2) hh' * (hΦ.diffeomorphIn c (1 / 2) hh)⁻¹ :=
    eq_mul_inv_of_mul_eq (hΦ.diffeomorphIn_eq_mul_diffeomorphIn c c' hh hh'
      (hγh ▸ hgq')).symm
  have hgq''' : g q = hΦ.diffeomorphIn c' 1 h₁' * (hΦ.diffeomorphIn c 0 h₀)⁻¹ := by
    have h₀₁ : hΦ.diffeomorphIn c 1 h₁ = hΦ.diffeomorphIn c 0 h₀ := by
      simpa using hΦ.diffeomorphIn_add_one c h₀ (by simpa using h₁)
    refine eq_mul_inv_of_mul_eq ?_
    rw [← h₀₁]
    exact (hΦ.diffeomorphIn_eq_mul_diffeomorphIn c c' h₁ h₁' (hγ₁' ▸ hgq)).symm
  have hk : hΦ.diffeomorphIn c (1 / 2) hh * (hΦ.diffeomorphIn c' (1 / 2) hh')⁻¹ ∈
      SmoothForm.diffeomorphStabilizer σ :=
    mul_mem (hΦ.diffeomorphIn_mem c _ _) (inv_mem (hΦ.diffeomorphIn_mem c' _ _))
  have key := mul_mem (SmoothForm.mul_mul_inv_mem_isotopyStabilizer hk
    (hΦ.diffeomorphIn_mul_inv_mem_isotopyStabilizer he' hW' hh' h₁'))
    (hΦ.diffeomorphIn_mul_inv_mem_isotopyStabilizer he hV' h₀ hh)
  rw [hgq'', hgq''']
  convert key using 1
  group

end MapFiber.Atlas

end TauCeti

end
