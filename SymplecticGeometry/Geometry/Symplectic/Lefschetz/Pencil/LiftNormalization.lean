/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Pencil.BlowupMap
public import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.Section

/-!
# Lifting normalizations at the other base points to the blowup

Let `ψ₀` normalize `(σ, J)` at `p₀`, let `ψ` be a normalized ball embedding of weight `l` and
width `ε` for it, and let `X = Blowup hN.blowupChart` carry the form `ω̃_{ψ,l,ε}` and the almost
complex blowup `J̃` of `J`. Off the image under `ψ` of the closed ball `B(l + ε)`, the blowdown
identifies `X` with `M`, and `ω̃_{ψ,l,ε}` and `J̃` with `σ` and `J`. So a normalization `ψ₀'` of
`(σ, J)` at another point `b'`, whose closed ball avoids `ψ '' B(l + ε)`, lifts to a
normalization of `(ω̃_{ψ,l,ε}, J̃)` at the point of `X` over `b'`. This is what lets the base
points of a Lefschetz pencil be blown up one after another (McDuff–Salamon, §7.1 and the sketch
after Theorem 7.4.12).

The lift of `ψ₀'` is `Blowup.ofPunctured c ∘ ψ₀'`, for the section `Blowup.ofPunctured c` of the
blowdown (`Blowup/Section.lean`). Since that section is injective, the lifts of two
normalizations have disjoint closed balls exactly when the normalizations have
(`Blowup.disjoint_ofPunctured_comp_image_iff`).

## Main results

* `SymplecticGeometry.IsNormalizedBallEmbedding.isNormalizedAt_ofPunctured_comp`: a normalization
  at another point, whose closed ball avoids `ψ '' B(l + ε)`, lifts to a normalization of the
  blowup form and the almost complex blowup at the point over it.
* `SymplecticGeometry.Blowup.ofPunctured_mem_blowdownPreimage_iff`,
  `SymplecticGeometry.Blowup.pencilMap_ofPunctured`,
  `SymplecticGeometry.Blowup.pencilMap_ofPunctured_comp_eq_smul_mk`: the lift of a point lies on
  the base locus of the blowup exactly when the point is a base point other than the centre, and
  the lifted normalization keeps its pencil equation for the pencil map `Blowup.pencilMap` of the
  blowup.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 and the sketch of proof after Theorem 7.4.12.
-/

public section

noncomputable section

open Set Function Topology Metric Projectivization
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti TauCeti.SmoothAlmostComplexStructure GluedAlong

/-! ### The lifted normalization -/

namespace IsNormalizedBallEmbedding

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) M}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin (n + 1) → ℂ) M} {p₀ : M} {δ : ℝ}
  {ψ₀ : StdSpace (Fin (n + 1)) → M} {hN : IsNormalizedAt σ J p₀ δ ψ₀}
  {ψ : StdSpace (Fin (n + 1)) → M} {r l ε : ℝ}
  {b' : M} {δ' : ℝ} {ψ₀' : StdSpace (Fin (n + 1)) → M}

omit [T2Space M] in
/-- A point outside `ψ '' B(l + ε)` lifts to a point outside the image under the lift `ψ̃` of
`closedNbhd n (l + ε)`. -/
private theorem ofPunctured_notMem_image (hψ : IsNormalizedBallEmbedding hN ψ r l ε) {x : M}
    (hx : x ∉ ψ '' closedBall 0 (l + ε)) :
    Blowup.ofPunctured hN.blowupChart x ∉
      hψ.ballLiftPartialDiffeomorph '' BlowupModel.closedNbhd n (l + ε) := by
  rintro ⟨y, hy, hyx⟩
  have hyr : y ∈ BlowupModel.openNbhd n r :=
    BlowupModel.closedNbhd_subset_openNbhd hψ.weight_add_width_lt hy
  apply hx
  refine ⟨_, mem_closedBall_zero_iff.2 (BlowupModel.mem_closedNbhd_iff.1 hy), ?_⟩
  have h := congrArg (Blowup.blowdown hN.blowupChart) hyx
  rwa [Blowup.blowdown_ofPunctured, hψ.ballLiftPartialDiffeomorph_apply ⟨y, hyr⟩,
    hψ.blowdown_ballLift] at h

/-- **Lifting a normalization at another point.** Let `ψ` be a normalized ball embedding of
weight `l` and width `ε` for a normalization at `p₀`, with a profile `h` of the blowup, and
pseudoholomorphic on `B(l + ε)`. A normalization `ψ₀'` of `(σ, J)` at `b'` on the ball of radius
`δ'`, whose closed ball does not meet `ψ '' B(l + ε)`, lifts to a normalization
`ofPunctured ∘ ψ₀'` of the blowup form `ω̃_{ψ,l,ε}` and the almost complex blowup of `J` at the
point of the blowup over `b'`. -/
theorem isNormalizedAt_ofPunctured_comp (hψ : IsNormalizedBallEmbedding hN ψ r l ε)
    {h : ℝ → ℝ} (hh : BlowupModel.IsBlowupProfile l ε h)
    (hJψ : ∀ z ∈ closedBall (0 : StdSpace (Fin (n + 1))) (l + ε),
      IsPseudoholomorphicAt (stdComplexStructure (Fin (n + 1))).constSmooth J ψ z)
    (hN' : IsNormalizedAt σ J b' δ' ψ₀')
    (hdisj : Disjoint (ψ₀' '' closedBall 0 δ') (ψ '' closedBall 0 (l + ε))) :
    IsNormalizedAt (hψ.normalizedBlowupForm h)
      (Blowup.almostComplexStructure hN.blowupChart J hN.blowupChart_isHolomorphic)
      (Blowup.ofPunctured hN.blowupChart b') δ' (Blowup.ofPunctured hN.blowupChart ∘ ψ₀') := by
  set c := hN.blowupChart
  set F := Blowup.ofPunctured c ∘ ψ₀'
  -- The closed ball of `ψ₀'` avoids the centre and the image of `closedNbhd n (l + ε)`.
  have hout : ∀ z ∈ closedBall (0 : StdSpace (Fin (n + 1))) δ',
      ψ₀' z ∉ ψ '' closedBall 0 (l + ε) := fun z hz ↦
    Set.disjoint_left.1 hdisj (mem_image_of_mem ψ₀' hz)
  have hne : ∀ z ∈ closedBall (0 : StdSpace (Fin (n + 1))) δ', ψ₀' z ≠ p₀ := fun z hz h0 ↦
    hout z hz (h0 ▸ ⟨0, mem_closedBall_self (by linarith [hψ.weight_pos, hψ.width_pos]),
      hψ.map_zero⟩)
  have hbd : ∀ z, Blowup.blowdown c (F z) = ψ₀' z := fun z ↦ Blowup.blowdown_ofPunctured c _
  have hbF : Blowup.blowdown c ∘ F = ψ₀' := funext hbd
  -- `ψ₀'` is smooth on an open set around its closed ball, which we shrink to avoid `p₀`.
  obtain ⟨⟨U, hU, hBU, hψU⟩, hinj, hσ'⟩ :=
    (isSymplecticBallEmbedding_def _ _ _).1 hN'.isSymplecticBallEmbedding
  have hF : ∀ z ∈ U ∩ ψ₀' ⁻¹' {p₀}ᶜ,
      ContMDiffAt 𝓘(ℝ, StdSpace (Fin (n + 1))) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ F z := fun z hz ↦
    (Blowup.contMDiffAt_ofPunctured hz.2).comp z (hψU.contMDiffAt (hU.mem_nhds hz.1))
  have hFd : ∀ z ∈ closedBall (0 : StdSpace (Fin (n + 1))) δ',
      MDifferentiableAt 𝓘(ℝ, StdSpace (Fin (n + 1))) 𝓘(ℝ, Fin (n + 1) → ℂ) F z := fun z hz ↦
    (hF z ⟨hBU hz, hne z hz⟩).mdifferentiableAt (by simp)
  refine isNormalizedAt_def.2 ⟨hψ.compatible_normalizedBlowupForm hh hJψ, hN'.pos,
    (isSymplecticBallEmbedding_def _ _ _).2 ⟨⟨U ∩ ψ₀' ⁻¹' {p₀}ᶜ,
    hψU.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton,
    fun z hz ↦ ⟨hBU hz, hne z hz⟩, fun z hz ↦ (hF z hz).contMDiffWithinAt⟩,
    fun x hx y hy hxy ↦ hinj hx hy (by simpa only [hbd] using congrArg (Blowup.blowdown c) hxy),
    fun z hz ↦ ?_⟩, congrArg (Blowup.ofPunctured c) hN'.map_zero, ?_⟩
  · -- Near `F z`, the blowup form is the pull-back of `σ` by the blowdown.
    have hz' := ball_subset_closedBall hz
    have hbdz : MDifferentiableAt 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ)
        (Blowup.blowdown c) (F z) := (Blowup.contMDiff_blowdown_real c).mdifferentiableAt
          (by simp)
    rw [mpullback_apply_congr (hψ.normalizedBlowupForm_eq_on_compl (h := h) (F z)
        (hψ.ofPunctured_notMem_image (hout z hz'))), SmoothForm.coe_mpullback,
      ← mpullback_comp_at (hFd z hz') hbdz, hbF]
    exact hσ' z hz
  · -- Near `F z`, the almost complex blowup is the pull-back of `J` by the blowdown.
    refine isPseudoholomorphicOn_iff.2 fun z hz ↦
      IsPseudoholomorphicAt.isPseudoholomorphicWithinAt ?_
    have hz' := ball_subset_closedBall hz
    have hD : F z ∉ Blowup.exceptionalDivisor c := by
      simpa [F] using hne z hz'
    have hJ' := ((hN'.isPseudoholomorphicOn.isPseudoholomorphicWithinAt hz)
      ).isPseudoholomorphicAt_of_mem_nhds (isOpen_ball.mem_nhds hz)
    exact IsPseudoholomorphicAt.of_comp (hbF ▸ hJ')
      (Blowup.isPseudoholomorphicAt_blowdown c J _ (F z))
      ((Blowup.isLocalDiffeomorphAt_blowdown_real c hD).isInvertible_mfderiv (by simp)).injective
      (hFd z hz')

end IsNormalizedBallEmbedding

/-! ### The pencil equation of the lifted normalization -/

namespace Blowup

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M] [T1Space M] {p₀ : M}
  {c : BlowupChart (n := 1) M p₀} {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)}
  {g : GL (Fin 2) ℂ}

omit [T1Space M] in
/-- The lift `ofPunctured c x` of `x` lies on the base locus `blowdownPreimage c B` of the blowup
exactly when `x ∈ B` and `x` is not the centre. -/
theorem ofPunctured_mem_blowdownPreimage_iff {x : M} :
    ofPunctured c x ∈ blowdownPreimage c B ↔ x ∈ B ∧ x ≠ p₀ := by
  simp [mem_blowdownPreimage]

/-- If `p₀ ∈ B`, then at a point `x ∉ B` the pencil map of the blowup takes at the lift
`ofPunctured c x` the value of `π` at `x`. -/
theorem pencilMap_ofPunctured (hp₀ : p₀ ∈ B) {x : M} (hx : x ∉ B) :
    pencilMap c π g (ofPunctured c x) = π ⟨x, Finset.mem_complOpens.2 hx⟩ := by
  have hne : x ≠ p₀ := fun h ↦ hx (h ▸ hp₀)
  have hB : blowdown c (ofPunctured c x) ∈ B.complOpens := by
    simpa using Finset.mem_complOpens.2 hx
  rw [pencilMap_of_notMem (by simpa using hne) hB]
  simp only [blowdown_ofPunctured]

/-- **The pencil equation of a lifted normalization.** Let `p₀ ∈ B`, and let `ψ'` avoid `B` on the
punctured ball of radius `δ'`, with `π (ψ' z) = g' • [w]` there, for `w` the point `z` read in
`Fin 2 → ℂ`. Then the pencil map of the blowup satisfies the same equation along the lift
`ofPunctured c ∘ ψ'`, which avoids the base locus `blowdownPreimage c B` there
(`ofPunctured_mem_blowdownPreimage_iff`). -/
theorem pencilMap_ofPunctured_comp_eq_smul_mk (hp₀ : p₀ ∈ B) {δ' : ℝ}
    {ψ' : StdSpace (Fin 2) → M} {g' : GL (Fin 2) ℂ}
    (hB : ∀ z ∈ ball (0 : StdSpace (Fin 2)) δ', z ≠ 0 → ψ' z ∉ B)
    (hπ : ∀ z (hz : z ∈ ball (0 : StdSpace (Fin 2)) δ') (h0 : z ≠ 0),
      π ⟨ψ' z, Finset.mem_complOpens.2 (hB z hz h0)⟩ =
        g' • mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
          ((LinearEquiv.map_ne_zero_iff _).2 h0))
    {z : StdSpace (Fin 2)} (hz : z ∈ ball 0 δ') (h0 : z ≠ 0) :
    pencilMap c π g ((ofPunctured c ∘ ψ') z) =
      g' • mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
        ((LinearEquiv.map_ne_zero_iff _).2 h0) := by
  rw [comp_apply, pencilMap_ofPunctured hp₀ (hB z hz h0), hπ z hz h0]

end Blowup

end SymplecticGeometry

end
