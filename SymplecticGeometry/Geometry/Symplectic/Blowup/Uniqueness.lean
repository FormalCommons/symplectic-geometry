/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Blowup.Normalized.Class
import SymplecticGeometry.LinearAlgebra.Complex.Finrank
import SymplecticGeometry.Geometry.Symplectic.Blowup.BallNormalization
import SymplecticGeometry.Geometry.Symplectic.Blowup.Normalized.Diffeomorph
import SymplecticGeometry.Geometry.Symplectic.Blowup.Normalized.Primitive
import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Ball.Based
import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Ball.Comp
import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Ball.Isotopy
import SymplecticGeometry.Geometry.Symplectic.Manifold.LiouvilleMeasure
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv

/-!
# Uniqueness of the symplectic blowup: paths, classes and isotopies of blowup forms

Fix a normalization `hN : IsNormalizedAt σ J p₀ δ ψ₀` and two normalized ball embeddings
`hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l₁ ε₁` and
`hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l₂ ε₂`.
This file shows that their forms `ω̃_{ψ₁,l₁,ε₁}` and `ω̃_{ψ₂,l₂,ε₂}` on `Blowup hN.blowupChart`
are joined by a smooth family of symplectic forms, and that their de Rham classes have the same
image in real singular cohomology when the weights agree, and only then when `1 ≤ n` or when
`n = 0` and `M` is compact (McDuff–Salamon, Theorem 7.1.23). For equal weights, when the
restrictions of `ψ₁` and `ψ₂` to the ball of that radius are joined by a smooth family of
symplectic ball embeddings centred at `p₀`, the two forms differ by a compactly supported
diffeotopy of the blowup; for a family whose centre moves, they still differ by a diffeomorphism,
and by such a diffeotopy again when `M` is simply connected (McDuff–Salamon, Corollary 7.1.26).

## Main results

* `SymplecticGeometry.IsNormalizedBallEmbedding.exists_path_normalizedBlowupForm`: the forms of two
  normalized ball embeddings are the ends of a smooth path of symplectic forms on the blowup.
* `SymplecticGeometry.IsNormalizedBallEmbedding.deRhamHom_normalizedBlowupForm_eq_of_weight_eq`:
  for equal weights, the classes of the two forms have the same image in real cohomology.
* `SymplecticGeometry.IsNormalizedBallEmbedding.deRhamHom_normalizedBlowupForm_eq_iff`: for
  `1 ≤ n`, the two images agree if and only if `l₁ = l₂`.
* `IsNormalizedBallEmbedding.deRhamHom_normalizedBlowupForm_eq_iff_of_compactSpace`: for `n = 0`
  and compact `M`, the two images agree if and only if `l₁ = l₂`.
* `SymplecticGeometry.IsNormalizedBallEmbedding.exists_diffeotopy_of_based_family`: a family of
  ball embeddings with a fixed centre between equal-weight restrictions of `ψ₁` and `ψ₂` gives a
  compactly supported diffeotopy whose final map pulls the form of `ψ₂` back to that of `ψ₁`.
* `SymplecticGeometry.IsNormalizedBallEmbedding.exists_diffeomorph_of_comp_eqOn`: a
  symplectomorphism of `M` taking `ψ₁` to `ψ₂` on a ball larger than `B(l)` gives a
  diffeomorphism of the blowup that pulls the form of `ψ₂` back to that of `ψ₁`.
* `SymplecticGeometry.IsNormalizedBallEmbedding.exists_diffeomorph_of_family`: for a family whose
  centre may move, a diffeomorphism of the blowup pulls the form of `ψ₂` back to that of `ψ₁`.
* `SymplecticGeometry.IsNormalizedBallEmbedding.exists_diffeotopy_of_simplyConnected`: on a simply
  connected `M`, a family whose centre may move gives a compactly supported diffeotopy as in the
  based case.

## Implementation notes

For the path, both embeddings equal `ψ₀` on `B(a)`, `a = min ε₁ ε₂`. Take `l' = ε' = a / 3`.
Moving each `ψᵢ` linearly in weight and width from `(lᵢ, εᵢ)` to `(l', ε')` gives a smooth
family of symplectic forms (`IsNormalizedBallEmbedding.exists_family_normalizedBlowupForm`).
The family of `ψ₁` ends, and the reversed family of `ψ₂` starts, at the same form, by
`IsNormalizedBallEmbedding.normalizedBlowupForm_eq_of_eqOn`, so the two concatenate to a smooth
family (`IsSmoothFamily.glue_collaredHalves`).

For the converse, by `IsNormalizedBallEmbedding.deRhamHom_normalizedBlowupForm` the two images
differ by `π (l₁² - l₂²)` times the real image of `Blowup.exceptionalClass`, which is not zero for
`1 ≤ n` (`Blowup.singularCohomologyRealImageAddMonoidHom_exceptionalClass_ne_zero`); the weights
are positive, so `l₁ = l₂`.

For `n = 0` this argument does not apply, and the total area decides instead. The images agree
for the default profiles too, as they do not depend on the profile, so by the de Rham theorem
(`TauCeti.bijective_deRhamHom`) the default forms have the same de Rham class. Both forms carry
the same symplectic orientation `o`, which is constant along the path above
(`TauCeti.SmoothTwoForm.volumeOrientation_eq_of_isSmoothFamily`). On the compact blowup, two such
forms have the same total Liouville measure
(`TauCeti.SmoothTwoForm.liouvilleMeasure_univ_eq_of_mk_eq`, which integrates the class against
`o`). That measure is the area of `σ` minus the volume of `B(lᵢ)`
(`SymplecticGeometry.IsNormalizedBallEmbedding.liouvilleMeasure_normalizedBlowupForm_add`),
finite on compact `M`, and the volume `π lᵢ²` of the disc determines `lᵢ > 0`.

For the isotopy along a based family `e` of radius `l`, the family is first enlarged: the
Hamiltonian extension `SymplecticGeometry.IsSymplecticBallFamily.exists_hasHamiltonian_extension`
gives a diffeotopy `Φ` with `Φ_t ∘ ψ₁ = e_t` on `B(l)` and `Φ_1 ∘ ψ₁ = ψ₂` on some `B(ρ)`,
`l < ρ`, so `f (t, z) = Φ (t, ψ₁ z)` is a based family of a radius larger than `l`. Its ends
agree near `0`, so `SymplecticGeometry.exists_family_comp_eqOn` reparametrizes it by
symplectomorphisms `χ_t` of `B(ρ)` (`SymplecticGeometry.IsSymplecticBallFamily.comp_of_mapsTo`)
into a family `g` that equals `ψ₁`, hence `ψ₀`, near `0`. For a small width `ε'`, every slice of
`g` is a normalized ball embedding of weight `l` and width `ε'`, so Moser's argument along the
family (`IsNormalizedBallEmbedding.exists_diffeotopy_normalizedBlowupForm_of_family`) relates the
forms of its ends, which are those of `ψ₁` and `ψ₂` at width `ε'`
(`IsNormalizedBallEmbedding.normalizedBlowupForm_eq_of_eqOn`). Composing with the diffeotopies of
`IsNormalizedBallEmbedding.exists_diffeotopy_normalizedBlowupForm_of_width_le`, which change the
widths back to `ε₁` and `ε₂`, gives the result.

Let `Φ₁` be a symplectomorphism with `Φ₁ ∘ ψ₁ = ψ₂` on `B(ρ)`, `l < ρ`. As `ψ₁ = ψ₂ = ψ₀` near
`0`, `Φ₁` is the identity near `p₀` (`IsNormalizedBallEmbedding.eventually_apply_eq_self`), so
it lifts to the blowup (`Blowup.liftDiffeomorph`), and for a width `ε'` with `l + ε' < ρ` the
lift pulls the form of `ψ₂` back to that of `ψ₁` at width `ε'`
(`IsNormalizedBallEmbedding.mpullback_liftDiffeomorph_normalizedBlowupForm`). The width
diffeotopies above then change the widths back. When the centre of `e` moves, the final map of
the Hamiltonian extension above is such a `Φ₁`, so no normalization of the family is needed.

On a simply connected `M`, a family whose centre moves is first replaced by one with the same
ends whose centre stays at `p₀` (`SymplecticGeometry.exists_based_family_of_family`), and the
based case applies.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.1,
  Theorem 7.1.23, and its proof, and Corollary 7.1.26.
-/

public section

noncomputable section

open Set Topology Metric MeasureTheory Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti BlowupModel

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) M}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin (n + 1) → ℂ) M} {p₀ : M} {δ : ℝ}
  {ψ₀ : StdSpace (Fin (n + 1)) → M} {hN : IsNormalizedAt σ J p₀ δ ψ₀}
  {ψ₁ ψ₂ : StdSpace (Fin (n + 1)) → M} {r₁ r₂ l₁ l₂ ε₁ ε₂ : ℝ}

namespace IsNormalizedBallEmbedding

variable [T2Space M]

/-- **The forms of two normalized ball embeddings are joined by a path of symplectic forms.**
Let `M` be Hausdorff, `σ` symplectic, and `ψ₁`, `ψ₂` normalized ball embeddings, for the same
normalization, of radii `rᵢ`, weights `lᵢ` and widths `εᵢ`. There is a smooth family `τ` of
symplectic two-forms on the blowup, over `t ∈ unitInterval`, with `τ 0 = ω̃_{ψ₁,l₁,ε₁}` and
`τ 1 = ω̃_{ψ₂,l₂,ε₂}`, for the profiles `blowupProfile lᵢ εᵢ`. The class of `τ t` may change with
`t`. -/
theorem exists_path_normalizedBlowupForm (hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l₁ ε₁)
    (hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l₂ ε₂) (hσ : σ.IsSymplectic) :
    ∃ τ : unitInterval → SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) (Blowup hN.blowupChart),
      IsSmoothFamily (𝓡∂ 1) τ ∧ (∀ t, (τ t).IsSymplectic) ∧ τ 0 = hψ₁.normalizedBlowupForm ∧
      τ 1 = hψ₂.normalizedBlowupForm := by
  -- The common small weight and width.
  set a := min ε₁ ε₂
  have ha : 0 < a := lt_min hψ₁.width_pos hψ₂.width_pos
  have hl' : 0 < a / 3 := by positivity
  have h₁ : a / 3 ≤ ε₁ := by linarith [min_le_left ε₁ ε₂]
  have h₂ : a / 3 ≤ ε₂ := by linarith [min_le_right ε₁ ε₂]
  have hr₁ : a / 3 + a / 3 < r₁ := by linarith [min_le_left ε₁ ε₂, hψ₁.width_lt_radius]
  have hr₂ : a / 3 + a / 3 < r₂ := by linarith [min_le_right ε₁ ε₂, hψ₂.width_lt_radius]
  have hid : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t : unitInterval ↦ (t : ℝ) := contMDiff_subtypeVal_Icc
  obtain ⟨τ₁, hτ₁, hτ₁s, hτ₁0, hτ₁1⟩ := hψ₁.exists_family_normalizedBlowupForm hσ hl' hl' h₁ hr₁
    hid unitInterval.nonneg unitInterval.le_one
  obtain ⟨τ₂, hτ₂, hτ₂s, hτ₂0, hτ₂1⟩ := hψ₂.exists_family_normalizedBlowupForm hσ hl' hl' h₂ hr₂
    (contMDiff_const.sub hid) (fun t ↦ sub_nonneg.2 (unitInterval.le_one t))
    fun t ↦ by linarith [unitInterval.nonneg t]
  -- The two families meet at the weight and width `a / 3`, where both embeddings are `ψ₀`.
  have hmid : τ₁ 1 = τ₂ 0 := by
    rw [hτ₁1 1 Set.Icc.coe_one, hτ₂1 0 (by simp)]
    refine normalizedBlowupForm_eq_of_eqOn _ _ (a := a) (fun z hz ↦ ?_) (by linarith) _
    have hz := mem_ball_zero_iff.1 hz
    exact (hψ₁.eqOn (mem_closedBall_zero_iff.2 (by linarith [min_le_left ε₁ ε₂]))).trans
      (hψ₂.eqOn (mem_closedBall_zero_iff.2 (by linarith [min_le_right ε₁ ε₂]))).symm
  refine ⟨collaredConcat τ₁ τ₂, hτ₁.glue_collaredHalves hτ₂ hmid, fun t ↦ ?_,
    (collaredConcat_zero τ₁ τ₂).trans (hτ₁0 0 Set.Icc.coe_zero),
    (collaredConcat_one τ₁ τ₂).trans (hτ₂0 1 (by simp))⟩
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · exact collaredConcat_of_le h ▸ hτ₁s _
  · exact collaredConcat_of_lt h ▸ hτ₂s _

/-- **Equal weights give equal classes.** Let `M` be Hausdorff, second countable and σ-compact,
`σ` symplectic, and `ψ₁`, `ψ₂` normalized ball embeddings, for the same normalization, of weights
`l₁`, `l₂`, with profiles `h₁`, `h₂` of the blowup. If `l₁ = l₂`, the classes of the forms
`ω̃_{ψ₁,l₁,ε₁}` and `ω̃_{ψ₂,l₂,ε₂}` have the same image under `TauCeti.deRhamHom` in
`H²(Blowup; ℝ)`. -/
theorem deRhamHom_normalizedBlowupForm_eq_of_weight_eq [SecondCountableTopology M]
    [SigmaCompactSpace M] (hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l₁ ε₁)
    (hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l₂ ε₂) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IsBlowupProfile l₁ ε₁ h₁) (hh₂ : IsBlowupProfile l₂ ε₂ h₂) (hσ : σ.IsSymplectic)
    (hl : l₁ = l₂) :
    deRhamHom 𝓘(ℝ, Fin (n + 1) → ℂ) (Blowup hN.blowupChart) 2
        (deRhamCohomology.mk _ 2 ⟨hψ₁.normalizedBlowupForm h₁,
          (hψ₁.isSymplectic_normalizedBlowupForm hh₁ hσ).isClosed.mem_closedForms⟩) =
      deRhamHom 𝓘(ℝ, Fin (n + 1) → ℂ) (Blowup hN.blowupChart) 2
        (deRhamCohomology.mk _ 2 ⟨hψ₂.normalizedBlowupForm h₂,
          (hψ₂.isSymplectic_normalizedBlowupForm hh₂ hσ).isClosed.mem_closedForms⟩) := by
  rw [hψ₁.deRhamHom_normalizedBlowupForm hh₁ hσ, hψ₂.deRhamHom_normalizedBlowupForm hh₂ hσ, hl]

/-- **Normalized blowup forms have equal classes exactly for equal weights.** Let `M` be
Hausdorff, second countable and σ-compact, of complex dimension `n + 1 ≥ 2`, `σ` symplectic, and
`ψ₁`, `ψ₂` normalized ball embeddings, for the same normalization, of weights `l₁`, `l₂`, with
profiles `h₁`, `h₂` of the blowup. The classes of the forms `ω̃_{ψ₁,l₁,ε₁}` and `ω̃_{ψ₂,l₂,ε₂}`
have the same image under `TauCeti.deRhamHom` in `H²(Blowup; ℝ)` if and only if `l₁ = l₂`. -/
theorem deRhamHom_normalizedBlowupForm_eq_iff [SecondCountableTopology M]
    [SigmaCompactSpace M] (hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l₁ ε₁)
    (hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l₂ ε₂) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IsBlowupProfile l₁ ε₁ h₁) (hh₂ : IsBlowupProfile l₂ ε₂ h₂) (hσ : σ.IsSymplectic)
    (hn : 1 ≤ n) :
    deRhamHom 𝓘(ℝ, Fin (n + 1) → ℂ) (Blowup hN.blowupChart) 2
        (deRhamCohomology.mk _ 2 ⟨hψ₁.normalizedBlowupForm h₁,
          (hψ₁.isSymplectic_normalizedBlowupForm hh₁ hσ).isClosed.mem_closedForms⟩) =
      deRhamHom 𝓘(ℝ, Fin (n + 1) → ℂ) (Blowup hN.blowupChart) 2
        (deRhamCohomology.mk _ 2 ⟨hψ₂.normalizedBlowupForm h₂,
          (hψ₂.isSymplectic_normalizedBlowupForm hh₂ hσ).isClosed.mem_closedForms⟩) ↔
      l₁ = l₂ := by
  refine ⟨fun h ↦ ?_, hψ₁.deRhamHom_normalizedBlowupForm_eq_of_weight_eq hψ₂ hh₁ hh₂ hσ⟩
  rw [hψ₁.deRhamHom_normalizedBlowupForm hh₁ hσ, hψ₂.deRhamHom_normalizedBlowupForm hh₂ hσ,
    add_right_inj] at h
  have h' := smul_left_injective ℝ
    (Blowup.singularCohomologyRealImageAddMonoidHom_exceptionalClass_ne_zero _ hn) h
  rw [mul_right_inj' Real.pi_ne_zero] at h'
  exact (pow_left_inj₀ hψ₁.weight_pos.le hψ₂.weight_pos.le two_ne_zero).1 h'

/-- **On a compact surface, normalized blowup forms have equal classes exactly for equal
weights.** Let `M` be compact, Hausdorff and second countable, of complex dimension `n + 1 = 1`,
`σ` symplectic, and `ψ₁`, `ψ₂` normalized ball embeddings, for the same normalization, of weights
`l₁`, `l₂`, with profiles `h₁`, `h₂` of the blowup. The classes of the forms `ω̃_{ψ₁,l₁,ε₁}` and
`ω̃_{ψ₂,l₂,ε₂}` have the same image under `TauCeti.deRhamHom` in `H²(Blowup; ℝ)` if and only if
`l₁ = l₂`. -/
theorem deRhamHom_normalizedBlowupForm_eq_iff_of_compactSpace [SecondCountableTopology M]
    [CompactSpace M] (hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l₁ ε₁)
    (hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l₂ ε₂) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IsBlowupProfile l₁ ε₁ h₁) (hh₂ : IsBlowupProfile l₂ ε₂ h₂) (hσ : σ.IsSymplectic)
    (hn : n = 0) :
    deRhamHom 𝓘(ℝ, Fin (n + 1) → ℂ) (Blowup hN.blowupChart) 2
        (deRhamCohomology.mk _ 2 ⟨hψ₁.normalizedBlowupForm h₁,
          (hψ₁.isSymplectic_normalizedBlowupForm hh₁ hσ).isClosed.mem_closedForms⟩) =
      deRhamHom 𝓘(ℝ, Fin (n + 1) → ℂ) (Blowup hN.blowupChart) 2
        (deRhamCohomology.mk _ 2 ⟨hψ₂.normalizedBlowupForm h₂,
          (hψ₂.isSymplectic_normalizedBlowupForm hh₂ hσ).isClosed.mem_closedForms⟩) ↔
      l₁ = l₂ := by
  refine ⟨fun h ↦ ?_, hψ₁.deRhamHom_normalizedBlowupForm_eq_of_weight_eq hψ₂ hh₁ hh₂ hσ⟩
  subst hn
  have hk : finrank ℝ (Fin (0 + 1) → ℂ) = 2 * 1 := by simp [Complex.finrank_real_pi]
  have : Fact (finrank ℝ (Fin (0 + 1) → ℂ) = 2 * 1) := ⟨hk⟩
  borelize M (Blowup hN.blowupChart)
  -- The images do not depend on the profiles, so those of the default forms agree, and by the de
  -- Rham theorem so do the classes of the default forms.
  have hb₁ := isBlowupProfile_blowupProfile hψ₁.weight_pos hψ₁.width_pos
  have hb₂ := isBlowupProfile_blowupProfile hψ₂.weight_pos hψ₂.width_pos
  rw [hψ₁.deRhamHom_normalizedBlowupForm hh₁ hσ, hψ₂.deRhamHom_normalizedBlowupForm hh₂ hσ,
    ← hψ₁.deRhamHom_normalizedBlowupForm hb₁ hσ, ← hψ₂.deRhamHom_normalizedBlowupForm hb₂ hσ] at h
  have hmk := (bijective_deRhamHom _ _ 2).1 h
  -- The two forms have the same symplectic orientation, which is constant along the path
  -- between them.
  have hω₁ := (hψ₁.isSymplectic_normalizedBlowupForm hb₁ hσ).isNondegenerate
  have hω₂ := (hψ₂.isSymplectic_normalizedBlowupForm hb₂ hσ).isNondegenerate
  have ho : hω₁.volumeOrientation hk = hω₂.volumeOrientation hk := by
    obtain ⟨τ, hτ, hτs, hτ0, hτ1⟩ := hψ₁.exists_path_normalizedBlowupForm hψ₂ hσ
    have := SmoothTwoForm.volumeOrientation_eq_of_isSmoothFamily hτ
      (fun t ↦ (hτs t).isNondegenerate) hk 0 1
    -- The proofs of nondegeneracy depend on the forms, so generalize them before rewriting.
    revert hω₁ hω₂
    rw [← hτ0, ← hτ1]
    exact fun _ _ ↦ this
  -- On the compact blowup, the two forms therefore have the same total area.
  have hA := SmoothTwoForm.liouvilleMeasure_univ_eq_of_mk_eq hω₁ hω₂ _ _ ho hmk
  -- Each area is that of `σ` minus the volume of the ball `B(lᵢ)`, which is `lᵢ²` times that of
  -- the unit ball.
  have hV := (hψ₁.liouvilleMeasure_normalizedBlowupForm_add (m := 1) hb₁).trans
    (hψ₂.liouvilleMeasure_normalizedBlowupForm_add (m := 1) hb₂).symm
  rw [hA, ENNReal.add_right_inj (measure_ne_top _ _),
    Measure.addHaar_closedBall _ _ hψ₁.weight_pos.le,
    Measure.addHaar_closedBall _ _ hψ₂.weight_pos.le,
    ENNReal.mul_left_inj (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne,
    ENNReal.ofReal_eq_ofReal_iff (pow_nonneg hψ₁.weight_pos.le _)
      (pow_nonneg hψ₂.weight_pos.le _)] at hV
  exact (pow_left_inj₀ hψ₁.weight_pos.le hψ₂.weight_pos.le (by simp)).1 hV

/-- Steps 1 and 2 of `exists_diffeotopy_of_based_family`. For `ψ₁`, `ψ₂` and a based family `e`
of radius `l` between them, as there, there are a radius `ρ > l` and a smooth family `g` of
symplectic embeddings of `B(ρ)` with `g (0, ·) = ψ₁`, `g (1, ·) = ψ₂` on `B(ρ)`, and
`g (t, ·) = ψ₁` on a ball `B(ρ₀)`, `0 < ρ₀`, for every `t`. -/
private theorem exists_family_eqOn_of_based_family [SigmaCompactSpace M] {l : ℝ}
    (hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l ε₁) (hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l ε₂)
    (hσ : σ.IsSymplectic) {e : unitInterval × StdSpace (Fin (n + 1)) → M}
    (he : IsSymplecticBallFamily σ l e) (he₀ : ∀ z ∈ closedBall 0 l, e (0, z) = ψ₁ z)
    (he₁ : ∀ z ∈ closedBall 0 l, e (1, z) = ψ₂ z) (hep : ∀ t, e (t, 0) = p₀) :
    ∃ ρ, l < ρ ∧ ∃ g : unitInterval × StdSpace (Fin (n + 1)) → M, IsSymplecticBallFamily σ ρ g ∧
      (∀ z, g (0, z) = ψ₁ z) ∧ (∀ z ∈ closedBall 0 ρ, g (1, z) = ψ₂ z) ∧
      ∃ ρ₀, 0 < ρ₀ ∧ ∀ t, ∀ z ∈ closedBall 0 ρ₀, g (t, z) = ψ₁ z := by
  have hdim : finrank ℝ (Fin (n + 1) → ℂ) = 2 * (n + 1) := by
    rw [Complex.finrank_real_pi, Fintype.card_fin]
  have hl := hψ₁.weight_pos
  have hlR : l < min r₁ r₂ := lt_min (by linarith [hψ₁.weight_add_width_lt, hψ₁.width_pos])
    (by linarith [hψ₂.weight_add_width_lt, hψ₂.width_pos])
  have hj₁ := hψ₁.isSymplecticBallEmbedding.mono (min_le_left r₁ r₂)
  -- Step 1: a Hamiltonian diffeotopy `Φ` extends `e`, and takes `ψ₁` to `ψ₂` on a ball `B(ρ)`
  -- with `l < ρ`. So `f (t, z) = Φ (t, ψ₁ z)` is a family from `ψ₁` to `ψ₂` on `B(ρ)`.
  obtain ⟨ρ, hlρ, hρR, Φ, F, K, -, hΦ, -, -, -, hΦe, hΦ₁⟩ :=
    he.exists_hasHamiltonian_extension hσ hdim hl.le hlR hj₁
      (hψ₂.isSymplecticBallEmbedding.mono (min_le_right r₁ r₂)) he₀ he₁
  set f : unitInterval × StdSpace (Fin (n + 1)) → M := fun p ↦ Φ (p.1, ψ₁ p.2)
  have hf : IsSymplecticBallFamily σ (min r₁ r₂) f := by
    obtain ⟨U, hU, hrU, hψU⟩ := hj₁.exists_contMDiffOn
    exact (isSymplecticBallFamily_def _ _ _).2
      ⟨⟨U, hU, hrU, Φ.contMDiff.comp_contMDiffOn
        (contMDiffOn_fst.prodMk (hψU.comp contMDiffOn_snd fun p hp ↦ hp.2))⟩,
        fun t ↦ hj₁.diffeotopy_comp
          ((Diffeotopy.isCompactlySupportedHamiltonian_iff.1 hΦ).1 t)⟩
  have hf0 (z : StdSpace (Fin (n + 1))) : f (0, z) = ψ₁ z := Φ.apply_zero _
  have hf1 (z : StdSpace (Fin (n + 1))) (hz : z ∈ closedBall 0 ρ) : f (1, z) = ψ₂ z :=
    (Φ.final_apply _).symm.trans (hΦ₁ z hz)
  -- Step 2: normalize `f`. Its ends agree near `0`, where `ψ₁ = ψ₀ = ψ₂`.
  have ha : 0 < min ρ (min ε₁ ε₂) := lt_min (hl.trans hlρ) (lt_min hψ₁.width_pos hψ₂.width_pos)
  have hfend : (fun z ↦ f (1, z)) =ᶠ[𝓝 0] fun z ↦ f (0, z) := by
    filter_upwards [closedBall_mem_nhds (0 : StdSpace (Fin (n + 1))) ha] with z hz
    rw [mem_closedBall_zero_iff] at hz
    have h₁ : ‖z‖ ≤ ε₁ := hz.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h₂ : ‖z‖ ≤ ε₂ := hz.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hf0, hf1 z (mem_closedBall_zero_iff.2 (hz.trans (min_le_left _ _))),
      hψ₂.eqOn (mem_closedBall_zero_iff.2 h₂), hψ₁.eqOn (mem_closedBall_zero_iff.2 h₁)]
  obtain ⟨χ, hχ, hχe, hχimg, hχ0, hχ1, ρ₀, hρ₀, hχρ₀⟩ := exists_family_comp_eqOn hdim
    (hl.trans hlρ) (hf.mono hρR.le) (fun t ↦ (hΦe t 0 (mem_closedBall_self hl.le)).trans (hep t))
    hfend
  set g : unitInterval × StdSpace (Fin (n + 1)) → M := fun p ↦ f (p.1, χ p) with hg_def
  have hg : IsSymplecticBallFamily σ ρ g := hf.comp_of_mapsTo hρR.le hχ hχe fun t z hz ↦
    hχimg t ▸ mem_image_of_mem _ hz
  refine ⟨ρ, hlρ, g, hg, fun z ↦ ?_, fun z hz ↦ ?_, ρ₀, hρ₀,
    fun t z hz ↦ (hχρ₀ t hz).trans (hf0 z)⟩
  · simp only [hg_def, hχ0, hf0]
  · simp only [hg_def, hχ1, hf1 z hz]

/-- **Based families of ball embeddings give isotopic blowup forms.** Let `M` be Hausdorff and
σ-compact, `σ` symplectic, and `ψ₁`, `ψ₂` normalized ball embeddings, for the same normalization
at `p₀`, with the same weight `l` and widths `ε₁`, `ε₂`. Suppose `IsSymplecticBallFamily σ l e`,
with `e (0, ·) = ψ₁` and `e (1, ·) = ψ₂` on `B(l)`, and `e (t, 0) = p₀` for every `t`. Then
there is a diffeotopy `Φ` of the blowup that fixes, at all times, every point off a compact set,
and whose final map pulls `ω̃_{ψ₂,l,ε₂}` back to `ω̃_{ψ₁,l,ε₁}`.

The other results of the milestone are in this file: `exists_path_normalizedBlowupForm` (a path
of symplectic forms between the forms of any two normalized ball embeddings);
`deRhamHom_normalizedBlowupForm_eq_of_weight_eq` with `deRhamHom_normalizedBlowupForm_eq_iff`
for `1 ≤ n` and `deRhamHom_normalizedBlowupForm_eq_iff_of_compactSpace` for `n = 0` and compact
`M` (equal classes exactly for equal weights); `exists_diffeomorph_of_family` (a family whose
centre may move gives diffeomorphic forms); and `exists_diffeotopy_of_simplyConnected` (on a
simply connected `M`, such a family gives isotopic forms).

Milestone: *Uniqueness of the symplectic blowup*. -/
theorem exists_diffeotopy_of_based_family [SigmaCompactSpace M] {l : ℝ}
    (hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l ε₁) (hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l ε₂)
    (hσ : σ.IsSymplectic) {e : unitInterval × StdSpace (Fin (n + 1)) → M}
    (he : IsSymplecticBallFamily σ l e) (he₀ : ∀ z ∈ closedBall 0 l, e (0, z) = ψ₁ z)
    (he₁ : ∀ z ∈ closedBall 0 l, e (1, z) = ψ₂ z) (hep : ∀ t, e (t, 0) = p₀) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ (Blowup hN.blowupChart),
      (∃ K : Set (Blowup hN.blowupChart), IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      SmoothForm.mpullback Φ.final Φ.final.contMDiff hψ₂.normalizedBlowupForm =
        hψ₁.normalizedBlowupForm := by
  have hl := hψ₁.weight_pos
  -- Steps 1 and 2: a based family `g` of a radius `ρ > l` between `ψ₁` and `ψ₂`, which is `ψ₁`
  -- near `0`.
  obtain ⟨ρ, hlρ, g, hg, hg0, hg1, ρ₀, hρ₀, hgρ₀⟩ :=
    exists_family_eqOn_of_based_family hψ₁ hψ₂ hσ he he₀ he₁ hep
  -- Each slice of `g` is a normalized ball embedding of weight `l` and a small width `ε'`. The
  -- width is written as the constant family `fun _ ↦ ε'` at `t`, the form that
  -- `exists_diffeotopy_normalizedBlowupForm_of_family` takes.
  set ε' := min (min ρ₀ ε₁) (min ε₂ (ρ - l)) / 2 with hε'_def
  have hε' : 0 < ε' := half_pos (lt_min (lt_min hρ₀ hψ₁.width_pos)
    (lt_min hψ₂.width_pos (sub_pos.2 hlρ)))
  have hε'ρ₀ : ε' ≤ ρ₀ := by
    linarith [hε'_def, min_le_left (min ρ₀ ε₁) (min ε₂ (ρ - l)), min_le_left ρ₀ ε₁]
  have hε'₁ : ε' ≤ ε₁ := by
    linarith [hε'_def, min_le_left (min ρ₀ ε₁) (min ε₂ (ρ - l)), min_le_right ρ₀ ε₁]
  have hε'₂ : ε' ≤ ε₂ := by
    linarith [hε'_def, min_le_right (min ρ₀ ε₁) (min ε₂ (ρ - l)), min_le_left ε₂ (ρ - l)]
  have hε'ρ : l + ε' < ρ := by
    linarith [hε'_def, min_le_right (min ρ₀ ε₁) (min ε₂ (ρ - l)), min_le_right ε₂ (ρ - l)]
  have hgN (t : unitInterval) : IsNormalizedBallEmbedding hN (fun z ↦ g (t, z)) ρ l
      ((fun _ ↦ ε') t) :=
    isNormalizedBallEmbedding_def.2 ⟨hg.isSymplecticBallEmbedding t, hl, hε',
      hε'₁.trans_lt hψ₁.width_lt_one, hε'ρ, hε'₁.trans_lt hψ₁.width_lt, fun z hz ↦
        (hgρ₀ t z (closedBall_subset_closedBall hε'ρ₀ hz)).trans
          (hψ₁.eqOn (closedBall_subset_closedBall hε'₁ hz))⟩
  -- Step 3: Moser's argument along the forms of the slices of `g`.
  obtain ⟨Ψ, ⟨KΨ, hKΨ, hΨK⟩, hΨ₁⟩ :=
    exists_diffeotopy_normalizedBlowupForm_of_family hgN hg contMDiff_const hσ
  -- The ends of `g` are `ψ₁` and `ψ₂` near `B(l + ε')`, so their forms are those of `ψ₁` and `ψ₂`
  -- at width `ε'`.
  have hψ₁' := hψ₁.of_width_le hl hε' hε'₁ (by linarith [hψ₁.weight_add_width_lt])
  have hψ₂' := hψ₂.of_width_le hl hε' hε'₂ (by linarith [hψ₂.weight_add_width_lt])
  have hω₀ : (hgN 0).normalizedBlowupForm = hψ₁'.normalizedBlowupForm :=
    (hgN 0).normalizedBlowupForm_eq_of_eqOn hψ₁' (fun z _ ↦ hg0 z) hε'ρ _
  have hω₁ : (hgN 1).normalizedBlowupForm = hψ₂'.normalizedBlowupForm :=
    (hgN 1).normalizedBlowupForm_eq_of_eqOn hψ₂' (fun z hz ↦ hg1 z (ball_subset_closedBall hz))
      hε'ρ _
  rw [hω₀, hω₁] at hΨ₁
  -- Changing the widths back to `ε₁` and `ε₂`.
  obtain ⟨Φ₁, ⟨K₁, hK₁, hΦ₁K⟩, hΦ₁ω⟩ :=
    hψ₁.exists_diffeotopy_normalizedBlowupForm_of_width_le hσ hε' hε'₁
  obtain ⟨Φ₂, ⟨K₂, hK₂, hΦ₂K⟩, hΦ₂ω⟩ :=
    hψ₂.exists_diffeotopy_normalizedBlowupForm_of_width_le hσ hε' hε'₂
  refine ⟨Φ₁.trans (Ψ.trans Φ₂.symm), ⟨K₁ ∪ (KΨ ∪ K₂), hK₁.union (hKΨ.union hK₂),
    fun t x hx ↦ ?_⟩, ?_⟩
  · simp only [mem_union, not_or] at hx
    simp only [Diffeotopy.trans_apply, hΦ₁K t x hx.1, hΨK t x hx.2.1,
      Φ₂.symm_apply_eq_self_iff.2 (hΦ₂K t x hx.2.2)]
  · rw [Diffeotopy.final_trans, Diffeotopy.final_trans, Diffeotopy.final_symm,
      SmoothForm.mpullback_trans, SmoothForm.mpullback_trans,
      SmoothForm.mpullback_symm_eq_of_mpullback_eq hΦ₂ω, hΨ₁, hΦ₁ω]

/-- **A symplectomorphism carrying one ball embedding to the other gives diffeomorphic blowup
forms.** Let `ψ₁`, `ψ₂` be normalized ball embeddings, for the same normalization at `p₀`, with the
same weight `l` and widths `ε₁`, `ε₂`, and let `σ` be symplectic. If a diffeomorphism `Φ` of `M`
with `Φ^* σ = σ` satisfies `Φ ∘ ψ₁ = ψ₂` on a ball `B(ρ)` with `l < ρ`, then there is a
diffeomorphism `φ` of the blowup that pulls `ω̃_{ψ₂,l,ε₂}` back to `ω̃_{ψ₁,l,ε₁}`. -/
theorem exists_diffeomorph_of_comp_eqOn {l ρ : ℝ}
    (hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l ε₁) (hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l ε₂)
    (hσ : σ.IsSymplectic) (Φ : M ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), 𝓘(ℝ, Fin (n + 1) → ℂ)⟯ M)
    (hΦσ : SmoothForm.mpullback Φ Φ.contMDiff σ = σ) (hlρ : l < ρ)
    (hΦψ : EqOn (Φ ∘ ψ₁) ψ₂ (ball 0 ρ)) :
    ∃ φ : Blowup hN.blowupChart ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), 𝓘(ℝ, Fin (n + 1) → ℂ)⟯
        Blowup hN.blowupChart,
      SmoothForm.mpullback φ φ.contMDiff hψ₂.normalizedBlowupForm = hψ₁.normalizedBlowupForm := by
  have hl := hψ₁.weight_pos
  -- At a width `ε' < ρ - l`, both embeddings stay normalized, and the lift of `Φ` to the blowup
  -- relates their forms.
  set ε' := min (ρ - l) (min ε₁ ε₂) / 2 with hε'_def
  have hε' : 0 < ε' := half_pos (lt_min (sub_pos.2 hlρ) (lt_min hψ₁.width_pos hψ₂.width_pos))
  have hε'ρ : l + ε' < ρ := by linarith [min_le_left (ρ - l) (min ε₁ ε₂)]
  have hε'₁ : ε' ≤ ε₁ := by
    linarith [min_le_right (ρ - l) (min ε₁ ε₂), min_le_left ε₁ ε₂, hψ₁.width_pos]
  have hε'₂ : ε' ≤ ε₂ := by
    linarith [min_le_right (ρ - l) (min ε₁ ε₂), min_le_right ε₁ ε₂, hψ₂.width_pos]
  have hψ₁' := hψ₁.of_width_le hl hε' hε'₁ (by linarith [hψ₁.weight_add_width_lt])
  have hψ₂' := hψ₂.of_width_le hl hε' hε'₂ (by linarith [hψ₂.weight_add_width_lt])
  have hfix := hψ₁'.eventually_apply_eq_self hψ₂' (hl.trans hlρ) hΦψ
  have hL := mpullback_liftDiffeomorph_normalizedBlowupForm Φ hfix hΦσ hψ₁' hψ₂' hε'ρ hΦψ
    (blowupProfile l ε')
  -- Changing the widths back to `ε₁` and `ε₂`.
  obtain ⟨Φ₁, -, hΦ₁ω⟩ := hψ₁.exists_diffeotopy_normalizedBlowupForm_of_width_le hσ hε' hε'₁
  obtain ⟨Φ₂, -, hΦ₂ω⟩ := hψ₂.exists_diffeotopy_normalizedBlowupForm_of_width_le hσ hε' hε'₂
  refine ⟨Φ₁.final.trans ((Blowup.liftDiffeomorph hN.blowupChart Φ hfix).trans
    Φ₂.final.symm), ?_⟩
  rw [SmoothForm.mpullback_trans, SmoothForm.mpullback_trans,
    SmoothForm.mpullback_symm_eq_of_mpullback_eq hΦ₂ω, hL, hΦ₁ω]

/-- **Families of ball embeddings that move the centre give diffeomorphic blowup forms.** Let `M`
be Hausdorff and σ-compact, `σ` symplectic, and `ψ₁`, `ψ₂` normalized ball embeddings, for the
same normalization at `p₀`, with the same weight `l` and widths `ε₁`, `ε₂`. Suppose
`IsSymplecticBallFamily σ l e`, with `e (0, ·) = ψ₁` and `e (1, ·) = ψ₂` on `B(l)`. The centre
`e (t, 0)` may leave `p₀` for `0 < t < 1`; it is `p₀` at both ends, since `ψ₁` and `ψ₂` equal `ψ₀`
near `0`. Then there is a diffeomorphism `φ` of the blowup that pulls `ω̃_{ψ₂,l,ε₂}` back to
`ω̃_{ψ₁,l,ε₁}`. -/
theorem exists_diffeomorph_of_family [SigmaCompactSpace M] {l : ℝ}
    (hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l ε₁) (hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l ε₂)
    (hσ : σ.IsSymplectic) {e : unitInterval × StdSpace (Fin (n + 1)) → M}
    (he : IsSymplecticBallFamily σ l e) (he₀ : ∀ z ∈ closedBall 0 l, e (0, z) = ψ₁ z)
    (he₁ : ∀ z ∈ closedBall 0 l, e (1, z) = ψ₂ z) :
    ∃ φ : Blowup hN.blowupChart ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), 𝓘(ℝ, Fin (n + 1) → ℂ)⟯
        Blowup hN.blowupChart,
      SmoothForm.mpullback φ φ.contMDiff hψ₂.normalizedBlowupForm = hψ₁.normalizedBlowupForm := by
  have hdim : finrank ℝ (Fin (n + 1) → ℂ) = 2 * (n + 1) := by
    rw [Complex.finrank_real_pi, Fintype.card_fin]
  have hl := hψ₁.weight_pos
  have hlR : l < min r₁ r₂ := lt_min (by linarith [hψ₁.weight_add_width_lt, hψ₁.width_pos])
    (by linarith [hψ₂.weight_add_width_lt, hψ₂.width_pos])
  -- A Hamiltonian diffeotopy `Φ` extends `e`; its final map is symplectic and takes `ψ₁` to `ψ₂`
  -- on a ball `B(ρ)` with `l < ρ`.
  obtain ⟨ρ, hlρ, -, Φ, -, -, -, hΦ, -, -, -, -, hΦ₁⟩ :=
    he.exists_hasHamiltonian_extension hσ hdim hl.le hlR
      (hψ₁.isSymplecticBallEmbedding.mono (min_le_left r₁ r₂))
      (hψ₂.isSymplecticBallEmbedding.mono (min_le_right r₁ r₂)) he₀ he₁
  have hΦσ : SmoothForm.mpullback Φ.final Φ.final.contMDiff σ = σ :=
    SmoothForm.mem_diffeomorphStabilizer.1 (SmoothForm.final_mem_diffeomorphStabilizer
      (Diffeotopy.isCompactlySupportedHamiltonian_iff.1 hΦ).1)
  exact exists_diffeomorph_of_comp_eqOn hψ₁ hψ₂ hσ Φ.final hΦσ hlρ
    fun z hz ↦ hΦ₁ z (ball_subset_closedBall hz)

/-- **On a simply connected manifold, families of ball embeddings give isotopic blowup forms.**
Let `M` be Hausdorff, σ-compact and simply connected, `σ` symplectic, and `ψ₁`, `ψ₂` normalized
ball embeddings, for the same normalization at `p₀`, with the same weight `l` and widths `ε₁`,
`ε₂`. Suppose `IsSymplecticBallFamily σ l e`, with `e (0, ·) = ψ₁` and `e (1, ·) = ψ₂` on `B(l)`;
the centre `e (t, 0)` may leave `p₀`. Then there is a diffeotopy `Φ` of the blowup that fixes, at
all times, every point off a compact set, and whose final map pulls `ω̃_{ψ₂,l,ε₂}` back to
`ω̃_{ψ₁,l,ε₁}`. -/
theorem exists_diffeotopy_of_simplyConnected [SigmaCompactSpace M] [SimplyConnectedSpace M]
    {l : ℝ} (hψ₁ : IsNormalizedBallEmbedding hN ψ₁ r₁ l ε₁)
    (hψ₂ : IsNormalizedBallEmbedding hN ψ₂ r₂ l ε₂) (hσ : σ.IsSymplectic)
    {e : unitInterval × StdSpace (Fin (n + 1)) → M} (he : IsSymplecticBallFamily σ l e)
    (he₀ : ∀ z ∈ closedBall 0 l, e (0, z) = ψ₁ z) (he₁ : ∀ z ∈ closedBall 0 l, e (1, z) = ψ₂ z) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ (Blowup hN.blowupChart),
      (∃ K : Set (Blowup hN.blowupChart), IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      SmoothForm.mpullback Φ.final Φ.final.contMDiff hψ₂.normalizedBlowupForm =
        hψ₁.normalizedBlowupForm := by
  have hdim : finrank ℝ (Fin (n + 1) → ℂ) = 2 * (n + 1) := by
    rw [Complex.finrank_real_pi, Fintype.card_fin]
  have hl := hψ₁.weight_pos
  have h0 : (0 : StdSpace (Fin (n + 1))) ∈ closedBall 0 l := mem_closedBall_self hl.le
  obtain ⟨e', he', he'₀, he'₁, he'p⟩ := exists_based_family_of_family hσ hdim hl he
    ((he₀ 0 h0).trans hψ₁.map_zero) ((he₁ 0 h0).trans hψ₂.map_zero)
  exact exists_diffeotopy_of_based_family hψ₁ hψ₂ hσ he' (fun z hz ↦ (he'₀ z).trans (he₀ z hz))
    (fun z hz ↦ (he'₁ z).trans (he₁ z hz)) he'p

end IsNormalizedBallEmbedding

end SymplecticGeometry

end
