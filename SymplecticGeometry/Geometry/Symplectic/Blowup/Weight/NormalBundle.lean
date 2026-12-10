/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Blowup.Weight.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal
public import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Blowup.ZeroSection
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Symplectic.Lagrangian.LocalDiffeomorph

/-!
# The normal bundle of the divisor of the blowup of weight `l`, through the model chart

Let `WeightBlowup hψ hl hε` be the blowup of weight `l` of `Blowup/Weight/Basic.lean`, with its
divisor `divisor hψ hl hε : ℙ ℂ E → M̃_ψ` and its model chart `modelChart hψ hl hε`. That file
defines, for each line `q`, the isomorphism `normalSpaceModelChartEquiv hψ hl hε hn q` from the
normal space of the divisor at `q` onto the normal space of the zero section
`zeroSectionRealEmbedding n` at `q`, induced by the model chart, which carries the divisor to the
zero section (`modelChart_comp_divisor`).

These isomorphisms are what the blowdown of a divisor (`Blowup/Blowdown.lean`) asks for:

* they are smooth on total spaces, in the charts of Tau Ceti's
  `TauCeti.SmoothEmbedding.normalSpaceFiberBundle`
  (`contMDiff_normalSpaceModelChartEquiv`), by
  `TauCeti.SmoothEmbedding.contMDiff_normalBundleMap_of_contMDiffAt`, since the model chart is
  smooth on its source;
* they carry the normal symplectic form of the divisor for `form hψ hl hε` to that of the zero
  section for `blowupForm n l` (`symplecticNormalForm_normalSpaceModelChartEquiv`), by the
  library's `TauCeti.SmoothEmbedding.symplecticNormalForm_normalSpaceEquivOfComp`, since the
  model chart is symplectic on its source (`isSymplecticMapOn_modelChart`).

`exists_normalSpaceEquiv_divisor` collects these in the form of the hypotheses `Φ`, `hΦ` and
`hΦσ` of `SymplecticGeometry.exists_blowdown`, for symplectic `σ`, `0 < l` and `0 < ε`; the
hypothesis `hf` there is `mpullback_divisor_form`.

## Main results

* `SymplecticGeometry.WeightBlowup.contMDiff_normalSpaceModelChartEquiv`.
* `SymplecticGeometry.WeightBlowup.symplecticNormalForm_normalSpaceModelChartEquiv`.
* `SymplecticGeometry.WeightBlowup.exists_normalSpaceEquiv_divisor`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1.
-/

public section

noncomputable section

open Set Bundle TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace WeightBlowup

open BlowupModel

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (n + 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) M} {ψ : StdSpace (Fin (n + 1)) → M} {l ε : ℝ}
  (hψ : IsSymplecticBallEmbedding σ (√(l ^ 2 + ε ^ 2)) ψ) (hl : 0 ≤ l) (hε : 0 < ε)

variable (hn : (∞ : ℕ∞ω) ≠ 0)

/-- **The isomorphisms induced by the model chart are smooth.** The isomorphisms
`normalSpaceModelChartEquiv hψ hl hε hn q` form a smooth map from the total space of the normal
bundle of the divisor to that of the zero section of the model, in the charts of Tau Ceti's
`SmoothEmbedding.normalSpaceFiberBundle`, for model fibres `P₀` and `P₁` of dimension two. -/
theorem contMDiff_normalSpaceModelChartEquiv {P₀ P₁ : Type*}
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [FiniteDimensional ℝ P₁]
    (hP₀ : Module.finrank ℝ P₀ =
      Module.finrank ℝ (Fin (n + 1) → ℂ) - Module.finrank ℝ (Fin n → ℂ))
    (hP₁ : Module.finrank ℝ P₁ =
      Module.finrank ℝ (Fin (n + 1) → ℂ) - Module.finrank ℝ (Fin n → ℂ)) :
    letI := (divisor hψ hl hε).normalSpaceFiberBundle hn hP₀
    letI := (zeroSectionRealEmbedding n).normalSpaceFiberBundle hn hP₁
    ContMDiff (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, P₀)) (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, P₁)) ∞
      (fun p : TotalSpace P₀ (fun q ↦ (divisor hψ hl hε).isImmersion.NormalSpace q hn) ↦
        (⟨p.proj, normalSpaceModelChartEquiv hψ hl hε hn p.proj p.snd⟩ :
          TotalSpace P₁ (fun q ↦ (zeroSectionRealEmbedding n).isImmersion.NormalSpace q hn))) := by
  convert (divisor hψ hl hε).contMDiff_normalBundleMap_of_contMDiffAt (P := P₀) (P' := P₁)
    (r := ∞) (zeroSectionRealEmbedding n) hn hn le_rfl le_rfl hP₀ hP₁
    (fun q ↦ (modelChart hψ hl hε).contMDiffAt (divisor_mem_modelChart_source hψ hl hε q).1)
    (modelChart_comp_divisor hψ hl hε) using 1
  funext p
  rw [SmoothEmbedding.normalBundleMap_apply, normalSpaceModelChartEquiv_apply]

/-- **The isomorphisms induced by the model chart are symplectic.** For nondegenerate forms
`form hψ hl hε` and `blowupForm n l` along whose divisors the tangent spaces are symplectic,
`normalSpaceModelChartEquiv hψ hl hε hn q` carries the normal symplectic form of the divisor of
the blowup at `q` to that of the zero section of the model at `q`. -/
theorem symplecticNormalForm_normalSpaceModelChartEquiv {hω : (form hψ hl hε).IsNondegenerate}
    {hτ : (blowupForm n l).IsNondegenerate}
    (hf : hω.HasSymplecticTangentImages 𝓘(ℝ, Fin n → ℂ) (divisor hψ hl hε))
    (hg : hτ.HasSymplecticTangentImages 𝓘(ℝ, Fin n → ℂ) (zeroSectionRealEmbedding n))
    (q : ℙ ℂ (Fin (n + 1) → ℂ)) (v w : (divisor hψ hl hε).isImmersion.NormalSpace q hn) :
    (zeroSectionRealEmbedding n).symplecticNormalForm hg q hn
        (normalSpaceModelChartEquiv hψ hl hε hn q v)
        (normalSpaceModelChartEquiv hψ hl hε hn q w) =
      (divisor hψ hl hε).symplecticNormalForm hf q hn v w := by
  rw [normalSpaceModelChartEquiv_def]
  exact SmoothEmbedding.symplecticNormalForm_normalSpaceEquivOfComp _ _ hf hg hn hn _ q _
    (SmoothTwoForm.isSymplecticMapOn_iff.1 (isSymplecticMapOn_modelChart hψ hl hε) _
      (divisor_mem_modelChart_source hψ hl hε q).1) v w


end WeightBlowup

open BlowupModel WeightBlowup in
/-- **The divisor of the blowup of weight `l` can be blown down.** For symplectic `σ`, `0 < l`
and `0 < ε`, the divisor of the blowup `WeightBlowup hψ hl.le hε`, which carries `l² ω_FS`
(`mpullback_divisor_form`), has a family of isomorphisms of its normal spaces with those of the
zero section of the model that is smooth on total spaces and preserves the positivity of the
normal symplectic forms of `form hψ hl.le hε` and of `blowupForm n l`. These are the hypotheses
`Φ`, `hΦ` and `hΦσ` of the blowdown `exists_blowdown`; the isomorphisms are
`normalSpaceModelChartEquiv`, which even carry one normal symplectic form to the other
(`symplecticNormalForm_normalSpaceModelChartEquiv`). -/
theorem WeightBlowup.exists_normalSpaceEquiv_divisor {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin (n + 1) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) M} {ψ : StdSpace (Fin (n + 1)) → M} {l ε : ℝ}
    (hσ : σ.IsSymplectic) (hψ : IsSymplecticBallEmbedding σ (√(l ^ 2 + ε ^ 2)) ψ) (hl : 0 < l)
    (hε : 0 < ε) (hn : (∞ : ℕ∞ω) ≠ 0) {P₀ P₁ : Type*}
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [FiniteDimensional ℝ P₁]
    (hP₀ : Module.finrank ℝ P₀ =
      Module.finrank ℝ (Fin (n + 1) → ℂ) - Module.finrank ℝ (Fin n → ℂ))
    (hP₁ : Module.finrank ℝ P₁ =
      Module.finrank ℝ (Fin (n + 1) → ℂ) - Module.finrank ℝ (Fin n → ℂ)) :
    letI := (divisor hψ hl.le hε).normalSpaceFiberBundle hn hP₀
    letI := (zeroSectionRealEmbedding n).normalSpaceFiberBundle hn hP₁
    ∃ Φ : ∀ q, (divisor hψ hl.le hε).isImmersion.NormalSpace q hn ≃L[ℝ]
        (zeroSectionRealEmbedding n).isImmersion.NormalSpace q hn,
        ContMDiff (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, P₀)) (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, P₁)) ∞
          (fun p : TotalSpace P₀ (fun q ↦ (divisor hψ hl.le hε).isImmersion.NormalSpace q hn) ↦
            (⟨p.proj, Φ p.proj p.snd⟩ :
              TotalSpace P₁ (fun q ↦ (zeroSectionRealEmbedding n).isImmersion.NormalSpace q hn))) ∧
      ∀ q v w,
        0 < (divisor hψ hl.le hε).symplecticNormalForm
          (hasSymplecticTangentImages_of_mpullback_eq_smul_fubiniStudyForm
            (isSymplectic_form hψ hl.le hε hσ hl.ne').isNondegenerate
            (divisor hψ hl.le hε).contMDiff (pow_ne_zero 2 hl.ne')
            (mpullback_divisor_form hψ hl.le hε)) q hn v w →
        0 < (zeroSectionRealEmbedding n).symplecticNormalForm
          (hasSymplecticTangentImages_zeroSectionRealEmbedding hl.ne') q hn (Φ q v) (Φ q w) :=
  ⟨normalSpaceModelChartEquiv hψ hl.le hε hn,
    contMDiff_normalSpaceModelChartEquiv hψ hl.le hε hn hP₀ hP₁, fun q v w hvw ↦ by
      rwa [symplecticNormalForm_normalSpaceModelChartEquiv]⟩

end SymplecticGeometry

end
