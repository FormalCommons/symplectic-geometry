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
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Bundle

/-!
# The normal bundle of the divisor of the blowup of weight `l`, through the model chart

Let `WeightBlowup hψ hl hε` be the blowup of weight `l` of `Blowup/Weight/Basic.lean`, with its
divisor `divisor hψ hl hε : ℙ ℂ E → M̃_ψ` and its model chart `modelChart hψ hl hε`, the
inverse of `inr`, a partial diffeomorphism onto the neighbourhood `openNbhd n ε` of the
exceptional divisor of the model blowup `BlowupModel n`. The model chart carries the divisor to
the zero section of the model (`modelChart_comp_divisor`), and its differential is invertible
along the divisor. So, for each line `q`, it induces an isomorphism
`normalSpaceModelChartEquiv hψ hl hε hn q` from the normal space of the divisor at `q` onto the
normal space of the zero section `zeroSectionRealEmbedding n` at `q`: Tau Ceti's
`TauCeti.SmoothEmbedding.normalSpaceEquivOfComp` for this square.

These isomorphisms are what the blowdown of a divisor (`Blowup/Blowdown.lean`) asks for:

* they are smooth on total spaces, in the charts of Tau Ceti's
  `TauCeti.SmoothEmbedding.normalSpaceFiberBundle`
  (`contMDiff_normalSpaceModelChartEquiv`), by
  `TauCeti.SmoothEmbedding.contMDiff_normalBundleMap_of_contMDiffAt`, since the model chart is
  smooth on its source;
* they carry the normal symplectic form of the divisor for `form hψ hl hε` to that of the zero
  section for `blowupForm n l` (`symplecticNormalForm_normalSpaceModelChartEquiv`), by Tau Ceti's
  naturality `TauCeti.SmoothEmbedding.symplecticNormalForm_normalMap`, since the model chart is
  symplectic on its source (`isSymplecticMapOn_modelChart`).

`exists_normalSpaceEquiv_divisor` collects these in the form of the hypotheses `Φ`, `hΦ` and
`hΦσ` of `SymplecticGeometry.exists_blowdown`, for symplectic `σ`, `0 < l` and `0 < ε`; the
hypothesis `hf` there is `mpullback_divisor_form`.

The isomorphism `normalSpaceDivisorEquiv` of `Blowup/Weight/Basic.lean`, onto the tautological
line, is `normalSpaceModelChartEquiv` followed by the model's
`BlowupModel.normalSpaceZeroSectionRealEquiv` (`normalSpaceDivisorEquiv_eq_trans`).

## Main definitions

* `SymplecticGeometry.WeightBlowup.normalSpaceModelChartEquiv hψ hl hε hn q`: the isomorphism of
  normal spaces at `q` induced by the model chart.

## Main results

* `SymplecticGeometry.WeightBlowup.modelChart_comp_divisor`: the model chart composed with the
  divisor is the zero section of the model.
* `SymplecticGeometry.WeightBlowup.normalSpaceModelChartEquiv_normalClass`: the isomorphism sends
  the normal class of a tangent vector `w` to the normal class of the image of `w` under the
  differential of the model chart.
* `SymplecticGeometry.WeightBlowup.mfderiv_modelChart_mfderiv_inr`: the differential of the
  model chart undoes that of `inr`.
* `SymplecticGeometry.WeightBlowup.normalSpaceDivisorEquiv_eq_trans`.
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

/-- The model chart carries the divisor to the zero section of the model. -/
theorem modelChart_comp_divisor :
    modelChart hψ hl hε ∘ divisor hψ hl hε = zeroSectionRealEmbedding n := by
  funext q
  rw [Function.comp_apply, (divisor_mem_modelChart_source hψ hl hε q).2,
    coe_zeroSectionRealEmbedding]

variable (hn : (∞ : ℕ∞ω) ≠ 0)

/-- **The normal bundle of the divisor is that of the model's zero section.** The real-linear
isomorphism from the normal space of the divisor at `q` onto the normal space of the zero section
of the model at `q`, induced by the differential of the model chart, which carries the divisor to
the zero section (`modelChart_comp_divisor`). -/
def normalSpaceModelChartEquiv (q : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (divisor hψ hl hε).isImmersion.NormalSpace q hn ≃L[ℝ]
      (zeroSectionRealEmbedding n).isImmersion.NormalSpace q hn :=
  (divisor hψ hl hε).normalSpaceEquivOfComp (zeroSectionRealEmbedding n) hn hn
    (modelChart_comp_divisor hψ hl hε) q
    ((modelChart hψ hl hε).isInvertible_mfderiv hn (divisor_mem_modelChart_source hψ hl hε q).1)

/-- `normalSpaceModelChartEquiv` is the normal map of the square
`modelChart ∘ divisor = zeroSectionRealEmbedding n`. -/
theorem normalSpaceModelChartEquiv_apply (q : ℙ ℂ (Fin (n + 1) → ℂ))
    (x : (divisor hψ hl hε).isImmersion.NormalSpace q hn) :
    normalSpaceModelChartEquiv hψ hl hε hn q x =
      (divisor hψ hl hε).normalMap (zeroSectionRealEmbedding n) (u := fun x ↦ x) hn hn
        (.of_eq (modelChart_comp_divisor hψ hl hε)) x :=
  SmoothEmbedding.normalSpaceEquivOfComp_apply _ _ _ _ _ _ x

/-- `normalSpaceModelChartEquiv` sends the normal class of a tangent vector `w` of the blowup at
the point `divisor q` to the normal class of the image of `w` under the differential of the model
chart. -/
@[simp]
theorem normalSpaceModelChartEquiv_normalClass (q : ℙ ℂ (Fin (n + 1) → ℂ))
    (w : TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) (divisor hψ hl hε q)) :
    normalSpaceModelChartEquiv hψ hl hε hn q ((divisor hψ hl hε).isImmersion.normalClass q hn w) =
      (zeroSectionRealEmbedding n).isImmersion.normalClass q hn
        (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (modelChart hψ hl hε)
          (divisor hψ hl hε q) w) := by
  rw [normalSpaceModelChartEquiv_apply, SmoothEmbedding.normalMap_normalClass,
    tangentSpaceCast_apply]


/-- The differential of the model chart at `inr p` undoes that of `inr` at `p`: the model chart
is the inverse of `inr` on its range. -/
theorem mfderiv_modelChart_mfderiv_inr (p : openNbhdOpens n ε)
    (w : TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) p) :
    mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (modelChart hψ hl hε)
        (GluedAlong.inr (gluingDiffeomorphSymm hψ hl hε).toHomeomorph p)
        (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ)
          (GluedAlong.inr (gluingDiffeomorphSymm hψ hl hε).toHomeomorph) p w) = w := by
  have hvr : modelChart hψ hl hε ∘ GluedAlong.inr (gluingDiffeomorphSymm hψ hl hε).toHomeomorph =
      Subtype.val :=
    funext (modelChart_inr hψ hl hε)
  have hsrc : GluedAlong.inr (gluingDiffeomorphSymm hψ hl hε).toHomeomorph p ∈
      (modelChart hψ hl hε).source := by
    rw [modelChart_source]
    exact mem_range_self p
  rw [← mfderiv_comp_apply p (((modelChart hψ hl hε).contMDiffAt hsrc).mdifferentiableAt
      (by simp)) ((GluedAlong.isLocalDiffeomorph_inr _ (n := ∞)).mdifferentiable (by simp) p), hvr,
    Manifold.mfderiv_subtype_val_apply]

/-- The isomorphism `normalSpaceDivisorEquiv` of the normal space of the divisor with the line
`q` is `normalSpaceModelChartEquiv` followed by the isomorphism
`normalSpaceZeroSectionRealEquiv` of the model. -/
theorem normalSpaceDivisorEquiv_eq_trans (q : ℙ ℂ (Fin (n + 1) → ℂ)) :
    normalSpaceDivisorEquiv hψ hl hε hn q =
      (normalSpaceModelChartEquiv hψ hl hε hn q).trans
        (normalSpaceZeroSectionRealEquiv n hn q) := by
  refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
  let x₀ : openNbhdOpens n ε :=
    ⟨zeroSection q, mem_openNbhdOpens_iff.2 (zeroSection_mem_openNbhd hε q)⟩
  obtain ⟨w, rfl⟩ := (divisor hψ hl hε).isImmersion.normalClass_surjective q hn x
  obtain ⟨w, rfl⟩ := ((GluedAlong.isLocalDiffeomorph_inr (gluingDiffeomorphSymm hψ hl hε)
    (n := ∞)).isInvertible_mfderiv hn x₀).bijective.2 w
  rw [ContinuousLinearEquiv.trans_apply]
  refine (normalSpaceDivisorEquiv_normalClass hψ hl hε hn q w).trans (Eq.trans ?_
    ((congrArg (normalSpaceZeroSectionRealEquiv n hn q)
      (normalSpaceModelChartEquiv_normalClass hψ hl hε hn q _)).trans
        (normalSpaceZeroSectionRealEquiv_normalClass q _)).symm)
  -- The divisor at `q` is `inr x₀`, where the model chart undoes the differential of `inr`.
  have key : ∀ z, z = GluedAlong.inr (gluingDiffeomorphSymm hψ hl hε).toHomeomorph x₀ →
      mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (modelChart hψ hl hε) z
          (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ)
            (GluedAlong.inr (gluingDiffeomorphSymm hψ hl hε).toHomeomorph) x₀ w) = w := by
    rintro _ rfl
    exact mfderiv_modelChart_mfderiv_inr hψ hl hε x₀ w
  exact Subtype.ext (congrArg (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) blowdown
    (zeroSection q)) (key _ (divisor_apply hψ hl hε q)).symm)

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
  have hq := (divisor_mem_modelChart_source hψ hl hε q).1
  rw [normalSpaceModelChartEquiv_apply, normalSpaceModelChartEquiv_apply]
  exact (divisor hψ hl hε).symplecticNormalForm_normalMap _ hf hg hn hn _
    (((modelChart hψ hl hε).contMDiffAt hq).mdifferentiableAt (by simp))
    (SmoothTwoForm.isSymplecticMapOn_iff.1 (isSymplecticMapOn_modelChart hψ hl hε) _ hq)
    surjective_mfderiv_id v w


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
