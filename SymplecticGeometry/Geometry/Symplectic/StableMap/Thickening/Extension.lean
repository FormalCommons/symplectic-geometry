/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.NormalizationLift
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Extending forms on a fibre of a chart of stable curves

This file is about extending forms on the normalization of a fibre of a chart of stable curves
`c : CurveChart g n r` to forms on the smooth locus of the chart. Such an extension is built
locally in a fibre chart `σ : B × ℂ → Y` of the family (`NodalCurveFamily.exists_fibreChart`),
in which the lift `CurveChart.normalizationLift c b` of the normalization of the curve over `b`
has a fibre coordinate `ζ z = (σ⁻¹ (normalizationLift c b z)).2` in `ℂ`.

## Main results

* `CurveChart.injective_mfderiv_snd_symm_normalizationLift`: off the flag points, the real
  differential of the fibre coordinate `ζ` is injective.
* `CurveChart.Unfolding.isLocalDiffeomorphAt_snd_symm_normalizationLift`: when the chart has an
  unfolding at `b`, the fibre coordinate `ζ` is a smooth local diffeomorphism off the flag points,
  so it has a smooth local inverse (`IsLocalDiffeomorphAt.localInverse`).

The differential of `ζ` at `z` is the fibre part `Prod.snd ∘ dσ⁻¹` of the inverse of the chart,
which is injective on vertical vectors (`NodalCurveFamily.injective_snd_mfderiv_symm`), after the
vertical differential of the lift, which is injective
(`CurveChart.injective_verticalDeriv`). With an unfolding the lift is smooth
(`CurveChart.Unfolding.contMDiffAt_normalizationLift`), and Tau Ceti's inverse function theorem
`TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv` applies. This is the first step of the
extension of forms on the domain of a stable map to elements of an obstruction space in the proof
of Lemma 9.2.9 of Pardon [Pardon2016].

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 9.2.9.
-/

public section

open Set Topology TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r) {b : c.B}
  {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
    (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.B × ℂ) c.Y ∞}

/-- **The fibre coordinate of the lift of the normalization has injective differential.** Let
`σ` be a partial diffeomorphism from `B × ℂ` to the smooth locus of the chart, over the base. At
a point `z₀` of the normalization of the curve over `b` that is not a flag point, and whose lift
lies in the target of `σ`, the real differential of `z ↦ (σ⁻¹ (normalizationLift c b z)).2` is
injective. -/
theorem injective_mfderiv_snd_symm_normalizationLift
    (hσ : ∀ q ∈ σ.source, c.family.proj (c.family.incl (σ q)) = q.1)
    {z₀ : Σ i, (c.fibre b).X i} (hz₀ : z₀ ∉ flagPointSet (c.fibre b).data)
    (hσz₀ : c.normalizationLift b z₀ ∈ σ.target) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b z)).2) z₀) := by
  set L := c.normalizationLift b
  have hL := (c.normalizationLift_spec b hz₀).2.1
  have hσ' := σ.symm.mdifferentiableAt (by simp) hσz₀
  -- The fibre part of `dσ⁻¹` is injective on the vertical space at `L z₀`.
  have hfib : Function.Injective
      ((ContinuousLinearMap.snd ℝ (CurveChartModel g n r) ℂ ∘L
          mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
            (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm (L z₀)).toLinearMap ∘ₗ
        (c.family.verticalSpace (L z₀)).subtype) := by
    obtain ⟨q, hq, hqz⟩ : ∃ q ∈ σ.source, σ q = L z₀ :=
      ⟨σ.symm (L z₀), σ.map_target hσz₀, σ.right_inv hσz₀⟩
    rw [← hqz]
    exact NodalCurveFamily.injective_snd_mfderiv_symm hσ hq
  -- The differential of `z ↦ (σ⁻¹ (L z)).2` is the fibre part of `dσ⁻¹` after that of `L`.
  have hd (v : TangentSpace 𝓘(ℝ, ℂ) z₀) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (L z)).2) z₀ v =
        (mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm (L z₀)
          (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) L z₀ v)).2 := by
    rw [← mfderiv_comp_apply z₀ hσ' hL]
    exact (hσ'.comp z₀ hL).mfderiv_snd_apply v
  intro v v' h
  refine c.injective_verticalDeriv b hz₀ (hfib ?_)
  -- `ContinuousLinearMap.snd` is composed with a map into the tangent space of `B × ℂ`, which is
  -- `E × ℂ` only by definition, so `ContinuousLinearMap.comp_apply` does not rewrite it.
  change (mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm (L z₀) (c.verticalDeriv b z₀ v)).2 =
    (mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm (L z₀) (c.verticalDeriv b z₀ v')).2
  rwa [c.coe_verticalDeriv_apply b hz₀, c.coe_verticalDeriv_apply b hz₀, ← hd, ← hd]

namespace Unfolding

variable {c}

/-- **The fibre coordinate of the lift of the normalization is a local diffeomorphism.** If the
chart has an unfolding `w` at `b`, and `σ` is a partial diffeomorphism from `B × ℂ` to the smooth
locus of the chart over the base, such as a fibre chart (`NodalCurveFamily.exists_fibreChart`),
then at a point `z₀` of the normalization of the curve over `b` that is not a flag point, and
whose lift lies in the target of `σ`, the map `z ↦ (σ⁻¹ (normalizationLift c b z)).2` is a
smooth local diffeomorphism. -/
theorem isLocalDiffeomorphAt_snd_symm_normalizationLift (w : c.Unfolding b)
    (hσ : ∀ q ∈ σ.source, c.family.proj (c.family.incl (σ q)) = q.1)
    {z₀ : Σ i, (c.fibre b).X i} (hz₀ : z₀ ∉ flagPointSet (c.fibre b).data)
    (hσz₀ : c.normalizationLift b z₀ ∈ σ.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z ↦ (σ.symm (c.normalizationLift b z)).2) z₀ := by
  set L := c.normalizationLift b
  -- The points off the flag points whose lift lies in the target of `σ` form an open set.
  set s := (flagPointSet (c.fibre b).data)ᶜ ∩ L ⁻¹' σ.target
  have hs : IsOpen s := isOpen_iff_mem_nhds.2 fun z hz ↦ Filter.inter_mem
    ((flagPointSet_finite (d := (c.fibre b).data)).isClosed.isOpen_compl.mem_nhds hz.1)
    ((c.normalizationLift_spec b hz.1).2.1.continuousAt.preimage_mem_nhds
      (σ.open_target.mem_nhds hz.2))
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z ↦ (σ.symm (L z)).2) s := fun z hz ↦
    (contMDiffAt_snd.comp z ((σ.symm.contMDiffOn.contMDiffAt (σ.open_target.mem_nhds hz.2)).comp z
      (w.contMDiffAt_normalizationLift hz.1))).contMDiffWithinAt
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hf hs ⟨hz₀, hσz₀⟩
    BoundarylessManifold.isInteriorPoint (by simp)
    (c.injective_mfderiv_snd_symm_normalizationLift hσ hz₀ hσz₀) rfl

end Unfolding

end CurveChart

end SymplecticGeometry

end
