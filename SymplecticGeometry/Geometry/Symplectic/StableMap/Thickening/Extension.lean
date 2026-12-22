/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import SymplecticGeometry.Geometry.Symplectic.StableMap.NormalizationLift
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Extending forms on a fibre of a chart of stable curves

This file is about extending forms on the normalization of a fibre of a chart of stable curves
`c : CurveChart g n r` to forms on the smooth locus of the chart. Such an extension is built
locally in a fibre chart `σ : B × ℂ → Y` of the family (`NodalCurveFamily.exists_fibreChart`),
in which the lift `CurveChart.normalizationLift c b` of the normalization of the curve over `b`
has a fibre coordinate `ζ z = (σ⁻¹ (normalizationLift c b z)).2` in `ℂ`.

## Main results

* `CurveChart.Unfolding.isLocalDiffeomorphAt_snd_symm_normalizationLift`: when the chart has an
  unfolding at `b`, the fibre coordinate `ζ` is a smooth local diffeomorphism off the flag points,
  so it has a smooth local inverse (`IsLocalDiffeomorphAt.localInverse`).

Off the flag points the real differential of `ζ` is injective
(`CurveChart.injective_mfderiv_snd_symm_normalizationLift`). With an unfolding the lift is smooth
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
    (injective_mfderiv_snd_symm_normalizationLift hσ hz₀ hσz₀) rfl

end Unfolding

end CurveChart

end SymplecticGeometry

end
