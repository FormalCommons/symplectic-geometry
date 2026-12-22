/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Datum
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
* `CurveChart.Unfolding.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp`: the same holds for
  the fibre coordinate `z ↦ ζ (φ z)` along an isomorphism `φ` of marked curves onto the fibre.
* `CurveChart.pullback_relativeFormOfChart_apply`: the pullback along an isomorphism `φ` of a
  relative form given by a formula `S` in the fibre chart `σ`
  (`NodalCurveFamily.relativeFormOfChart`) is `S`, read through the trivialization of `TM`,
  applied to the differential of the fibre coordinate `z ↦ ζ (φ z)`.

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

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  {d : FlagPairData ι Flag X}

namespace Unfolding

variable {c}

/-- **The fibre coordinate along an isomorphism is a local diffeomorphism.** If the chart has an
unfolding `w` at `b`, `σ` is a partial diffeomorphism from `B × ℂ` to the smooth locus of the
chart over the base, and `φ` is an isomorphism of marked curves onto the fibre over `b`, then at
a point `z₀` such that `φ z₀` is not a flag point and its lift lies in the target of `σ`, the map
`z ↦ (σ⁻¹ (normalizationLift c b (φ z))).2` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorphAt_snd_symm_normalizationLift_comp (w : c.Unfolding b)
    (hσ : ∀ q ∈ σ.source, c.family.proj (c.family.incl (σ q)) = q.1)
    {m : Marking d (Fin n ⊕ Fin r)} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    {z₀ : Σ i, X i} (hz₀ : φ z₀ ∉ flagPointSet (c.fibre b).data)
    (hσz₀ : c.normalizationLift b (φ z₀) ∈ σ.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z₀ := by
  have hg := w.isLocalDiffeomorphAt_snd_symm_normalizationLift hσ hz₀ hσz₀
  rw [← AuxiliaryIso.coe_toIso] at hg ⊢
  exact (φ.toIso.isLocalDiffeomorph_real z₀).comp (hg := hg)

end Unfolding

/-- **The pullback of a relative form given in a fibre chart.** Let `S` be a formula in the
partial diffeomorphism `σ` from `B × ℂ` to the smooth locus, and `m₀` a point of `M`. At a point
`z` such that `φ z` is not a flag point, the lift of `φ z` lies in the target of `σ` and `u z`
lies in the base set of the trivialization of `TM` at `m₀`, the pullback along `φ` of the
relative form given by `S` (`NodalCurveFamily.relativeFormOfChart`) sends `v` to the inverse of
that trivialization at `u z` applied to `S (σ⁻¹ y) (u z)`, `y` the lift of `φ z`, of the
differential at `z` of the fibre coordinate `z ↦ (σ⁻¹ (normalizationLift c b (φ z))).2`
applied to `v`. -/
theorem pullback_relativeFormOfChart_apply {m₀ : M}
    {S : c.B × ℂ → M → ℂ →L[ℝ] F} {m : Marking d (Fin n ⊕ Fin r)}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M) {z : Σ i, X i}
    (hz : φ z ∉ flagPointSet (c.fibre b).data)
    (hzσ : c.normalizationLift b (φ z) ∈ σ.target)
    (hu : u z ∈ (trivializationAt F (TangentSpace I) m₀).baseSet)
    (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    c.pullback (c.family.relativeFormOfChart I M σ m₀ S) φ u z v =
      (trivializationAt F (TangentSpace I) m₀).symmL ℝ (u z)
        (S (σ.symm (c.normalizationLift b (φ z))) (u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z v)) := by
  -- By the chain rule, the differential of the fibre coordinate of `φ` is that of
  -- `Prod.snd ∘ σ⁻¹` on the vertical differential of the lift.
  have key : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z v =
      (mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) σ.symm (c.normalizationLift b (φ z))
          (c.verticalDeriv b (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v))).2 :=
    (DFunLike.congr_fun (mfderiv_snd_symm_normalizationLift_comp hz hzσ) v).trans
      (LinearMap.congr_fun (mfderiv_snd_symm_normalizationLift hz hzσ) _)
  rw [pullback_apply, NodalCurveFamily.relativeFormOfChart_apply ⟨hzσ, hu⟩, key]

end CurveChart

end SymplecticGeometry

end
