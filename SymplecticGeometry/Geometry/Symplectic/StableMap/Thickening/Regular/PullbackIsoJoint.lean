/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic

/-!
# The pullback along an unfolding is smooth in the marks, the point and the target point

Along an unfolding `w` of a chart at `b`, the pullback of the perturbation of a datum at a point
`z` of the curve over `b`, for the constant map with value `q`, is smooth in the position `y` of
the marks and in `q` for each fixed `z` off the flag points
(`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_pullback_iso`). This
file lets `z` move as well:

* `SymplecticGeometry.StableMap.Datum.contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp`:
  near a point `(y₀, z₀, q₁)` with `z₀` not a flag point, the pullback at `z` along `w.iso y`
  for the constant map `q`, read on the source in the trivialization of the tangent bundle of the
  normalization at `z₀` and on the target in that of `TM` at `q₀`, is smooth in `(y, z, q)`.

The proof is that of the case of a fixed point: near `(y₀, z₀, q₁)` the perturbation is a smooth
section `A` of `Hom(TY, TM)` over `Y × M`, and the pullback is `A` at the moving point
`(L (y, z), q)`, `L (y, z)` the lift of `w.iso y z` to the smooth locus, after the differential
at `z` of the lift along `w.iso y`. That differential is smooth in `(y, z)` in tangent
coordinates
(`CurveChart.Unfolding.contMDiffAt_prod_inTangentCoordinates_mfderiv_normalizationLift_iso`), and
the composite is smooth by
`TauCeti.DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`,
applied with the fixed point `0` of `ℂ` as source, where the tangent coordinates are trivial.
These are the perturbations of [Pardon2016], Definitions 9.2.1 and 9.2.3, which are smooth
sections over the universal curve times `M`, pulled back along a family of curves that moves
with the marks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.1 and 9.2.3.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace Datum

variable (α : Datum I M g n) (e : α.E) {b : α.chart.B} (w : α.chart.Unfolding b)
  {z₀ : Σ i, (α.chart.fibre b).X i}

/-- **The pullback along an unfolding is smooth in the marks, the point and the target point.**
For a point `z₀` of the normalization of the curve over `b`, not a flag point, the pullback of
the perturbation of `e` at `z` along the arrow `w.iso y` of an unfolding, for the constant map
with value `q`, read on the source in the trivialization of the tangent bundle of the
normalization at `z₀` and on the target in the trivialization of the tangent bundle of `M` at
`q₀`, is smooth in `(y, z, q)` at `(y₀, z₀, q₁)` for every `q₁` in the chart source at `q₀`. -/
theorem contMDiffAt_continuousLinearMapAt_comp_pullback_iso_comp
    (hz : z₀ ∉ flagPointSet (α.chart.fibre b).data) (y₀ : w.U) {q₀ q₁ : M}
    (hq₁ : q₁ ∈ (chartAt H q₀).source) :
    ContMDiffAt (M' := ℂ →L[ℝ] F)
      ((ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ).prod I))
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : w.U × (Σ i, (α.chart.fibre b).X i) × M ↦
        (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2.2 ∘L
          LinearMap.toContinuousLinearMap
            (α.pullback e (w.iso p.1) (fun _ ↦ p.2.2) p.2.1 : ℂ →ₗ[ℝ] TangentSpace I p.2.2) ∘L
          (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀).symmL ℝ p.2.1)
      (y₀, z₀, q₁) := by
  set IU := ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)
  set p₀ : w.U × (Σ i, (α.chart.fibre b).X i) × M := (y₀, z₀, q₁)
  -- The lift of the image of `z` to the smooth locus, as a function of the marks and the point.
  set L : w.U × (Σ i, (α.chart.fibre b).X i) × M → α.chart.Y :=
    fun p ↦ α.chart.normalizationLift (w.base p.1) ((w.iso p.1).toIso p.2.1)
  have hπ : ContMDiffAt (IU.prod (𝓘(ℝ, ℂ).prod I)) (IU.prod 𝓘(ℝ, ℂ)) ∞
      (fun p : w.U × (Σ i, (α.chart.fibre b).X i) × M ↦ (p.1, p.2.1)) p₀ :=
    contMDiffAt_fst.prodMk contMDiffAt_snd.fst
  have hL : ContMDiffAt (IU.prod (𝓘(ℝ, ℂ).prod I))
      (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) ∞ L p₀ :=
    (w.contMDiffAt_normalizationLift_iso hz y₀).comp p₀ hπ
  -- Near `(L p₀, q₁)` the perturbation is the restriction of a smooth section `A`.
  obtain ⟨A, hA⟩ :=
    NodalCurveFamily.mem_smoothRelativeForms_iff.mp (α.perturbation_mem_smoothRelativeForms e)
      (L p₀, q₁)
  set Tz := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  -- The differential at `z` of the lift along `w.iso y`, read on the source at `z₀`.
  set D₀ := fun p : w.U × (Σ i, (α.chart.fibre b).X i) × M ↦
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ))
      (fun z' ↦ α.chart.normalizationLift (w.base p.1) ((w.iso p.1).toIso z')) p.2.1
  set D : ∀ p : w.U × (Σ i, (α.chart.fibre b).X i) × M,
      ℂ →L[ℝ] TangentSpace (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) (L p) := fun p ↦
    ContinuousLinearMap.comp (M₂ := ℂ) (D₀ p) (Tz.symmL ℝ p.2.1)
  -- In tangent coordinates at the point `0` of the model `ℂ`, the source side is trivial, so
  -- the reading of `D` is that of the differential, in the coordinates at `z₀`.
  have hD : ContMDiffAt (IU.prod (𝓘(ℝ, ℂ).prod I))
      𝓘(ℝ, ℂ →L[ℝ] CurveChartModel g n α.r × ℂ) ∞
      (inTangentCoordinates 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ))
        (fun _ ↦ (0 : ℂ)) L D p₀) p₀ := by
    refine ((w.contMDiffAt_prod_inTangentCoordinates_mfderiv_normalizationLift_iso hz y₀).comp
      p₀ hπ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, D, D₀, L, p₀,
      TangentBundle.symmL_model_space, Function.comp_apply, ContinuousLinearMap.one_def]
    -- `ContinuousLinearMap.comp_id` does not remove the identity left in the goal: it is typed
    -- on the tangent space at `0`, which is `ℂ` only by definition.
    rfl
  have hR := DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp A
    (IQ := 𝓘(ℝ, ℂ)) (z := (0 : ℂ)) (b := fun p ↦ (L p, p.2.2)) (D := D)
    (hL.prodMk contMDiffAt_snd.snd) hD hq₁
  have hflag : ∀ᶠ p : w.U × (Σ i, (α.chart.fibre b).X i) × M in 𝓝 p₀,
      p.2.1 ∉ flagPointSet (α.chart.fibre b).data :=
    (continuousAt_snd.fst (x := p₀)).preimage_mem_nhds
      ((flagPointSet_finite (d := (α.chart.fibre b).data)).isClosed.isOpen_compl.mem_nhds hz)
  refine hR.congr_of_eventuallyEq ?_
  filter_upwards [(hL.continuousAt.prodMk continuousAt_snd.snd).preimage_mem_nhds hA, hflag]
    with ⟨y, z, q⟩ hy hz'
  ext v
  have hzy : (w.iso y).toIso z ∉ flagPointSet (α.chart.fibre (w.base y)).data :=
    (Iso.apply_mem_flagPointSet_iff _ z).not.mpr hz'
  set v' : ℂ := Tz.symmL ℝ z v
  have hV : (α.chart.verticalDeriv (w.base y) ((w.iso y).toIso z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (w.iso y).toIso z v') :
        TangentSpace (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) (L (y, z, q))) =
      D₀ (y, z, q) v' :=
    α.chart.coe_verticalDeriv_mfderiv_apply _ ((w.iso y).toIso.mdifferentiableAt_real z) hzy v'
  have hP : LinearMap.toContinuousLinearMap (α.pullback e (w.iso y) (fun _ ↦ q) z) v' =
      A.tangentHom (L (y, z, q), q) (D₀ (y, z, q) v') := by
    rw [LinearMap.coe_toContinuousLinearMap']
    refine (pullback_apply ..).trans ?_
    rw [← AuxiliaryIso.coe_toIso (w.iso y)]
    exact (hy _).trans (congrArg (A.tangentHom (L (y, z, q), q)) hV)
  -- Both sides are the trivialization at `q₀` applied to `hP`'s two sides, through the
  -- compositions of continuous linear maps.
  exact congrArg _ hP

end Datum

end StableMap

end SymplecticGeometry

end
