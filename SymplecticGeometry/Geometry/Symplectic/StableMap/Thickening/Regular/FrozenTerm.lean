/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Solution

/-!
# Smoothness of the pullback of a datum in the point of the curve, and the frozen term

For a thickening datum `α` and a fixed isomorphism `φ` from a marked curve to the fibre of its
chart over `b`, the pullback of the perturbation of `e` along `φ` (`CurveChart.pullback`) is, at a
point `z` of the curve and for the constant map with value `q`, a real linear map from `T_z C` to
`T_q M`. The library knows it to be smooth in `q` at a fixed `z`
(`SymplecticGeometry.CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback`). This file
shows that it is smooth jointly in the point of each component of the curve and in `q`, when the
chart has an unfolding at `b`:

* `SymplecticGeometry.StableMap.Datum.contMDiff_pullback_tangentBundle`: if the chart has an
  unfolding at `b`, then on each component `X i` the map
  `(v, q) ↦ (q, α.chart.pullback (α.perturbation e) φ q z v)` from `TX_i × M` to `TM` (with `z`
  the base point of `v`) is smooth.
* `SymplecticGeometry.StableMap.Datum.contMDiff_complexAntilinearPart_pullback_tangentBundle`:
  the same for its complex-antilinear part, for the complex structure of `X i` and an almost
  complex structure `J` of `M` at `q`.
* `SymplecticGeometry.StableMap.ThickenedMap.contMDiff_frozenPerturbation_toFun`: for a thickened
  map `x` whose data have unfoldings at the points `x.b α`, the frozen perturbation term
  (`ThickenedMap.frozenPerturbation`), at the constant map with value `q`, is smooth in this sense
  jointly in the point of each component and in `q`; along a map `u` that is smooth on a
  component, it is a smooth map from the tangent bundle of the component to `TM` over `u`
  (`ThickenedMap.contMDiff_frozenPerturbation_toFun_comp`), the hypothesis that
  `SymplecticGeometry.StableMap.LinearizationSplitting.ofDelbarEqZero` asks of a perturbation
  term.

At fixed parameters, the frozen term on a component is therefore an inhomogeneous term in the
sense of McDuff–Salamon, Appendix B, that is a smooth section over `X i × M` of the bundle of
antilinear maps `T_y X_i → T_q M`:

* `SymplecticGeometry.StableMap.ThickenedMap.frozenInhomogeneousTerm`: the inhomogeneous term
  on `X i × M` whose value at `(y, q)` is the frozen perturbation term at the constant map with
  value `q`, at `⟨i, y⟩` and `e` (`ThickenedMap.frozenInhomogeneousTerm_tangentHom`); along any
  map `u` the frozen term at `⟨i, y⟩` is its value at `(y, u ⟨i, y⟩)`
  (`ThickenedMap.frozenPerturbation_toFun_eq_frozenInhomogeneousTerm`), the hypothesis of
  `StableMap.linearization_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_add`.
* `ThickenedMap.solvesInhomogeneousCauchyRiemannAt_frozenInhomogeneousTerm`:
  at the parameters `x.e`, the restriction of `x.u` to `X i` solves the inhomogeneous
  Cauchy–Riemann equation of that term at every point.

The inhomogeneous term is built from the smoothness on total spaces by
`TauCeti.DomainDependentHomSection.ofContMDiffTangentBundle`.

Near a point off the flag points the perturbation is the restriction of a smooth section `A` of
`Hom(TY, TM)` over `Y × M`, and the pullback is `A` at `(L z, q)` composed with the differential
of the lift `L` of the normalization after `φ`. With an unfolding at `b`, `L` is smooth there
(`SymplecticGeometry.CurveChart.Unfolding.contMDiffAt_normalizationLift`), so its differential
is smooth in tangent coordinates by `ContMDiffAt.mfderiv`; the composite is smooth by
`TauCeti.DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`. The
proof follows the one in the target point and the marks,
`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_pullback_iso`. Near a
flag point the perturbation vanishes, since it vanishes near the nodes, and so does the pullback
(`SymplecticGeometry.CurveChart.eventually_pullback_eq_zero`). The antilinear part
`½ (P v + J (P (i v)))` and the sum over the data are then assembled with Tau Ceti's
`ContMDiff.add_sectionAlong`, `ContMDiff.sum_sectionAlong` and `ContMDiff.smul_totalSpace`, and
Mathlib's `ContMDiff.clm_bundle_apply`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.1, 9.2.3 and 9.2.5.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix B.
-/

public noncomputable section

open scoped Manifold ContDiff Topology TauCeti.ComplexManifold
open Bundle

namespace SymplecticGeometry

open CategoryTheory TauCeti TauCeti.NodalGluing

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace Datum

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
  (α : Datum I M g n) (e : α.E) {m : Marking d (Fin n ⊕ Fin α.r)}
  {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking)

variable [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)]

/-- **The pullback is smooth jointly in the point of the curve and the target point.** If the
chart of `α` has an unfolding `w` at `b`, then on each component `X i` of the curve the map that
sends a tangent vector `v` at `z` and a point `q` of `M` to the value on `v` of the pullback of
the perturbation of `e` along `φ` at `⟨i, z⟩`, for the constant map with value `q`, as a tangent
vector at `q`, is smooth from `TX_i × M` to `TM`. -/
theorem contMDiff_pullback_tangentBundle (w : α.chart.Unfolding b) (i : ι) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦
        (⟨p.2, α.chart.pullback (α.perturbation e).val φ (fun _ ↦ p.2) ⟨i, p.1.proj⟩ p.1.snd⟩ :
            TangentBundle I M) := by
  rintro ⟨v₀, q₀⟩
  have hproj : Continuous fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj :=
    (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ))).comp continuous_fst
  by_cases hz : φ ⟨i, v₀.proj⟩ ∈ flagPointSet (α.chart.fibre b).data
  · -- Near a flag point the pullback vanishes, since the perturbation vanishes near the nodes.
    have hN : (α.chart.fibreHomeomorph b (Quotient.mk _ (φ ⟨i, v₀.proj⟩)) : α.chart.X) ∈
        α.chart.family.nodes ∪ α.chart.markSet :=
      Or.inl ((α.chart.fibreHomeomorph_mem_nodes_iff b _).2 (by
        rwa [← preimage_nodeSet] at hz))
    have h0 := CurveChart.eventually_pullback_eq_zero (c := α.chart)
      (η := (α.perturbation e).val) (φ := φ)
      ((NodalCurveFamily.mem_relativeFormsVanishingNear_iff.mp
        (α.perturbation_mem_relativeFormsVanishingNear e)).filter_mono (nhds_le_nhdsSet hN))
    have hc : Continuous fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (⟨i, p.1.proj⟩ : Σ i, X i) :=
      continuous_sigmaMk.comp hproj
    refine ((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd).contMDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds h0] with p hp
    simp only [Function.comp_apply, zeroSection]
    rw [hp, LinearMap.zero_apply]
  -- Off the flag points, the lift `L` of the normalization after `φ` is smooth, and so is its
  -- differential in tangent coordinates.
  set z₀ := v₀.proj
  set L : X i → α.chart.Y := fun z ↦ α.chart.normalizationLift b (φ ⟨i, z⟩)
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : X i ↦ φ ⟨i, z⟩ :=
    φ.contMDiff_real.comp (contMDiff_sigmaMk i)
  have hL : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) ∞ L z₀ :=
    (w.contMDiffAt_normalizationLift hz).comp z₀ (hφ z₀)
  have hDL := ContMDiffAt.mfderiv (m := ∞) (n := ∞) (fun _ : X i ↦ L) id
    (hL.comp (z₀, z₀) contMDiffAt_snd) contMDiffAt_id (by simp)
  set T := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  -- Near `(L z₀, q₀)` the perturbation is the restriction of a smooth section `A`.
  obtain ⟨A, hA⟩ :=
    NodalCurveFamily.mem_smoothRelativeForms_iff.mp (α.perturbation_mem_smoothRelativeForms e)
      (L z₀, q₀)
  have hpr : ContMDiffAt (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj) (v₀, q₀) :=
    (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ))).contMDiffAt.comp _ contMDiffAt_fst
  have hR := DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp A
    (IQ := 𝓘(ℝ, ℂ)) (zf := fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj) (q₀ := q₀)
    (b := fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (L p.1.proj, p.2))
    (D := fun p ↦ mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) L p.1.proj)
    ((hL.comp _ hpr).prodMk contMDiffAt_snd) (hDL.comp _ hpr) (mem_chart_source H q₀)
  -- The coordinate of the tangent vector in the trivialization at `z₀`.
  have hv : ContMDiffAt (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (T p.1).2) (v₀, q₀) :=
    contMDiffAt_snd.comp _
      ((T.contMDiffAt FiberBundle.mem_trivializationAt_proj_source).comp _ contMDiffAt_fst)
  refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd, (hR.clm_apply hv).congr_of_eventuallyEq ?_⟩
  have hLc : ContinuousAt (fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (L p.1.proj, p.2))
      (v₀, q₀) :=
    (ContMDiffAt.comp (g := L) _ hL hpr).continuousAt.prodMk continuousAt_snd
  have hflag : IsOpen ((fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ φ ⟨i, p.1.proj⟩) ⁻¹'
      (flagPointSet (α.chart.fibre b).data)ᶜ) :=
    (flagPointSet_finite (d := (α.chart.fibre b).data)).isClosed.isOpen_compl.preimage
      (hφ.continuous.comp hproj)
  have hT : IsOpen ((fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj) ⁻¹' T.baseSet) :=
    T.open_baseSet.preimage hproj
  filter_upwards [hLc.preimage_mem_nhds hA, hflag.mem_nhds hz,
    hT.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀),
    continuousAt_snd.preimage_mem_nhds ((chartAt H q₀).open_source.mem_nhds
      (mem_chart_source H q₀))] with ⟨v, q⟩ hy hzv hTv hq
  -- The differential of `L` at `z`, on the vector read back from the trivialization at `z₀`.
  have hvec : (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) L v.proj ∘L
      T.symmL ℝ v.proj) ((T v).2) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) L v.proj v.snd := by
    rw [ContinuousLinearMap.comp_apply, ← T.continuousLinearMapAt_apply_of_mem (R := ℝ) hTv,
      T.symmL_continuousLinearMapAt hTv]
  -- The vertical differential of the lift after `φ` is the differential of `L`.
  have hV : (α.chart.verticalDeriv b (φ ⟨i, v.proj⟩)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ ⟨i, v.proj⟩ v.snd) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) (L v.proj)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) L v.proj v.snd := by
    rw [α.chart.coe_verticalDeriv_mfderiv_apply b (φ.mdifferentiableAt_real _) hzv v.snd,
      mfderiv_sigma]
    -- `L` is the composite `(normalizationLift b ∘ φ) ∘ Sigma.mk i`, by its definition.
    rfl
  have hq' : q ∈ (trivializationAt F (TangentSpace I) q₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hq']
  exact congrArg _ ((CurveChart.pullback_apply ..).trans
    ((hy _).trans (congrArg _ (hV.trans hvec.symm))))

/-- **The antilinear part of the pullback is smooth jointly in the point of the curve and the
target point.** If the chart of `α` has an unfolding `w` at `b`, then on each component `X i` the
map that sends a tangent vector `v` at `z` and a point `q` of `M` to the value on `v` of the
complex-antilinear part, for the complex structure of `X i` and for `J` at `q`, of the pullback
of the perturbation of `e` along `φ` at `⟨i, z⟩` for the constant map with value `q`, is smooth
from `TX_i × M` to `TM`. -/
theorem contMDiff_complexAntilinearPart_pullback_tangentBundle
    (J : SmoothAlmostComplexStructure I M) (w : α.chart.Unfolding b) (i : ι) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦
        (⟨p.2, complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X i)).almostComplexStructureAt
            p.1.proj).toLinearMap
          (J.almostComplexStructureAt p.2).toLinearMap
          (α.chart.pullback (α.perturbation e).val φ (fun _ ↦ p.2) ⟨i, p.1.proj⟩) p.1.snd⟩ :
              TangentBundle I M) := by
  have h := α.contMDiff_pullback_tangentBundle e φ w i
  -- The complex structure of `X i`, applied to the tangent vectors, is smooth on `TX_i`.
  have hj : ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ).tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (X i) ↦ (⟨v.proj,
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (X i)) v.proj v.snd⟩ :
          TangentBundle 𝓘(ℝ, ℂ) (X i)) :=
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X i)).toEndomorphism.contMDiff.comp
      (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ)))).clm_bundle_apply contMDiff_id
  -- The pullback on the rotated vector, and `J` at `q` applied to it.
  have h2 : ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦
        (⟨p.2, α.chart.pullback (α.perturbation e).val φ (fun _ ↦ p.2)
          ⟨i, p.1.proj⟩ ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X i)) p.1.proj
            p.1.snd)⟩ : TangentBundle I M) :=
    h.comp ((hj.comp contMDiff_fst).prodMk contMDiff_snd)
  have hJ := (J.toEndomorphism.contMDiff.comp contMDiff_snd).clm_bundle_apply h2
  refine ((contMDiff_const (c := (2⁻¹ : ℝ))).smul_totalSpace (h.add_sectionAlong hJ)).congr
    fun p ↦ ?_
  rw [complexAntilinearPart_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  simp only [ContinuousLinearMap.coe_coe]

end Datum

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} (x : ThickenedMap Jfam β A)

/-- **The frozen term is smooth jointly in the point of the curve and the target point.** Let
`x` be a thickened map whose data have unfoldings `w α` at the points `x.b α`. On each component
`X i` of the curve of `x`, and for every parameter `e`, the map that sends a tangent vector `v` at
`z` and a point `q` of `M` to the value on `v` of the frozen perturbation term at the constant map
with value `q`, at `⟨i, z⟩` and `e`, is smooth from `TX_i × M` to `TM`. -/
theorem contMDiff_frozenPerturbation_toFun (w : ∀ α : A, α.val.chart.Unfolding (x.b α))
    (i : x.curve.ι) (e : (α : A) → α.val.E) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) × M ↦
        (⟨p.2, x.frozenPerturbation.toFun (fun _ ↦ p.2) ⟨i, p.1.proj⟩ e p.1.snd⟩ :
          TangentBundle I M) := by
  refine (ContMDiff.sum_sectionAlong Finset.univ _ contMDiff_snd fun (α : A) _ ↦
    α.val.contMDiff_complexAntilinearPart_pullback_tangentBundle (e α) (x.φ α) (Jfam x.p)
      (w α) i).congr fun p ↦ ?_
  rw [frozenPerturbation_toFun_apply, sum_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']

/-- **The frozen term along a map smooth on a component is smooth.** Let `x` be a thickened map
whose data have unfoldings `w α` at the points `x.b α`, and `u` a map from the curve of `x` to
`M` that is smooth on the component `X i`. Then for every parameter `e` the frozen perturbation
term at `u` and `e`, on `X i`, is a smooth map `TX_i → TM` over `u`: this is the hypothesis of
`SymplecticGeometry.StableMap.LinearizationSplitting.ofDelbarEqZero` for this term. -/
theorem contMDiff_frozenPerturbation_toFun_comp (w : ∀ α : A, α.val.chart.Unfolding (x.b α))
    {u : (Σ i, x.curve.X i) → M} {i : x.curve.ι}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : x.curve.X i ↦ u ⟨i, y⟩) (e : (α : A) → α.val.E) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) ↦
        (⟨u ⟨i, v.proj⟩, x.frozenPerturbation.toFun u ⟨i, v.proj⟩ e v.snd⟩ :
          TangentBundle I M) := by
  refine ((x.contMDiff_frozenPerturbation_toFun w i e).comp
    (contMDiff_id.prodMk (hu.comp (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ)))))).congr fun v ↦ ?_
  simp only [Function.comp_apply]
  rw [x.frozenPerturbation_toFun_eq_const u, id]

/-- **The frozen term at fixed parameters as an inhomogeneous term.** Let `x` be a thickened map
whose data have unfoldings `w α` at the points `x.b α`, `i` a component of its curve and `e`
parameters. The inhomogeneous term on `X i × M` whose value at `(y, q)` is the frozen
perturbation term at the constant map with value `q`, at `⟨i, y⟩` and `e`. It is smooth by
`ThickenedMap.contMDiff_frozenPerturbation_toFun`, and antilinear since the values of a
perturbation term are. -/
def frozenInhomogeneousTerm (w : ∀ α : A, α.val.chart.Unfolding (x.b α)) (i : x.curve.ι)
    (e : (α : A) → α.val.E) : ComponentInhomogeneousTerm x.curve.X (Jfam x.p) ⊤ i :=
  ⟨DomainDependentHomSection.ofContMDiffTangentBundle
      (fun q ↦ x.frozenPerturbation.toFun (fun _ ↦ q.2) ⟨i, q.1⟩ e)
      (x.contMDiff_frozenPerturbation_toFun w i e),
    (mem_inhomogeneousTerms_iff_tangentHom _ _ _).2 fun q v ↦ by
      have h := (x.frozenPerturbation.isComplexAntilinear (fun _ ↦ q.2) ⟨i, q.1⟩ e).apply v
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
        SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] at h
      rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply,
        DomainDependentHomSection.tangentHom_ofContMDiffTangentBundle]
      beta_reduce
      rw [ContMDiffAlmostComplexStructureFamily.const_toEndomorphism_apply,
        SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
        SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply]
      simp only [ContinuousLinearMap.coe_coe] at h
      -- `h` and the goal differ only in the instance path of `ℂ` as a real normed space and in the
      -- projection `⟨i, q.1⟩.1`, which is `i`; they agree up to unfolding.
      exact h⟩

/-- The value of the frozen inhomogeneous term at `(y, q)`: the frozen perturbation term at the
constant map with value `q`, at `⟨i, y⟩` and `e`. -/
theorem frozenInhomogeneousTerm_tangentHom (w : ∀ α : A, α.val.chart.Unfolding (x.b α))
    (i : x.curve.ι) (e : (α : A) → α.val.E) (q : x.curve.X i × M) :
    (x.frozenInhomogeneousTerm w i e).val.tangentHom q =
      x.frozenPerturbation.toFun (fun _ ↦ q.2) ⟨i, q.1⟩ e :=
  DomainDependentHomSection.tangentHom_ofContMDiffTangentBundle _ _ q

/-- The frozen perturbation term at a map `u`, at `⟨i, y⟩` and `e`, is the frozen inhomogeneous
term at `(y, u ⟨i, y⟩)`. -/
theorem frozenPerturbation_toFun_eq_frozenInhomogeneousTerm
    (w : ∀ α : A, α.val.chart.Unfolding (x.b α)) (u : (Σ i, x.curve.X i) → M) (i : x.curve.ι)
    (y : x.curve.X i) (e : (α : A) → α.val.E) :
    x.frozenPerturbation.toFun u ⟨i, y⟩ e =
      (x.frozenInhomogeneousTerm w i e).val.tangentHom (y, u ⟨i, y⟩) := by
  rw [frozenInhomogeneousTerm_tangentHom, x.frozenPerturbation_toFun_eq_const u]

/-- **The map of a thickened map solves the inhomogeneous equation of its frozen term.** On each
component `X i`, the restriction of `x.u` solves `∂bar_{J_p} f + ν(·, f) = 0` at every point, for
the frozen inhomogeneous term `ν` at the parameters `x.e`. -/
theorem solvesInhomogeneousCauchyRiemannAt_frozenInhomogeneousTerm
    (w : ∀ α : A, α.val.chart.Unfolding (x.b α)) (i : x.curve.ι) (y : x.curve.X i) :
    SolvesInhomogeneousCauchyRiemannAt (x.frozenInhomogeneousTerm w i x.e)
      (fun y ↦ x.u ⟨i, y⟩) y := by
  rw [solvesInhomogeneousCauchyRiemannAt_iff, ← delbar_def (u := x.u) (z := ⟨i, y⟩),
    ← frozenPerturbation_toFun_eq_frozenInhomogeneousTerm]
  exact x.delbar_add_frozenPerturbation_eq_zero ⟨i, y⟩

end ThickenedMap

end StableMap

end SymplecticGeometry

end
