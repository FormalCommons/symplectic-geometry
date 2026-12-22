/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma

/-!
# Smoothness of the mark term in the point of the curve

For a thickened map `x`, unfoldings `w α` of the charts of its data at the points `x.b α`, a datum
`α`, a direction `d` of the auxiliary marks of the curve over `x.b α` and a parameter `e`, the
mark terms `ThickenedMap.markTermIn x w α z y d e` are real linear maps from `T_z C` to `T_y M`.
This file shows that they are smooth on each component of the curve, jointly with the target
point, and hence along any map that is smooth on that component:

* `SymplecticGeometry.StableMap.ThickenedMap.contMDiff_markTermIn_tangentBundle`: on each
  component `X i` of the curve of `x`, the map `(v, q) ↦ (q, markTermIn x w α z q d e v)` from
  `TX_i × M` to `TM`, with `z` the base point of `v`, is smooth.
* `SymplecticGeometry.StableMap.ThickenedMap.contMDiff_markTermIn_comp`: along a map `u` that is
  smooth on `X i`, the map `v ↦ (u z, markTermIn x w α z (u z) d e v)` from `TX_i` to `TM` is
  smooth. For `u = x.u` this is the hypothesis that
  `SymplecticGeometry.StableMap.LinearizationSplitting.ofDelbarEqZero` asks of a perturbation
  term, in the form that the derivative of the mark term along a smooth family takes
  (`ThickenedMap.sectionDeriv_markPerturbation`).

The mark term at `z` and `q` is the complex-antilinear part of the derivative in the marks of the
pullback, `CurveChart.pullbackIsoDeriv`, at `x.φ α z` and `q`, composed with the differential of
`x.φ α` at `z`. Read on the source in the trivialization of the tangent bundle of the curve at
`z₀` and on the target in that of `TM` at `q₀`, this composite is the product of the derivative
read through the trivialization of the fibre at `x.φ α z₀`, which is smooth jointly in the point
and the target point
(`CurveChart.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp`), and
of the differential of `x.φ α` in tangent coordinates, which is smooth by Mathlib's
`ContMDiffAt.mfderiv`. Its antilinear part is then smooth by the lemma
`contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL`, in the namespace
`TauCeti.SmoothAlmostComplexStructure`. The tangent vector is read in the trivialization at `z₀`
through the inclusion of the tangent bundle of the component into that of the curve
(`TauCeti.contMDiff_sigmaMk_tangentBundle`). The proof of the joint statement follows that of
the frozen term, `SymplecticGeometry.StableMap.Datum.contMDiff_pullback_tangentBundle`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1 and Definition 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology
open Bundle

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} (x : ThickenedMap Jfam β A)
  (w : ∀ α : A, α.val.chart.Unfolding (x.b α)) (α : A)

/-- **The mark terms are smooth jointly in the point of the curve and the target point.** Let `x`
be a thickened map, `w α` unfoldings of the charts of its data at the points `x.b α`, `α` a datum,
`d` a direction of the auxiliary marks and `e` a parameter. On each component `X i` of the curve
of `x`, the map that sends a tangent vector `v` at `z` and a point `q` of `M` to the value on `v`
of `ThickenedMap.markTermIn x w α ⟨i, z⟩ q d e`, as a tangent vector at `q`, is smooth from
`TX_i × M` to `TM`. -/
theorem contMDiff_markTermIn_tangentBundle (d : Fin α.val.r → ℂ) (e : α.val.E)
    (i : x.curve.ι) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) × M ↦
        (⟨p.2, x.markTermIn w α ⟨i, p.1.proj⟩ p.2 d e p.1.snd⟩ : TangentBundle I M) := by
  rintro ⟨v₀, q₀⟩
  set z₀ : Σ i, x.curve.X i := ⟨i, v₀.proj⟩
  set Tz := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  set Tw := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (x.φ α z₀)
  set T := trivializationAt F (TangentSpace I) q₀
  set zf : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) × M → Σ i, x.curve.X i := fun p ↦ ⟨i, p.1.proj⟩
  have hzf : ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ) ∞ zf :=
    (contMDiff_sigmaMk i).comp ((contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ))).comp contMDiff_fst)
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (x.φ α) := (x.φ α).contMDiff_real
  -- The derivative of the pullback at `x.φ α z`, read through `Tw` on the source.
  have h1 : ContMDiffAt (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p ↦ T.continuousLinearMapAt ℝ p.2 ∘L
        α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val (w α) (x.φ α (zf p)) p.2 d ∘L
          Tw.symmL ℝ (x.φ α (zf p)))
      (v₀, q₀) := by
    refine (((α.val.chart.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp (w α)
      (α.val.chart.perturbationForms_le_smoothRelativeForms (α.val.perturbation e).property)
      (α.val.chart.perturbationForms_le_relativeFormsVanishingNear_nodes
        (α.val.perturbation e).property)
      (x.φ α z₀) (mem_chart_source H q₀)).clm_apply (contMDiffAt_const (c := d))).comp (v₀, q₀)
      (((hφ.comp hzf) (v₀, q₀)).prodMk contMDiffAt_snd)).congr_of_eventuallyEq
      (.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
    -- `flip_apply` and `compL_apply` do not fire on the semilinear forms here; both sides agree
    -- by unfolding `compL` and `flip`.
    rfl
  -- The differential of `x.φ α`, read through `Tz` on the source and `Tw` on the target.
  have h2 := ContMDiffAt.mfderiv (x₀ := (v₀, q₀)) (fun _ ↦ x.φ α) zf
    (hφ.comp contMDiff_snd).contMDiffAt (hzf _) (by simp)
  simp +unfoldPartialApp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates] at h2
  -- Their product is the composite of the derivative with the differential of `x.φ α`.
  set L : ∀ p : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) × M, ℂ →ₗ[ℝ] TangentSpace I p.2 := fun p ↦
    ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) (zf p))
      (α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val (w α) (x.φ α (zf p)) p.2 d) :
        ℂ →ₗ[ℝ] F)
  have hL : ContMDiffAt (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p ↦ T.continuousLinearMapAt ℝ p.2 ∘L LinearMap.toContinuousLinearMap (L p) ∘L
        Tz.symmL ℝ (zf p)) (v₀, q₀) := by
    refine (h1.clm_comp h2).congr_of_eventuallyEq ?_
    filter_upwards [((hφ.comp hzf).continuous.continuousAt (x := (v₀, q₀))).preimage_mem_nhds
      (Tw.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))] with p hp
    ext v
    -- Both sides are `T` applied to the derivative on `dφ (Tz.symmL v)`, once `Tw.symmL` undoes
    -- `Tw`; the composites have middle spaces that are `ℂ` only by definition.
    exact congrArg (T.continuousLinearMapAt ℝ p.2)
      (congrArg (α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val (w α) (x.φ α (zf p)) p.2 d)
        (Tw.symmL_continuousLinearMapAt (R := ℝ) hp _).symm)
  have h3 := (Jfam x.p).contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL
    (Z := Σ i, x.curve.X i) (x := (v₀, q₀)) (zf := zf) (qf := Prod.snd) (q₀ := q₀)
    (L := L) (hzf _).continuousAt contMDiffAt_snd (mem_chart_source H q₀) hL
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_ofComplexManifold_sigma] at h3
  -- The coordinate of the tangent vector in `Tz`.
  have hv := ((contMDiffAt_totalSpace_iff (IM := 𝓘(ℝ, ℂ).tangent.prod I) (IB := 𝓘(ℝ, ℂ))
    (F := ℂ) (E := TangentSpace 𝓘(ℝ, ℂ))).1
    (((contMDiff_sigmaMk_tangentBundle (m := ∞) i).comp contMDiff_fst) (v₀, q₀))).2
  refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd, (h3.clm_apply hv).congr_of_eventuallyEq ?_⟩
  filter_upwards [(hzf _).continuousAt.preimage_mem_nhds
      (Tz.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀)),
    continuousAt_snd.preimage_mem_nhds (T.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' q₀))] with p hz hq
  have hv' (v : TangentSpace 𝓘(ℝ, ℂ) (zf p)) : Tz.symmL ℝ (zf p) ((Tz ⟨zf p, v⟩).2) = v := by
    rw [← Tz.continuousLinearMapAt_apply_of_mem (R := ℝ) hz, Tz.symmL_continuousLinearMapAt hz]
  rw [← T.continuousLinearMapAt_apply_of_mem (R := ℝ) hq, markTermIn_apply]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  -- The tangent spaces at `p.1.proj` and at `zf p` are both `ℂ`, but only by definition.
  exact congrArg (T.continuousLinearMapAt ℝ p.2)
    (congrArg (LinearMap.toContinuousLinearMap _) (hv' p.1.snd).symm)

/-- **The mark terms along a map smooth on a component are smooth.** Let `x` be a thickened map,
`w α` unfoldings of the charts of its data at the points `x.b α`, `α` a datum, `d` a direction of
the auxiliary marks and `e` a parameter, and let `u` be a map from the curve of `x` to `M` that is
smooth on the component `X i`. Then the map that sends a tangent vector `v` at `z` to the value
on `v` of `ThickenedMap.markTermIn x w α ⟨i, z⟩ (u ⟨i, z⟩) d e`, as a tangent vector at `u ⟨i, z⟩`,
is smooth from `TX_i` to `TM`. -/
theorem contMDiff_markTermIn_comp {u : (Σ i, x.curve.X i) → M} {i : x.curve.ι}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : x.curve.X i ↦ u ⟨i, y⟩) (d : Fin α.val.r → ℂ)
    (e : α.val.E) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞
      fun v : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) ↦
        (⟨u ⟨i, v.proj⟩, x.markTermIn w α ⟨i, v.proj⟩ (u ⟨i, v.proj⟩) d e v.snd⟩ :
          TangentBundle I M) :=
  (x.contMDiff_markTermIn_tangentBundle w α d e i).comp
    (contMDiff_id.prodMk (hu.comp (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ)))))

end ThickenedMap

end StableMap

end SymplecticGeometry

end
