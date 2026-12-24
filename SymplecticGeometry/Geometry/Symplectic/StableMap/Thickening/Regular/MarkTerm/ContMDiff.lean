/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackTangentBundle

/-!
# Smoothness of the mark term in the point of the curve
For a thickened map `x`, unfoldings `w α` of the charts of its data at the points
`(x.presentation α).b`, a datum `α`, a direction `d` of the auxiliary marks of the curve over
`(x.presentation α).b` and a parameter `e`, the mark terms `ThickenedMap.markTermIn x w α z y d e`
are real linear maps from `T_z C` to `T_y M`. This file shows that they are smooth on each component
of the curve, jointly with the target point, and hence along any map that is smooth on that
component:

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
pullback, `CurveChart.pullbackIsoDeriv`, at `(x.presentation α).φ z` and `q`, composed with the
differential of `(x.presentation α).φ` at `z`. That composite is smooth in the tangent vector and
the target point together for any chart of stable curves
(`SymplecticGeometry.CurveChart.contMDiff_pullbackIsoDeriv_comp_mfderiv_tangentBundle`), and taking
the complex-antilinear part keeps such a family smooth
(`SymplecticGeometry.contMDiff_complexAntilinearPart_tangentBundle`), as for the frozen term.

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
  (w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b) (α : A)

/-- **The mark terms are smooth jointly in the point of the curve and the target point.** Let `x` be
a thickened map, `w α` unfoldings of the charts of its data at the points `(x.presentation α).b`,
`α` a datum, `d` a direction of the auxiliary marks and `e` a parameter. On each component `X i` of
the curve of `x`, the map that sends a tangent vector `v` at `z` and a point `q` of `M` to the value
on `v` of `ThickenedMap.markTermIn x w α ⟨i, z⟩ q d e`, as a tangent vector at `q`, is smooth from
`TX_i × M` to `TM`. -/
theorem contMDiff_markTermIn_tangentBundle (d : Fin α.val.r → ℂ) (e : α.val.E)
    (i : x.curve.ι) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) × M ↦
        (⟨p.2, x.markTermIn w α ⟨i, p.1.proj⟩ p.2 d e p.1.snd⟩ : TangentBundle I M) := by
  refine (contMDiff_complexAntilinearPart_tangentBundle
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X i)) (Jfam x.p)
    (fun z q ↦ (((α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val (w α)
        ((x.presentation α).φ ⟨i, z⟩) q
      d).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ ⟨i, z⟩) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ]
          F) :
        TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] F))
    (α.val.chart.contMDiff_pullbackIsoDeriv_comp_mfderiv_tangentBundle
      (α.val.chart.perturbationForms_le_smoothRelativeForms (α.val.perturbation e).property)
      (α.val.chart.perturbationForms_le_relativeFormsVanishingNear_nodes
        (α.val.perturbation e).property) (w α) (x.presentation α).φ i d)).congr fun p ↦ ?_
  rw [markTermIn_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']

/-- **The mark terms along a map smooth on a component are smooth.** Let `x` be a thickened map,
`w α` unfoldings of the charts of its data at the points `(x.presentation α).b`, `α` a datum, `d` a
direction of the auxiliary marks and `e` a parameter, and let `u` be a map from the curve of `x` to
`M` that is smooth on the component `X i`. Then the map that sends a tangent vector `v` at `z` to
the value on `v` of `ThickenedMap.markTermIn x w α ⟨i, z⟩ (u ⟨i, z⟩) d e`, as a tangent vector at
`u ⟨i, z⟩`, is smooth from `TX_i` to `TM`. -/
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
