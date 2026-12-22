/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.Basic
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackIso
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
`T_q M`. When the chart has an unfolding at `b`, it is smooth jointly in the point of each
component of the curve and in `q`, since the perturbation is smooth and vanishes near the nodes
(`SymplecticGeometry.CurveChart.contMDiff_pullback_tangentBundle`). This file builds on that:

* `SymplecticGeometry.StableMap.Datum.contMDiff_complexAntilinearPart_pullback_tangentBundle`:
  the same smoothness for the complex-antilinear part of the pullback, for the complex structure
  of `X i` and an almost complex structure `J` of `M` at `q`.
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

The antilinear part `½ (P v + J (P (i v)))` and the sum over the data are assembled with Tau
Ceti's `ContMDiff.add_sectionAlong`, `ContMDiff.sum_sectionAlong` and
`ContMDiff.smul_totalSpace`, and Mathlib's `ContMDiff.clm_bundle_apply`.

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
  have h := α.chart.contMDiff_pullback_tangentBundle
    (α.chart.perturbationForms_le_smoothRelativeForms (α.perturbation e).property)
    (α.chart.perturbationForms_le_relativeFormsVanishingNear_nodes (α.perturbation e).property)
    φ w i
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
    (mem_inhomogeneousTerms_iff_tangentHom_isComplexAntilinear _ _ _).2 fun q ↦ by
      simp only [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt,
        ContMDiffAlmostComplexStructureFamily.freeze_const,
        DomainDependentHomSection.tangentHom_ofContMDiffTangentBundle]
      exact x.frozenPerturbation.isComplexAntilinear (fun _ ↦ q.2) ⟨i, q.1⟩ e⟩

/-- The value of the frozen inhomogeneous term at `(y, q)`: the frozen perturbation term at the
constant map with value `q`, at `⟨i, y⟩` and `e`. -/
@[simp]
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
