/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularSMul.Frozen
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackIsoDeriv

/-!
# The mark term under the action of the groups of the data
A family `γ : (α : A) → α.val.Γ` of elements of the groups of the data acts on thickened maps:
`γ • x` has the curve, map, parameter and markings of `x`, and its isomorphism `φ α` is that of `x`
followed by the isomorphism of fibres `ε = α.val.chart.fibreIso (γ α) (x.presentation α).b`. A
family `w` of unfoldings at the points `(x.presentation α).b` is carried to the family
`fun α ↦ (w α).smul (γ α)` at the points `((γ • x).presentation α).b = γ α • (x.presentation α).b`.
This file shows that the mark term of `γ • x` for the moved unfoldings is that of `x` read through
the inverse of the continuous linear equivalence
`(Representation.externalPi fun α ↦ α.val.ρ).toContinuousLinearEquiv γ` by which `γ` acts on the
obstruction spaces, which applies `α.val.ρ (γ α)⁻¹` on the factor of each datum `α`, as the frozen
term is in `SymplecticGeometry.StableMap.ThickenedMap.smul_frozenPerturbation`. This is a step
towards the invariance of the regular locus of the thickened spaces under the action of the groups
of the data ([Pardon2016], Definitions 9.2.4 and 9.2.5).

## Main results

* `SymplecticGeometry.CurveChart.Presentation.mfderiv_smul_φ`: for a presentation `d` and an
  element `γ` of the group of the chart, the real derivative of `(γ • d).φ` is that of `d.φ`
  followed by that of `c.fibreIso γ d.b`, the chain rule for `d.φ.trans (c.fibreIso γ d.b)`;
  `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_smul_φ` is its case
  `d = x.presentation α`: the real derivative of `((γ • x).presentation α).φ` is that of
  `(x.presentation α).φ` followed by that of `ε`.
* `SymplecticGeometry.StableMap.ThickenedMap.smul_markDirection_apply`: each entry of the motion of
  the extra marks of `γ • x` is the corresponding entry for `x` moved by the real derivative of `ε`
  at the image of the mark under `(x.presentation α).φ`. The mark correction and the displacement of
  `γ • x` are those of `x` (`ThickenedMap.smul_markCorrection`, and `smul_u` and `smul_presentation`
  for the displacement, `SymplecticGeometry.chartDisplacement` at the image of the mark), since they
  depend only on the map, the markings and the data; the rest is `ThickenedMap.mfderiv_smul_φ`.
* `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_mapPosition_inv_fibreIso_smul_markDirection`:
  the differential of `AuxiliaryIso.mapPosition` for `ε⁻¹` at the present position of the marks over
  `γ α • (x.presentation α).b` carries the motion of the marks of `γ • x`, indexed by the auxiliary
  marks through the permutation of `((γ • x).presentation α).φ`, to the motion of the marks of `x`,
  indexed through the permutation of `(x.presentation α).φ`. By the previous result, the motion of
  the marks of `γ • x` is that of `x`, moved by the derivative of `ε` and permuted by the
  permutation of `ε`, which `TauCeti.NodalGluing.AuxiliaryIso.mfderiv_mapPosition_groupoid_inv`
  undoes.
* `SymplecticGeometry.StableMap.ThickenedMap.smul_markTerm`: the mark term of `γ • x` for the vector
  `α.val.ρ (γ α) e` is that of `x` for `e`. The perturbation of `α.val.ρ (γ α) e` is `γ α` acting on
  that of `e`, so by `SymplecticGeometry.CurveChart.pullbackIsoDeriv_smul_unfolding_apply` the
  derivative of the pullback along `(w α).smul (γ α)` is that along `w α` at the image of the
  direction under the differential of `mapPosition` for `ε⁻¹`, composed with the derivative of
  `ε⁻¹`; the latter cancels the derivative of `ε` in that of `((γ • x).presentation α).φ`, and the
  former gives the direction of `x` by the previous result.
* `SymplecticGeometry.StableMap.ThickenedMap.smul_markPerturbation`: the mark term of `γ • x` is
  that of `x` composed with the inverse of that equivalence, and
  `SymplecticGeometry.StableMap.ThickenedMap.markPerturbation_eq_smul_comp` is the converse form,
  the mark term of `x` as that of `γ • x` composed with the equivalence, as for the
  frozen term.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.4 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CurveChart.Presentation

open TauCeti TauCeti.NodalGluing

variable {g n ℓ : ℕ} {c : CurveChart g n ℓ} {C : AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) Empty}

/-- **The differential of the arrow of `γ • d`.** For a presentation `d` of a curve in a chart and
an element `γ` of the group of the chart, the real derivative of `(γ • d).φ` at `z` is that of
`d.φ` at `z` followed by the real derivative of `c.fibreIso γ d.b` at `d.φ z`; this is the chain
rule for `d.φ.trans (c.fibreIso γ d.b)`. -/
theorem mfderiv_smul_φ (d : c.Presentation C) (γ : c.Γ) (z : Σ i, C.X i) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (γ • d).φ z =
      ((c.fibreIso γ d.b).toIso.realMFDeriv (d.φ z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) d.φ z) := by
  rw [φ_smul, AuxiliaryIso.mfderiv_trans, Iso.realMFDeriv_def]
  -- `rfl`: `Iso.realMFDeriv` types its codomain as the tangent space at the component point
  -- `(e z).2`, while `mfderiv` on the sigma type uses the tangent space at `e z`. Both are `ℂ`,
  -- so the two sides agree only once `TangentSpace` is unfolded.
  rfl

end CurveChart.Presentation

namespace StableMap

open TauCeti TauCeti.NodalGluing CategoryTheory

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}
  (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) (α : A)

/-- The mark corrections of `γ • x` are those of `x`: they depend only on the map, the markings
and the data, which the action keeps. -/
@[simp]
theorem smul_markCorrection (k : Fin α.val.r) :
    (γ • x).markCorrection α k = x.markCorrection α k :=
  -- The two sides of the definition differ only by fields of `γ • x` that are those of `x`.
  LinearMap.ext fun v ↦
    (markCorrection_apply (γ • x) α k v).trans (markCorrection_apply x α k v).symm

/-- **The differential of `((γ • x).presentation α).φ`.** The real derivative of
`((γ • x).presentation α).φ` at `z` is that of `(x.presentation α).φ` at `z` followed by the real
derivative of `α.val.chart.fibreIso (γ α) (x.presentation α).b` at `(x.presentation α).φ z`; this is
the chain rule for `(x.presentation α).φ.trans (α.val.chart.fibreIso (γ α) (x.presentation α).b)`.
-/
theorem mfderiv_smul_φ (z : Σ i, x.curve.X i) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((γ • x).presentation α).φ z =
      ((α.val.chart.fibreIso (γ α) (x.presentation α).b).toIso.realMFDeriv
          ((x.presentation α).φ z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ z) := by
  rw [smul_presentation]
  exact (x.presentation α).mfderiv_smul_φ (γ α) z

variable [FiniteDimensional ℝ F]

/-- **The motion of the extra marks under the action of the groups of the data.** For a family `γ`
of elements of the groups of the data, the `k`-th entry of the motion of the extra marks of `γ • x`
for a datum `α` is the `k`-th entry of that of `x` moved by the real derivative of
`α.val.chart.fibreIso (γ α) (x.presentation α).b` at the image of the `k`-th extra mark under
`(x.presentation α).φ`. -/
theorem smul_markDirection_apply (ys : Fin α.val.r → M) (k : Fin α.val.r) :
    (γ • x).markDirection α ys k =
      (α.val.chart.fibreIso (γ α) (x.presentation α).b).toIso.realMFDeriv
        ((x.presentation α).φ ((x.presentation α).marking.point (.inr k)))
            (x.markDirection α ys k) := by
  -- The mark correction and the displacement of `γ • x` are those of `x`: they depend only on
  -- the map, the markings and the data, which the action keeps.
  rw [markDirection_apply, markDirection_apply, smul_markCorrection, smul_u]
  -- The marks of `γ • x` are those of `x` (`smul_presentation`), but the point of the derivative
  -- cannot be rewritten, since the vector is typed through it, so the derivatives at the two
  -- points are compared as maps `ℂ →L[ℝ] ℂ` (`mfderiv_congr_point`).
  have hz : ((γ • x).presentation α).marking.point (.inr k) =
      (x.presentation α).marking.point (.inr k) := by
    rw [smul_presentation, CurveChart.Presentation.marking_smul]
  refine (DFunLike.congr_fun (mfderiv_congr_point (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
    (f := ⇑((γ • x).presentation α).φ) hz) _).trans ?_
  rw [hz]
  -- `exact` applies the composite of `mfderiv_smul_φ`: `ContinuousLinearMap.comp_apply` does not
  -- elaborate here, the middle tangent space being `ℂ` only after unfolding `TangentSpace`.
  exact DFunLike.congr_fun (mfderiv_smul_φ γ x α _) _

/-- **The motion of the extra marks of `γ • x`, read over the base point of `x`.** The differential
of `AuxiliaryIso.mapPosition` for the inverse of
`ε = α.val.chart.fibreIso (γ α) (x.presentation α).b`, at the present position of the auxiliary
marks of the fibre over `γ α • (x.presentation α).b`, carries the motion of the extra marks of
`γ • x`, indexed by the auxiliary marks through the permutation of `((γ • x).presentation α).φ`, to
the motion of the extra marks of `x`, indexed through the permutation of `(x.presentation α).φ`. -/
theorem mfderiv_mapPosition_inv_fibreIso_smul_markDirection (ys : Fin α.val.r → M) :
    mfderiv (ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ))
        (ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ))
        (Groupoid.inv (α.val.chart.fibreIso (γ α) (x.presentation α).b)).mapPosition
        ((α.val.chart.fibre (γ α • (x.presentation α).b)).marking.point ∘ Sum.inr)
        ((γ • x).markDirection α ys ∘ ((γ • x).presentation α).φ.perm.symm) =
      x.markDirection α ys ∘ (x.presentation α).φ.perm.symm := by
  set ε := α.val.chart.fibreIso (γ α) (x.presentation α).b
  have h := AuxiliaryIso.mfderiv_mapPosition_groupoid_inv ε
    ((α.val.chart.fibre (x.presentation α).b).marking.point ∘ Sum.inr)
    (x.markDirection α ys ∘ (x.presentation α).φ.perm.symm)
  rw [AuxiliaryIso.mapPosition_point_comp_inr] at h
  refine Eq.trans (congrArg _ (funext fun j ↦ ?_)) h
  obtain ⟨k, rfl⟩ := ((x.presentation α).φ.perm.trans ε.perm).surjective j
  have hk : ((γ • x).presentation α).φ.perm.symm (((x.presentation α).φ.perm.trans ε.perm) k) =
      k := by
    rw [smul_presentation, CurveChart.Presentation.φ_smul, AuxiliaryIso.perm_trans,
        Equiv.symm_apply_apply]
  rw [Function.comp_apply, hk, smul_markDirection_apply, AuxiliaryIso.apply_inr]
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  -- `Equiv.symm_apply_apply` cannot rewrite the label of the point of the derivative of `ε`,
  -- through which the vector is typed, so the derivatives are compared as maps `ℂ →L[ℝ] ℂ`.
  exact ε.toIso.realMFDeriv_congr_point_apply (by rw [Equiv.symm_apply_apply]) _

/-- **The mark terms under the action of the groups of the data.** For a family `γ` of elements of
the groups of the data and a family `w` of unfoldings at the points `(x.presentation α).b`, the mark
term of `γ • x` for the unfoldings `(w α).smul (γ α)`, at the vector `α.val.ρ (γ α) e`, is the mark
term of `x` for `w` at `e`. -/
theorem smul_markTerm (w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b)
    (z : Σ i, x.curve.X i)
    (q : M)
    (ys : Fin α.val.r → M) (e : α.val.E) :
    (γ • x).markTerm (fun α ↦ (w α).smul (γ α)) α z q ys (α.val.ρ (γ α) e) =
      x.markTerm w α z q ys e := by
  set ε := α.val.chart.fibreIso (γ α) (x.presentation α).b
  have hz : ((γ • x).presentation α).φ z = ε.toIso ((x.presentation α).φ z) :=
    (DFunLike.congr_fun ((x.presentation α).φ_smul (γ α)) z).trans
      (by rw [AuxiliaryIso.trans_apply, AuxiliaryIso.coe_toIso])
  rw [markTerm_apply, markTerm_apply, hz, α.val.coe_perturbation_ρ,
    CurveChart.pullbackIsoDeriv_smul_unfolding_apply (w α)
      (α.val.chart.perturbationForms_le_smoothRelativeForms (α.val.perturbation e).property),
    mfderiv_mapPosition_inv_fibreIso_smul_markDirection, mfderiv_smul_φ,
    ← Iso.realMFDeriv_def (Groupoid.inv ε).toIso]
  set P := α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val (w α) ((x.presentation α).φ z) q
    (x.markDirection α ys ∘ (x.presentation α).φ.perm.symm)
  have key : (P.comp ((Groupoid.inv ε).toIso.realMFDeriv (ε.toIso ((x.presentation α).φ z)))).comp
      ((ε.toIso.realMFDeriv ((x.presentation α).φ z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ z)) =
      P.comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ z) :=
    -- Both sides agree pointwise by `AuxiliaryMarkedCurve.realMFDeriv_inv_comp_realMFDeriv`.
    ContinuousLinearMap.ext fun v ↦
      congrArg P
        (DFunLike.congr_fun (AuxiliaryMarkedCurve.realMFDeriv_inv_comp_realMFDeriv ε _) _)
  -- The two sides also differ by the curve and the parameter of `γ • x`, which are those of `x`
  -- by definition (`smul_curve`, `smul_p`); the curve cannot be rewritten, since `z` depends on
  -- it, so the antilinear parts are compared through `congrArg`.
  exact congrArg (fun T : ℂ →L[ℝ] F ↦
    LinearMap.toContinuousLinearMap (complexAntilinearPart _ _ (T : ℂ →ₗ[ℝ] F))) key

variable [T2Space M]

/-- **The mark term under the action of the groups of the data.** For a family `γ` of elements of
the groups of the data and a family `w` of unfoldings at the points `(x.presentation α).b`, the mark
term of `γ • x` for the unfoldings `(w α).smul (γ α)` is that of `x` for `w` read through the
inverse of the action of `γ` on the obstruction spaces, that is, through `α.val.ρ (γ α)⁻¹` on the
factor of each datum `α`. -/
theorem smul_markPerturbation (w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b) :
    (γ • x).markPerturbation (fun α ↦ (w α).smul (γ α)) =
      (x.markPerturbation w).comp
        (((Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ).symm :
          _ →L[ℝ] _) := by
  ext u z : 3
  refine ContinuousLinearMap.ext fun e ↦ ?_
  rw [Perturbation.toFun_comp, ContinuousLinearMap.comp_apply, markPerturbation_toFun_apply,
    markPerturbation_toFun_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← (α.val.ρ).self_inv_apply (γ α) (e α), smul_markTerm, ContinuousLinearEquiv.coe_coe,
    Representation.toContinuousLinearEquiv_symm_apply, Representation.externalPi_apply,
    Pi.inv_apply, smul_presentation, CurveChart.Presentation.marking_smul]

/-- **The mark term of `x` through that of `γ • x`.** For a family `γ` of elements of the groups of
the data and a family `w` of unfoldings at the points `(x.presentation α).b`, the mark term of `x`
for `w` is that of `γ • x` for the unfoldings `(w α).smul (γ α)` read through the action of `γ` on
the obstruction spaces, which sends `x.e` to `(γ • x).e`
(`ThickenedMap.externalPi_toContinuousLinearEquiv_e`). -/
theorem markPerturbation_eq_smul_comp (w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b) :
    x.markPerturbation w = ((γ • x).markPerturbation fun α ↦ (w α).smul (γ α)).comp
      ((Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ : _ →L[ℝ] _) := by
  rw [smul_markPerturbation, Perturbation.comp_comp, ContinuousLinearEquiv.coe_symm_comp_coe,
    Perturbation.comp_id]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
