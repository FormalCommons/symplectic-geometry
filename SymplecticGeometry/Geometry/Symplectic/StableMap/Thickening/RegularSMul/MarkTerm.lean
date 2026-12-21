/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularSMul.Frozen
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularSMul.PullbackIsoDeriv

/-!
# The mark term under the action of the groups of the data

A family `γ : (α : A) → α.val.Γ` of elements of the groups of the data acts on thickened maps:
`γ • x` has the curve, map, parameter and markings of `x`, and its isomorphism `φ α` is that of
`x` followed by the isomorphism of fibres `ε = α.val.chart.fibreIso (γ α) (x.b α)`. A family `w`
of unfoldings at the points `x.b α` is carried to the family `fun α ↦ (w α).smul (γ α)` at the
points `(γ • x).b α = γ α • x.b α`. This file shows that the mark term of `γ • x` for the moved
unfoldings is that of `x` read through the inverse of the continuous linear equivalence
`(Representation.externalPi fun α ↦ α.val.ρ).toContinuousLinearEquiv γ` by which `γ` acts on the
obstruction spaces, which applies `α.val.ρ (γ α)⁻¹` on the factor of each datum `α`, as the
frozen term is in
`SymplecticGeometry.StableMap.ThickenedMap.smul_frozenPerturbation`. This is a step towards the
invariance of the regular locus of the thickened spaces under the action of the groups of the
data ([Pardon2016], Definitions 9.2.4 and 9.2.5).

## Main results

* `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_smul_φ`: the real derivative of
  `(γ • x).φ α` is that of `x.φ α` followed by that of `ε`, the chain rule for
  `(x.φ α).trans ε`; and
  `SymplecticGeometry.StableMap.ThickenedMap.realMFDeriv_inv_fibreIso_comp_realMFDeriv`: the
  derivative of `ε⁻¹` undoes that of `ε`
  (`TauCeti.NodalGluing.Iso.realMFDeriv_symm_comp_realMFDeriv`, read through the inverse of the
  groupoid of auxiliary marked curves).
* `SymplecticGeometry.StableMap.ThickenedMap.smul_markDirection_apply`: each entry of the motion
  of the extra marks of `γ • x` is the corresponding entry for `x` moved by the real derivative of
  `ε` at the image of the mark under `x.φ α`. The mark correction and the displacement of `γ • x`
  are those of `x` (`ThickenedMap.smul_markCorrection`, `ThickenedMap.smul_markDisplacement`),
  since they depend only on the map, the markings and the data; the rest is
  `ThickenedMap.mfderiv_smul_φ`.
* `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_mapPosition_inv_fibreIso_smul_markDirection`:
  the differential of `AuxiliaryIso.mapPosition` for `ε⁻¹` at the present position of the marks
  over `γ α • x.b α` carries the motion of the marks of `γ • x`, indexed by the auxiliary marks
  through the permutation of `(γ • x).φ α`, to the motion of the marks of `x`, indexed through the
  permutation of `x.φ α`. It moves each entry by the derivative of `ε⁻¹`
  (`TauCeti.NodalGluing.AuxiliaryIso.mfderiv_mapPosition_apply`), which undoes the derivative of
  `ε` of the previous result, and permutes the entries by the permutation of `ε`, which undoes
  the permutation of `ε` in that of `(γ • x).φ α`.
* `SymplecticGeometry.StableMap.ThickenedMap.smul_markTerm`: the mark term of `γ • x` for the
  vector `α.val.ρ (γ α) e` is that of `x` for `e`. By
  `SymplecticGeometry.StableMap.Datum.pullbackIsoDeriv_smul_unfolding_apply`, the derivative of
  the pullback along `(w α).smul (γ α)` is that along `w α` at the image of the direction under
  the differential of `mapPosition` for `ε⁻¹`, composed with the derivative of `ε⁻¹`; the latter
  cancels the derivative of `ε` in that of `(γ • x).φ α`, and the former gives the direction of
  `x` by the previous result.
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

/-- **The differential of `(γ • x).φ α`.** The real derivative of `(γ • x).φ α` at `z` is that of
`x.φ α` at `z` followed by the real derivative of `α.val.chart.fibreIso (γ α) (x.b α)` at
`x.φ α z`; this is the chain rule for `(x.φ α).trans (α.val.chart.fibreIso (γ α) (x.b α))`. -/
theorem mfderiv_smul_φ (z : Σ i, x.curve.X i) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((γ • x).φ α) z =
      ((α.val.chart.fibreIso (γ α) (x.b α)).toIso.realMFDeriv (x.φ α z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z) := by
  set ε := α.val.chart.fibreIso (γ α) (x.b α)
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z := by
    simpa only [AuxiliaryIso.coe_toIso] using (x.φ α).toIso.mdifferentiableAt_real z
  have hc : ⇑((γ • x).φ α) = ε.toIso ∘ x.φ α := funext fun z ↦ by
    rw [smul_φ, AuxiliaryIso.trans_apply, Function.comp_apply, AuxiliaryIso.coe_toIso]
  rw [hc, Iso.realMFDeriv_def]
  exact mfderiv_comp z (ε.toIso.mdifferentiableAt_real _) hφ

/-- The real derivative of the inverse of `ε = α.val.chart.fibreIso (γ α) (x.b α)` at `ε w`,
composed with the real derivative of `ε` at `w`, is the identity. -/
theorem realMFDeriv_inv_fibreIso_comp_realMFDeriv
    (w : Σ i, (α.val.chart.fibre (x.b α)).X i) :
    ((Groupoid.inv (α.val.chart.fibreIso (γ α) (x.b α))).toIso.realMFDeriv
        ((α.val.chart.fibreIso (γ α) (x.b α)).toIso w)).comp
      ((α.val.chart.fibreIso (γ α) (x.b α)).toIso.realMFDeriv w) = ContinuousLinearMap.id ℝ _ := by
  rw [AuxiliaryMarkedCurve.inv_def, AuxiliaryIso.toIso_symm]
  exact Iso.realMFDeriv_symm_comp_realMFDeriv _ w

variable [FiniteDimensional ℝ F]

/-- The displacements from the extra marks of `γ • x` are those of `x`, since the action keeps
the map and the markings. -/
@[simp]
theorem smul_markDisplacement (k : Fin α.val.r) :
    (γ • x).markDisplacement α k = x.markDisplacement α k :=
  markDisplacement_eq_of_u_eq (by rw [smul_u, smul_marking])

/-- **The motion of the extra marks under the action of the groups of the data.** For a family
`γ` of elements of the groups of the data, the `k`-th entry of the motion of the extra marks of
`γ • x` for a datum `α` is the `k`-th entry of that of `x` moved by the real derivative of
`α.val.chart.fibreIso (γ α) (x.b α)` at the image of the `k`-th extra mark under `x.φ α`. -/
theorem smul_markDirection_apply (ys : Fin α.val.r → M) (k : Fin α.val.r) :
    (γ • x).markDirection α ys k =
      (α.val.chart.fibreIso (γ α) (x.b α)).toIso.realMFDeriv
        (x.φ α ((x.marking α).point (.inr k))) (x.markDirection α ys k) := by
  -- The mark correction and the displacement of `γ • x` are those of `x`: they depend only on
  -- the map, the markings and the data, which the action keeps.
  rw [markDirection_apply, markDirection_apply, smul_markCorrection, smul_markDisplacement]
  -- The marks of `γ • x` are those of `x` (`smul_marking`), which `exact` sees by unfolding:
  -- the point of the derivative cannot be rewritten, since the vector is typed through it.
  exact DFunLike.congr_fun (mfderiv_smul_φ γ x α _) _

/-- **The motion of the extra marks of `γ • x`, read over the base point of `x`.** The
differential of `AuxiliaryIso.mapPosition` for the inverse of
`ε = α.val.chart.fibreIso (γ α) (x.b α)`, at the present position of the auxiliary marks of the
fibre over `γ α • x.b α`, carries the motion of the extra marks of `γ • x`, indexed by the
auxiliary marks through the permutation of `(γ • x).φ α`, to the motion of the extra marks of
`x`, indexed through the permutation of `x.φ α`. -/
theorem mfderiv_mapPosition_inv_fibreIso_smul_markDirection (ys : Fin α.val.r → M) :
    mfderiv (ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ))
        (ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ))
        (Groupoid.inv (α.val.chart.fibreIso (γ α) (x.b α))).mapPosition
        ((α.val.chart.fibre (γ α • x.b α)).marking.point ∘ Sum.inr)
        ((γ • x).markDirection α ys ∘ ((γ • x).φ α).perm.symm) =
      x.markDirection α ys ∘ (x.φ α).perm.symm := by
  set ε := α.val.chart.fibreIso (γ α) (x.b α)
  funext j
  obtain ⟨k, rfl⟩ := (x.φ α).perm.surjective j
  have hperm : (Groupoid.inv ε).perm.symm ((x.φ α).perm k) = ε.perm ((x.φ α).perm k) := by
    rw [AuxiliaryMarkedCurve.inv_def, AuxiliaryIso.perm_symm, Equiv.symm_symm]
  have hk : ((γ • x).φ α).perm.symm (ε.perm ((x.φ α).perm k)) = k := by
    rw [smul_φ, AuxiliaryIso.perm_trans, Equiv.symm_apply_eq, Equiv.trans_apply]
  have hpt : (α.val.chart.fibre (γ α • x.b α)).marking.point (.inr (ε.perm ((x.φ α).perm k))) =
      ε.toIso (x.φ α ((x.marking α).point (.inr k))) := by
    rw [AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_inr, AuxiliaryIso.apply_inr]
  rw [AuxiliaryIso.mfderiv_mapPosition_apply, hperm]
  simp only [Function.comp_apply, hk, Equiv.symm_apply_apply]
  rw [smul_markDirection_apply, hpt]
  have h := DFunLike.congr_fun (realMFDeriv_inv_fibreIso_comp_realMFDeriv γ x α
    (x.φ α ((x.marking α).point (.inr k)))) (x.markDirection α ys k)
  rw [Iso.realMFDeriv_def (e := (Groupoid.inv ε).toIso),
    AuxiliaryIso.coe_toIso (Groupoid.inv ε)] at h
  -- `h` is the goal with the composite of the two derivatives applied to the vector.
  exact h

/-- **The mark terms under the action of the groups of the data.** For a family `γ` of elements
of the groups of the data and a family `w` of unfoldings at the points `x.b α`, the mark term of
`γ • x` for the unfoldings `(w α).smul (γ α)`, at the vector `α.val.ρ (γ α) e`, is the mark term
of `x` for `w` at `e`. -/
theorem smul_markTerm (w : ∀ α : A, α.val.chart.Unfolding (x.b α)) (z : Σ i, x.curve.X i)
    (q : M)
    (ys : Fin α.val.r → M) (e : α.val.E) :
    (γ • x).markTerm (fun α ↦ (w α).smul (γ α)) α z q ys (α.val.ρ (γ α) e) =
      x.markTerm w α z q ys e := by
  set ε := α.val.chart.fibreIso (γ α) (x.b α)
  have hz : (γ • x).φ α z = ε.toIso (x.φ α z) := by
    rw [smul_φ, AuxiliaryIso.trans_apply, AuxiliaryIso.coe_toIso]
  rw [markTerm_apply, markTerm_apply, hz, Datum.pullbackIsoDeriv_smul_unfolding_apply,
    mfderiv_mapPosition_inv_fibreIso_smul_markDirection, mfderiv_smul_φ,
    ← Iso.realMFDeriv_def (Groupoid.inv ε).toIso]
  set P := α.val.pullbackIsoDeriv e (w α) (x.φ α z) q (x.markDirection α ys ∘ (x.φ α).perm.symm)
  have key : (ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
      ((ε.toIso.realMFDeriv (x.φ α z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z))
      (P.comp ((Groupoid.inv ε).toIso.realMFDeriv (ε.toIso (x.φ α z)))) =
      (ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z) P :=
    -- Both sides are composites of linear maps, which agree pointwise by
    -- `realMFDeriv_inv_fibreIso_comp_realMFDeriv`; the lemmas `flip_apply`, `compL_apply` and
    -- `comp_apply` do not rewrite here, since the derivatives are typed through tangent spaces
    -- that are `ℂ` only after unfolding `TangentSpace`.
    ContinuousLinearMap.ext fun v ↦
      congrArg P (DFunLike.congr_fun (realMFDeriv_inv_fibreIso_comp_realMFDeriv γ x α _) _)
  -- The two sides also differ by the curve and the parameter of `γ • x`, which are those of `x`
  -- by definition (`smul_curve`, `smul_p`); the curve cannot be rewritten, since `z` depends on
  -- it, so the antilinear parts are compared through `congrArg`.
  exact congrArg (fun T : ℂ →L[ℝ] F ↦
    LinearMap.toContinuousLinearMap (complexAntilinearPart _ _ (T : ℂ →ₗ[ℝ] F))) key

variable [T2Space M]

/-- **The mark term under the action of the groups of the data.** For a family `γ` of elements
of the groups of the data and a family `w` of unfoldings at the points `x.b α`, the mark term of
`γ • x` for the unfoldings `(w α).smul (γ α)` is that of `x` for `w` read through the inverse of
the action of `γ` on the obstruction spaces, that is, through `α.val.ρ (γ α)⁻¹` on the factor
of each datum `α`. -/
theorem smul_markPerturbation (w : ∀ α : A, α.val.chart.Unfolding (x.b α)) :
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
    Pi.inv_apply, smul_marking]

/-- **The mark term of `x` through that of `γ • x`.** For a family `γ` of elements of the groups
of the data and a family `w` of unfoldings at the points `x.b α`, the mark term of `x` for `w` is
that of `γ • x` for the unfoldings `(w α).smul (γ α)` read through the action of `γ` on the
obstruction spaces, which sends `x.e` to `(γ • x).e`
(`ThickenedMap.externalPi_toContinuousLinearEquiv_e`). -/
theorem markPerturbation_eq_smul_comp (w : ∀ α : A, α.val.chart.Unfolding (x.b α)) :
    x.markPerturbation w = ((γ • x).markPerturbation fun α ↦ (w α).smul (γ α)).comp
      ((Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ : _ →L[ℝ] _) := by
  rw [smul_markPerturbation, Perturbation.comp_comp, ContinuousLinearEquiv.coe_symm_comp_coe,
    Perturbation.comp_id]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
