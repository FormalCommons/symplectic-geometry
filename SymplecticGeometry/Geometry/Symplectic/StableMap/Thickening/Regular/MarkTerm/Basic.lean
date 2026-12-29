/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
public import SymplecticGeometry.Geometry.Manifold.ChartDisplacement
public import
    SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MovingPullback.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackIsoDeriv
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart

/-!
# The regular locus of the thickened spaces: the mark term

This file has the mark term of a thickened map and the perturbation term that the regular locus of
the thickened spaces of stable maps uses ([Pardon2016], Definition 9.2.5), the frozen term of
`Thickening/Regular/Basic.lean` plus the mark term, and shows that the followed marks of
`Thickening/Regular/MovingPullback/Basic.lean` move to first order as the mark term says.

The regular locus uses, in place of the moving term, a perturbation term that depends on the map
`u` only through `u z` and its values at the extra marks, and has the moving term's first-order
behaviour at `x.u`:

* `SymplecticGeometry.StableMap.ThickenedMap.markDirection x α ys`: for values `ys k` of a map at
  the extra marks `x_k` of `α`, the motion of the auxiliary marks of the curve over
  `(x.presentation α).b`. The displacement of `ys k` from `x.u x_k`, read in the extended chart of
  `M` at `x.u x_k` and cut off there by a `SmoothBumpFunction`
  (`SymplecticGeometry.chartDisplacement`), is sent to the tangent space of the curve at `x_k` by
  minus the inverse of the transversality isomorphism (`ThickenedMap.markCorrection`, from
  `IsTransverse.mfderivEquivQuotient`), so that the moved mark stays on the divisor to first order
  (`ThickenedMap.mfderiv_markCorrection_add_mem_range`), and then carried by the differential of
  `(x.presentation α).φ`. It is smooth in `ys` and vanishes at the values of `x.u`
  (`ThickenedMap.contMDiff_markDirection`, `ThickenedMap.contMDiff_markDirection_comp`,
  `ThickenedMap.markDirection_u`). Its entries are indexed by the extra marks: the `k`-th one is a
  tangent vector at the auxiliary mark `(x.presentation α).φ.perm k` of the fibre.
* `SymplecticGeometry.StableMap.ThickenedMap.markTermIn x w α z y d`: the linear map sending `e` to
  the antilinear part, for `Jfam x.p` at `y`, of the derivative in the marks of the pullback
  (`CurveChart.pullbackIsoDeriv`) at `(x.presentation α).φ z`, for the constant map with value `y`,
  in a direction `d` of the auxiliary marks, composed with the differential of
  `(x.presentation α).φ` at `z`; linear in `d`. The last two steps form the continuous linear map
  `ThickenedMap.antilinearPartComp x α z y`.
* `SymplecticGeometry.StableMap.ThickenedMap.markTerm x w α z y ys`: `markTermIn` in the direction
  `markDirection x α ys ∘ (x.presentation α).φ.perm.symm`, whose `j`-th entry is the one of the
  extra mark that `(x.presentation α).φ` carries to the `j`-th auxiliary mark of the fibre, the mark
  that `CurveChart.pullbackIsoDeriv` moves in its `j`-th entry. These are multipoint terms
  (`ThickenedMap.isMultipointTerm_markTerm`), by the smoothness of the derivative in the target
  point.
* `SymplecticGeometry.StableMap.ThickenedMap.markPerturbation x w`: the mark term, the sum over the
  data `α` of the perturbation terms of these (`Perturbation.ofMultipointLinear`), each read on
  the `α`-th parameter, at the extra marks of `α`. It vanishes at `u = x.u`
  (`ThickenedMap.markPerturbation_toFun_u`).
* `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation x w`: the frozen term plus the mark
  term. At `u = x.u` it is the frozen term, so the thickened equation holds for it
  (`ThickenedMap.regPerturbation_toFun_u`,
  `ThickenedMap.delbar_add_regPerturbation_eq_zero`).

The first terms depend only on the smooth nodal map, the structure, the presentation at `α` and the
unfolding there: `SmoothNodalMap.markCorrection`, `SmoothNodalMap.antilinearPartComp`,
`SmoothNodalMap.markTermIn`, `SmoothNodalMap.markDirection` and `SmoothNodalMap.markTerm` are
these terms as functions of a presentation `q` and an unfolding at `q.b`, and those of a thickened
map are their values at `x.presentation α` (`ThickenedMap.markCorrection_def`,
`ThickenedMap.markDirection_def`, `ThickenedMap.markTerm_eq`). Thickened maps that agree on these
data therefore have the same terms (`Thickening/Regular/MarkTerm/Congr.lean`).
The followed marks move smoothly, and to first order as the mark term moves the auxiliary marks:
along a smooth family `u` with `u 0 = x.u`, the `k`-th followed mark of `u t` is, for `t` near `0`,
a point `ζ t` that is smooth in `t`, and the derivative of `ζ` at `0` is the correction of the
derivative of the displacement of `u t x_k`
(`ThickenedMap.exists_contMDiffAt_followedMarks_eq_markCorrection`). The continuation lemma keeps
`u t (ζ t)` on the divisor to first order, and the mark correction is the only motion that does
(`ThickenedMap.eq_markCorrection_of_mfderiv_add_mem`, through
`SymplecticGeometry.StableMap.IsTransverse.eq_neg_mfderivEquivQuotient_symm_mk_of_add_mem`); the
displacement has the identity as derivative at the mark
(`SymplecticGeometry.hasMFDerivAt_chartDisplacement`), so along `u` it has the derivative of
`t ↦ u t x_k` (`SymplecticGeometry.hasMFDerivAt_chartDisplacement_comp`). The derivative of
`markDirection` along `u`, with its entries reindexed, is entrywise `markDirectionL` after the
derivative of the displacement (`ThickenedMap.hasMFDerivAt_markDirection_comp`); given `u 0 = x.u`,
its value on the unit vector is the tuple whose `j`-th entry is `markDirectionL` at `σ j` applied to
the variation of `u` (`SymplecticGeometry.StableMap.variation`) at the extra mark `x_(σ j)`
(`ThickenedMap.mfderiv_markDirection_comp_apply_one`). Carried to the fibre by
`(x.presentation α).φ`, the tuple of followed marks, as a position of the auxiliary marks of the
fibre, then has at `0` the derivative of `markDirection` at the values of `u t` at the extra marks,
with the entries reindexed by the permutation of `(x.presentation α).φ`, since `mapPosition` puts
the image of the `k`-th mark at the place `(x.presentation α).φ.perm k`
(`ThickenedMap.exists_hasMFDerivAt_mapPosition_followedMarks`, an instance of
`CurveChart.Unfolding.exists_hasMFDerivAt_mapPosition_followedMarks`, which applies the chain rule
`TauCeti.NodalGluing.AuxiliaryIso.hasMFDerivAt_mapPosition_comp`). This reindexed tuple is the
direction in which the mark term moves the auxiliary marks of the fibre.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1, Definitions 9.2.3 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

open CurveChart.Unfolding (eq_followedMarks followedMarks)

namespace StableMap

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace SmoothNodalMap

/-! ### The terms as functions of a presentation

The mark corrections, the motion of the extra marks and the mark terms of a thickened map depend
only on its smooth nodal map, its structure, its presentation at a datum and an unfolding there.
They are defined here as functions of these, and those of a thickened map are their values at its
presentations, so that two thickened maps with the same such data have the same terms. -/

section Presented

variable {β : secondHomology M} (f : SmoothNodalMap I M g n β) {a : Datum I M g n}
/-- **The correction of the `k`-th extra mark** of a presentation `q` at a datum `a`, for a map
transverse to the divisor of `a` that sends the extra marks of `q` into it: minus the inverse of the
transversality isomorphism at that mark (`IsTransverse.mfderivEquivQuotient`), after the quotient
map. It is `ThickenedMap.markCorrection` at the presentations of a thickened map. -/
def markCorrection (ht : IsTransverse f.curve.marking f.u a.divisor)
    (q : a.chart.Presentation f.curve)
    (hq : ∀ k, f.u (q.marking.point (.inr k)) ∈ a.divisor.carrier) (k : Fin a.r) : F →ₗ[ℝ] ℂ :=
  -((ht.mfderivEquivQuotient a.divisor.exists_parametrization.choose_spec.1
      (a.divisor.exists_choose_ι_eq_of_mem (hq k)).choose_spec).symm.toLinearMap ∘ₗ
      Submodule.mkQ _ : F →ₗ[ℝ] ℂ)

variable (J : SmoothAlmostComplexStructure I M) (ht : IsTransverse f.curve.marking f.u a.divisor)
  (q : a.chart.Presentation f.curve)
  (hq : ∀ k, f.u (q.marking.point (.inr k)) ∈ a.divisor.carrier)

/-- The correction of an extra mark: the image of a vector `v` of the tangent space of `M` under
minus the inverse of the transversality isomorphism, applied to the class of `v`. -/
theorem markCorrection_apply (k : Fin a.r) (v : TangentSpace I (f.u (q.marking.point (.inr k)))) :
    f.markCorrection ht q hq k v = -(ht.mfderivEquivQuotient
      a.divisor.exists_parametrization.choose_spec.1
      (a.divisor.exists_choose_ι_eq_of_mem (hq k)).choose_spec).symm (Submodule.Quotient.mk v) :=
  (rfl)

/-- **The motion of an extra mark keeps it on the divisor to first order**: for a displacement `v`
of the image under `f.u` of the `k`-th extra mark `q_k` of `q`, the differential of `f.u` at `q_k`
applied to the correction of `v`, plus `v`, is tangent to the divisor of `a`: it lies in the range
of the differential of the chosen parametrization at a preimage of `f.u q_k`. -/
theorem mfderiv_markCorrection_add_mem_range (k : Fin a.r)
    (v : TangentSpace I (f.u (q.marking.point (.inr k)))) :
    mfderiv 𝓘(ℝ, ℂ) I f.u (q.marking.point (.inr k)) (f.markCorrection ht q hq k v) + v ∈
      (mfderiv a.divisor.exists_parametrization.choose.J I
        a.divisor.exists_parametrization.choose.ι
        (a.divisor.exists_choose_ι_eq_of_mem (hq k)).choose).range := by
  rw [markCorrection_apply, map_neg, neg_add_eq_sub, ← neg_sub]
  exact Submodule.neg_mem _ <| ht.mfderiv_mfderivEquivQuotient_symm_mk_sub_mem_range _ _ v

/-- **The mark correction is the only such motion**: a tangent vector `c` of the curve at the
`k`-th extra mark `q_k` of `q` whose image under the differential of `f.u` at `q_k`, plus a
displacement `v` of `f.u q_k`, is tangent to the divisor of `a` is the correction of `v`. -/
theorem eq_markCorrection_of_mfderiv_add_mem (k : Fin a.r) {c : ℂ}
    {v : TangentSpace I (f.u (q.marking.point (.inr k)))}
    (h : mfderiv 𝓘(ℝ, ℂ) I f.u (q.marking.point (.inr k)) c + v ∈
      (mfderiv a.divisor.exists_parametrization.choose.J I
        a.divisor.exists_parametrization.choose.ι
        (a.divisor.exists_choose_ι_eq_of_mem (hq k)).choose).range) :
    c = f.markCorrection ht q hq k v :=
  (ht.eq_neg_mfderivEquivQuotient_symm_mk_of_add_mem _ _ h).trans
    (f.markCorrection_apply ht q hq k v).symm

/-- **The antilinear part after the differential of `q.φ`**, for a structure `J` on `M`, a point `z`
and a target point `y`: the continuous real linear map sending `T : ℂ →L[ℝ] F` to the antilinear
part, for the structure of the curve at `z` and `J` at `y`, of `T` composed with the differential of
`q.φ` at `z` (`SmoothNodalMap.antilinearPartComp_apply`). It is `ThickenedMap.antilinearPartComp`
at the presentations of a thickened map. -/
def antilinearPartComp (J : SmoothAlmostComplexStructure I M) (q : a.chart.Presentation f.curve)
    (z : Σ i, f.curve.X i) (y : M) : (ℂ →L[ℝ] F) →L[ℝ] ℂ →L[ℝ] F :=
  complexAntilinearPartContinuousLinearMap (V := ℂ) (W := F)
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (f.curve.X z.1)).toEndomorphism z.2)
    (J.toEndomorphism y) ∘L
    (ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q.φ z)

theorem antilinearPartComp_def (z : Σ i, f.curve.X i) (y : M) :
    f.antilinearPartComp J q z y =
      complexAntilinearPartContinuousLinearMap (V := ℂ) (W := F)
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (f.curve.X z.1)).toEndomorphism z.2)
        (J.toEndomorphism y) ∘L
      (ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q.φ z) :=
  (rfl)

/-- The antilinear part after the differential of `q.φ`, applied to `T`, is the antilinear part of
`T.comp` that differential. -/
theorem antilinearPartComp_apply (z : Σ i, f.curve.X i) (y : M) (T : ℂ →L[ℝ] F) :
    f.antilinearPartComp J q z y T = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (f.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      (J.almostComplexStructureAt y).toLinearMap
      ((T.comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q.φ z) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] F) :
        TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] F)) := by
  rw [antilinearPartComp_def]
  refine (congrArg (complexAntilinearPartContinuousLinearMap _ _)
    (ContinuousLinearMap.compL_flip_apply _ _)).trans ?_
  exact J.complexAntilinearPartContinuousLinearMap_toEndomorphism_apply _ z.2 y _

/-- **The mark terms in a given direction** for a structure `J`, a presentation `q` at a datum `a`
and an unfolding `w` of the chart of `a` at `q.b`: for a point `z`, a target point `y`, a direction
`d` of the auxiliary marks and a vector `e`, the antilinear part after the differential of `q.φ`
(`SmoothNodalMap.antilinearPartComp`) of the derivative in the marks along `d` of the pullback of
the perturbation of `e` (`CurveChart.pullbackIsoDeriv`) at `q.φ z`, for the constant map with value
`y`. It is `ThickenedMap.markTermIn` at the presentations of a thickened map. -/
def markTermIn (J : SmoothAlmostComplexStructure I M) (q : a.chart.Presentation f.curve)
    (w : a.chart.Unfolding q.b) (z : Σ i, f.curve.X i) (y : M) :
    (Fin a.r → ℂ) →ₗ[ℝ] a.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y :=
  (((ContinuousLinearMap.coeLM ℝ).comp
      (a.chart.pullbackIsoDerivₗ I w (q.φ z) y ∘ₗ
      Submodule.inclusion a.chart.perturbationForms_le_smoothRelativeForms ∘ₗ
      a.perturbation)).flip).compr₂ (f.antilinearPartComp J q z y).toLinearMap

variable (w : a.chart.Unfolding q.b)

theorem markTermIn_def (z : Σ i, f.curve.X i) (y : M) : f.markTermIn J q w z y =
    (((ContinuousLinearMap.coeLM ℝ).comp
        (a.chart.pullbackIsoDerivₗ I w (q.φ z) y ∘ₗ
      Submodule.inclusion a.chart.perturbationForms_le_smoothRelativeForms ∘ₗ
      a.perturbation)).flip).compr₂ (f.antilinearPartComp J q z y).toLinearMap :=
  (rfl)

/-- The value of the mark terms in a given direction is the antilinear part after the differential
of `q.φ` of the derivative in the marks of the pullback. -/
theorem markTermIn_apply_eq_antilinearPartComp (z : Σ i, f.curve.X i) (y : M) (d : Fin a.r → ℂ)
    (e : a.E) :
    f.markTermIn J q w z y d e = f.antilinearPartComp J q z y
      (a.chart.pullbackIsoDeriv (a.perturbation e).val w (q.φ z) y d) := by
  rw [markTermIn_def]
  -- `antilinearPartComp` has values in `ℂ →L[ℝ] F`, and `markTermIn` in the same maps typed by
  -- tangent spaces, whose instances differ, so `simp` cannot rewrite with `compr₂_apply`; the
  -- value of the `compr₂` of the flip is matched with that of `antilinearPartComp` by `trans`.
  refine (congrFun (ContinuousLinearMap.coe_coe (f.antilinearPartComp J q z y))
    (a.chart.pullbackIsoDerivₗ I w (q.φ z) y (Submodule.inclusion
      a.chart.perturbationForms_le_smoothRelativeForms (a.perturbation e)) d)).trans ?_
  rw [CurveChart.pullbackIsoDerivₗ_apply, Submodule.coe_inclusion]

/-- The value of the mark terms in a given direction, unbundled. -/
theorem markTermIn_apply (z : Σ i, f.curve.X i) (y : M) (d : Fin a.r → ℂ) (e : a.E) :
    f.markTermIn J q w z y d e = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (f.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      (J.almostComplexStructureAt y).toLinearMap
      (((a.chart.pullbackIsoDeriv (a.perturbation e).val w (q.φ z) y d).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q.φ z) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] F) :
          TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] F)) :=
  (f.markTermIn_apply_eq_antilinearPartComp J q w z y d e).trans
    (f.antilinearPartComp_apply J q z y _)

variable [FiniteDimensional ℝ F]

/-- **The motion of the extra marks** of a presentation `q` at a datum `a`, for values `ys k` of a
map at its extra marks: the tuple whose `k`-th entry is the correction
(`SmoothNodalMap.markCorrection`) of the displacement of `ys k` from the image of the `k`-th extra
mark (`SymplecticGeometry.chartDisplacement`), carried by the differential of `q.φ`. It is
`ThickenedMap.markDirection` at the presentations of a thickened map. -/
def markDirection (ht : IsTransverse f.curve.marking f.u a.divisor)
    (q : a.chart.Presentation f.curve)
    (hq : ∀ k, f.u (q.marking.point (.inr k)) ∈ a.divisor.carrier) (ys : Fin a.r → M) :
    Fin a.r → ℂ := fun k ↦
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q.φ (q.marking.point (.inr k))
    (f.markCorrection ht q hq k (chartDisplacement I (f.u (q.marking.point (.inr k))) (ys k)))

theorem markDirection_apply (ys : Fin a.r → M) (k : Fin a.r) :
    f.markDirection ht q hq ys k = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q.φ (q.marking.point (.inr k))
      (f.markCorrection ht q hq k (chartDisplacement I (f.u (q.marking.point (.inr k))) (ys k))) :=
  (rfl)

/-- **The mark terms** of a presentation `q` at a datum `a`, for a structure `J` and an unfolding
`w` of the chart of `a` at `q.b`, at values `ys` at the extra marks: `SmoothNodalMap.markTermIn` in
the direction of the motion of the extra marks (`SmoothNodalMap.markDirection`), reindexed by the
inverse of the permutation of `q.φ`. It is `ThickenedMap.markTerm` at the presentations of a
thickened map. -/
def markTerm (J : SmoothAlmostComplexStructure I M)
    (ht : IsTransverse f.curve.marking f.u a.divisor)
    (q : a.chart.Presentation f.curve)
    (hq : ∀ k, f.u (q.marking.point (.inr k)) ∈ a.divisor.carrier) (w : a.chart.Unfolding q.b)
    (z : Σ i, f.curve.X i) (y : M) (ys : Fin a.r → M) :
    a.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y :=
  f.markTermIn J q w z y (f.markDirection ht q hq ys ∘ q.φ.perm.symm)

theorem markTerm_def (z : Σ i, f.curve.X i) (y : M) (ys : Fin a.r → M) :
    f.markTerm J ht q hq w z y ys =
      f.markTermIn J q w z y (f.markDirection ht q hq ys ∘ q.φ.perm.symm) :=
  (rfl)

theorem markTerm_apply (z : Σ i, f.curve.X i) (y : M) (ys : Fin a.r → M) (e : a.E) :
    f.markTerm J ht q hq w z y ys e = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (f.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      (J.almostComplexStructureAt y).toLinearMap
      (((a.chart.pullbackIsoDeriv (a.perturbation e).val w (q.φ z) y
          (f.markDirection ht q hq ys ∘ q.φ.perm.symm)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q.φ z) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] F) :
          TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] F)) := by
  rw [markTerm_def, markTermIn_apply]

end Presented

end SmoothNodalMap

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} (x : ThickenedMap Jfam β A)

/-! ### The mark term and the perturbation of the regular locus -/

section MarkTerm

variable (w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b) (α : A)

/-- **The correction of the `k`-th extra mark** of a datum `α`: minus the inverse of the
transversality isomorphism at that mark (`IsTransverse.mfderivEquivQuotient`), after the quotient
map, a real linear map from the tangent space of `M` at the image `x.u x_k` of the mark to the
tangent space of the curve at `x_k`. For a displacement `v` of `x.u x_k`, the differential of
`x.u` at `x_k` applied to the correction of `v`, plus `v`, is tangent to the divisor
(`ThickenedMap.mfderiv_markCorrection_add_mem_range`). -/
def markCorrection : Fin α.val.r → F →ₗ[ℝ] ℂ :=
  x.toSmoothNodalMap.markCorrection (x.isTransverse α) (x.presentation α)
    (x.u_marking_inr_mem_carrier α)

theorem markCorrection_def : x.markCorrection α = x.toSmoothNodalMap.markCorrection
    (x.isTransverse α) (x.presentation α) (x.u_marking_inr_mem_carrier α) :=
  (rfl)

/-- The correction of an extra mark: the image of a vector `v` of the tangent space of `M` under
minus the inverse of the transversality isomorphism, applied to the class of `v`. -/
theorem markCorrection_apply (k : Fin α.val.r)
    (v : TangentSpace I (x.u ((x.presentation α).marking.point (.inr k)))) :
    x.markCorrection α k v = -((x.isTransverse α).mfderivEquivQuotient
      α.val.divisor.exists_parametrization.choose_spec.1
      (x.u_marking_inr_mem_range α k).choose_spec).symm (Submodule.Quotient.mk v) := by
  rw [markCorrection_def]
  exact x.toSmoothNodalMap.markCorrection_apply _ _ _ k v

/-- **The motion of an extra mark keeps it on the divisor to first order**: for a displacement `v`
of the image `x.u x_k` of the `k`-th extra mark, the differential of `x.u` at `x_k` applied to the
correction of `v`, plus `v`, is tangent to the divisor of `α`: it lies in the range of the
differential of the chosen parametrization at a preimage of `x.u x_k`. -/
theorem mfderiv_markCorrection_add_mem_range (k : Fin α.val.r)
    (v : TangentSpace I (x.u ((x.presentation α).marking.point (.inr k)))) :
    mfderiv 𝓘(ℝ, ℂ) I x.u ((x.presentation α).marking.point (.inr k)) (x.markCorrection α k v) + v ∈
      (mfderiv α.val.divisor.exists_parametrization.choose.J I
        α.val.divisor.exists_parametrization.choose.ι
        (x.u_marking_inr_mem_range α k).choose).range := by
  rw [markCorrection_def]
  exact x.toSmoothNodalMap.mfderiv_markCorrection_add_mem_range _ _ _ k v

/-- **The mark correction is the only such motion**: a tangent vector `a` of the curve at the
`k`-th extra mark `x_k` whose image under the differential of `x.u` at `x_k`, plus a displacement
`v` of `x.u x_k`, is tangent to the divisor of `α` is the correction of `v`. -/
theorem eq_markCorrection_of_mfderiv_add_mem (k : Fin α.val.r) {a : ℂ}
    {v : TangentSpace I (x.u ((x.presentation α).marking.point (.inr k)))}
    (h : mfderiv 𝓘(ℝ, ℂ) I x.u ((x.presentation α).marking.point (.inr k)) a + v ∈
      (mfderiv α.val.divisor.exists_parametrization.choose.J I
        α.val.divisor.exists_parametrization.choose.ι
        (x.u_marking_inr_mem_range α k).choose).range) :
    a = x.markCorrection α k v := by
  rw [markCorrection_def]
  exact x.toSmoothNodalMap.eq_markCorrection_of_mfderiv_add_mem _ _ _ k h

/-- **The antilinear part after the differential of `(x.presentation α).φ`**: for a point `z` and a
target point `y`, the continuous real linear map sending `T : ℂ →L[ℝ] F` to the antilinear part, for
the structure of the curve at `z` and `Jfam x.p` at `y`, of `T` composed with the differential of
`(x.presentation α).φ` at `z` (`ThickenedMap.antilinearPartComp_apply`). -/
def antilinearPartComp (z : Σ i, x.curve.X i) (y : M) : (ℂ →L[ℝ] F) →L[ℝ] ℂ →L[ℝ] F :=
  x.toSmoothNodalMap.antilinearPartComp (Jfam x.p) (x.presentation α) z y

/-- The antilinear part after the differential of `(x.presentation α).φ` is that of the
presentation (`SmoothNodalMap.antilinearPartComp`). -/
theorem antilinearPartComp_eq : x.antilinearPartComp α =
    x.toSmoothNodalMap.antilinearPartComp (Jfam x.p) (x.presentation α) :=
  (rfl)

theorem antilinearPartComp_def (z : Σ i, x.curve.X i) (y : M) :
    x.antilinearPartComp α z y =
      complexAntilinearPartContinuousLinearMap (V := ℂ) (W := F)
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).toEndomorphism z.2)
        ((Jfam x.p).toEndomorphism y) ∘L
      (ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ z) := by
  rw [antilinearPartComp_eq, SmoothNodalMap.antilinearPartComp_def]

/-- The antilinear part after the differential of `(x.presentation α).φ`, applied to `T`, is the
antilinear part of `T.comp` that differential. -/
theorem antilinearPartComp_apply (z : Σ i, x.curve.X i) (y : M) (T : ℂ →L[ℝ] F) :
    x.antilinearPartComp α z y T = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt y).toLinearMap
      ((T.comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ z) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ]
          F) : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] F)) := by
  rw [antilinearPartComp_eq, SmoothNodalMap.antilinearPartComp_apply]

/-- **The mark terms of a datum in a given direction**: for a point `z`, a target point `y`, a
direction `d` of the auxiliary marks of the curve over `(x.presentation α).b` and a vector `e`, the
antilinear part, for the structure of the curve at `z` and `Jfam x.p` at `y`, of the derivative in
the marks along `d` of the pullback of the perturbation of `e` (`CurveChart.pullbackIsoDeriv`) at
`(x.presentation α).φ z`, for the constant map with value `y`, composed with the differential of
`(x.presentation α).φ` at `z` (`ThickenedMap.antilinearPartComp`). -/
def markTermIn (z : Σ i, x.curve.X i) (y : M) :
    (Fin α.val.r → ℂ) →ₗ[ℝ] α.val.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y :=
  x.toSmoothNodalMap.markTermIn (Jfam x.p) (x.presentation α) (w α) z y

/-- The mark terms of a datum in a given direction are those of its presentation
(`SmoothNodalMap.markTermIn`). -/
theorem markTermIn_eq : x.markTermIn w α =
    x.toSmoothNodalMap.markTermIn (Jfam x.p) (x.presentation α) (w α) :=
  (rfl)

theorem markTermIn_def (z : Σ i, x.curve.X i) (y : M) : x.markTermIn w α z y =
    (((ContinuousLinearMap.coeLM ℝ).comp
        (α.val.chart.pullbackIsoDerivₗ I (w α) ((x.presentation α).φ z) y ∘ₗ
      Submodule.inclusion α.val.chart.perturbationForms_le_smoothRelativeForms ∘ₗ
      α.val.perturbation)).flip).compr₂ (x.antilinearPartComp α z y).toLinearMap := by
  rw [markTermIn_eq, SmoothNodalMap.markTermIn_def, antilinearPartComp_eq]

/-- The value of the mark terms of a datum in a given direction is the antilinear part after the
differential of `(x.presentation α).φ` of the derivative in the marks of the pullback. -/
theorem markTermIn_apply_eq_antilinearPartComp (z : Σ i, x.curve.X i) (y : M)
    (d : Fin α.val.r → ℂ) (e : α.val.E) :
    x.markTermIn w α z y d e = x.antilinearPartComp α z y
      (α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val (w α) ((x.presentation α).φ z) y
          d) := by
  rw [markTermIn_eq, SmoothNodalMap.markTermIn_apply_eq_antilinearPartComp, antilinearPartComp_eq]

/-- The value of the mark terms of a datum in a given direction, unbundled. -/
theorem markTermIn_apply (z : Σ i, x.curve.X i) (y : M) (d : Fin α.val.r → ℂ) (e : α.val.E) :
    x.markTermIn w α z y d e = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt y).toLinearMap
      (((α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val (w α) ((x.presentation α).φ z) y
          d).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ z) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] F) :
          TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] F)) := by
  rw [markTermIn_eq, SmoothNodalMap.markTermIn_apply]

variable [FiniteDimensional ℝ F]

/-- **The motion of the extra marks** of a datum `α` for values `ys k` of a map at the extra marks:
the tuple of tangent vectors at the auxiliary marks of the curve over `(x.presentation α).b`, whose
`k`-th entry is the correction (`ThickenedMap.markCorrection`) of the displacement of `ys k` from
the image of the `k`-th extra mark (`SymplecticGeometry.chartDisplacement`), carried by the
differential of `(x.presentation α).φ`. -/
def markDirection : (Fin α.val.r → M) → Fin α.val.r → ℂ :=
  x.toSmoothNodalMap.markDirection (x.isTransverse α) (x.presentation α)
    (x.u_marking_inr_mem_carrier α)

theorem markDirection_def : x.markDirection α = x.toSmoothNodalMap.markDirection
    (x.isTransverse α) (x.presentation α) (x.u_marking_inr_mem_carrier α) :=
  (rfl)

theorem markDirection_apply (ys : Fin α.val.r → M) (k : Fin α.val.r) :
    x.markDirection α ys k = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ
        ((x.presentation α).marking.point (.inr k))
      (x.markCorrection α k
          (chartDisplacement I (x.u ((x.presentation α).marking.point (.inr k))) (ys k))) := by
  rw [markDirection_def, SmoothNodalMap.markDirection_apply, markCorrection_def]

/-- The linear map behind the `k`-th entry of the motion of the extra marks: the mark correction
(`ThickenedMap.markCorrection`) followed by the differential of `(x.presentation α).φ` at the `k`-th
extra mark, read as a map `ℂ →L[ℝ] ℂ`. -/
def markDirectionL (k : Fin α.val.r) : F →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ ((x.presentation α).marking.point (.inr k)) :
      ℂ →L[ℝ] ℂ).toLinearMap ∘ₗ x.markCorrection α k)

theorem markDirectionL_apply (k : Fin α.val.r) (v : F) :
    x.markDirectionL α k v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ
        ((x.presentation α).marking.point (.inr k))
      (x.markCorrection α k v) :=
  (rfl)

/-- The `k`-th entry of the motion of the extra marks is `ThickenedMap.markDirectionL` applied to
the displacement of `ys k`. -/
theorem markDirection_apply_eq_markDirectionL (ys : Fin α.val.r → M) (k : Fin α.val.r) :
    x.markDirection α ys k =
      x.markDirectionL α k
          (chartDisplacement I (x.u ((x.presentation α).marking.point (.inr k))) (ys k)) :=
  (x.markDirectionL_apply α k _).symm

/-- At the values of `x.u` at the extra marks, the extra marks do not move. -/
@[simp]
theorem markDirection_u : x.markDirection α
    (fun k ↦ x.u ((x.presentation α).marking.point (.inr k))) = 0 := by
  funext k
  simp only [markDirection_apply, chartDisplacement_self, map_zero, Pi.zero_apply]
  exact map_zero
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ ((x.presentation α).marking.point (.inr k)))

/-- **The mark terms** of a datum `α`, for unfoldings `w` of the charts at the points
`(x.presentation α).b`, at values `ys` at the extra marks: `ThickenedMap.markTermIn` in the
direction of the motion of the extra marks (`ThickenedMap.markDirection`), reindexed so that its
`j`-th entry is that of the extra mark `(x.presentation α).φ.perm.symm j`, which
`(x.presentation α).φ` carries to the `j`-th auxiliary mark of the fibre. -/
def markTerm (z : Σ i, x.curve.X i) (y : M) (ys : Fin α.val.r → M) :
    α.val.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y :=
  x.toSmoothNodalMap.markTerm (Jfam x.p) (x.isTransverse α) (x.presentation α)
    (x.u_marking_inr_mem_carrier α) (w α) z y ys

/-- The mark terms of a thickened map are those of its presentation
(`SmoothNodalMap.markTerm`). -/
theorem markTerm_eq : x.markTerm w α = x.toSmoothNodalMap.markTerm (Jfam x.p) (x.isTransverse α)
    (x.presentation α) (x.u_marking_inr_mem_carrier α) (w α) :=
  (rfl)

theorem markTerm_def (z : Σ i, x.curve.X i) (y : M) (ys : Fin α.val.r → M) :
    x.markTerm w α z y ys = x.markTermIn w α z y
        (x.markDirection α ys ∘ (x.presentation α).φ.perm.symm) := by
  rw [markTerm_eq, SmoothNodalMap.markTerm_def, markTermIn_eq, markDirection_def]

theorem markTerm_apply (z : Σ i, x.curve.X i) (y : M) (ys : Fin α.val.r → M) (e : α.val.E) :
    x.markTerm w α z y ys e = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt y).toLinearMap
      (((α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val (w α) ((x.presentation α).φ z) y
          (x.markDirection α ys ∘ (x.presentation α).φ.perm.symm)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ z) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] F) :
          TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] F)) := by
  rw [markTerm_def, markTermIn_apply]

/-- At the values of `x.u` at the extra marks, the mark terms vanish. -/
@[simp]
theorem markTerm_u (z : Σ i, x.curve.X i) (y : M) :
    x.markTerm w α z y (fun k ↦ x.u ((x.presentation α).marking.point (.inr k))) = 0 := by
  rw [markTerm_def, markDirection_u, Pi.zero_comp, map_zero]

variable [T2Space M]

/-- The motion of the extra marks is smooth in the values at the marks. -/
theorem contMDiff_markDirection :
    ContMDiff (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I) 𝓘(ℝ, Fin α.val.r → ℂ) ∞
      (x.markDirection α) := by
  refine contMDiff_pi_module_iff.2 fun k ↦ ?_
  exact (((x.markDirectionL α k).contMDiff.comp (contMDiff_chartDisplacement I _)).comp
    (contMDiff_apply (i := k))).congr fun ys ↦ x.markDirection_apply_eq_markDirectionL α ys k

/-- The motion of the extra marks with its entries reindexed by a map `σ` of the indices is smooth
in the values at the marks. -/
theorem contMDiff_markDirection_comp (σ : Fin α.val.r → Fin α.val.r) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I) 𝓘(ℝ, Fin α.val.r → ℂ) ∞
      (fun ys ↦ x.markDirection α ys ∘ σ) :=
  contMDiff_pi_module_iff.2 fun j ↦ contMDiff_pi_module_iff.1 (x.contMDiff_markDirection α) (σ j)

/-- **The mark terms are multipoint terms**: for each `e`, they are complex antilinear, and their
reading in a trivialization of the tangent bundle of `M` is smooth in the target point and the
values at the extra marks, since the derivative of the pullback read in that trivialization is
smooth in the target point
(`CurveChart.contMDiffOn_inTangentCoordinatesL_comp_pullbackIsoDeriv`) and the motion of the marks
is smooth in the values, also after reindexing (`ThickenedMap.contMDiff_markDirection_comp`). -/
theorem isMultipointTerm_markTerm (e : α.val.E) :
    Perturbation.IsMultipointTerm (Jfam x.p) fun z y ys ↦ x.markTerm w α z y ys e where
  isComplexAntilinear z y ys := by
    rw [markTerm_apply, LinearMap.coe_toContinuousLinearMap]
    exact isComplexAntilinear_complexAntilinearPart (AlmostComplexStructure.square_neg _)
      (AlmostComplexStructure.square_neg _) _
  contMDiffOn_continuousLinearMapAt_comp z y₀ := by
    simp only [markTerm_apply]
    have h := ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ z)).contMDiff.comp_contMDiffOn
        (((α.val.chart.contMDiffOn_inTangentCoordinatesL_comp_pullbackIsoDeriv (w α)
          (α.val.chart.perturbationForms_le_smoothRelativeForms (α.val.perturbation e).property)
          ((x.presentation α).φ z) y₀).comp contMDiffOn_fst
            (Set.mapsTo_fst_prod (t := (Set.univ : Set (Fin α.val.r → M))))).clm_apply
            ((x.contMDiff_markDirection_comp α (x.presentation α).φ.perm.symm).comp
              contMDiff_snd).contMDiffOn)
    refine ((Jfam x.p).contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_comp _
      contMDiffOn_fst _ (fun p hp ↦ by simpa using hp.1) (h.congr fun p _ ↦ ?_)).of_le
        (by simp)
    ext v
    -- Both sides compose the same maps. `simp` cannot rewrite them, since the differential of
    -- `(x.presentation α).φ` is typed by tangent spaces, but pointwise forms of `compL_flip_apply`
    -- close the goal.
    have hL (g : ℂ →L[ℝ] ℂ) (Q : ℂ →L[ℝ] F) (v : ℂ) :
        (ContinuousLinearMap.compL ℝ ℂ ℂ F).flip g Q v = Q (g v) := by
      rw [ContinuousLinearMap.compL_flip_apply, ContinuousLinearMap.comp_apply]
    -- The reading in coordinates at `(x.presentation α).φ z` itself is the identity on the source.
    have hR (g : ℂ →L[ℝ] ℂ) (P : (Fin α.val.r → ℂ) →L[ℝ] ℂ →L[ℝ] F)
        (d : Fin α.val.r → ℂ) (v : ℂ) :
        (ContinuousLinearMap.compL ℝ ℂ ℂ F).flip g
          ((inTangentCoordinatesL 𝓘(ℝ, ℂ) I ((x.presentation α).φ z) ((x.presentation α).φ z) y₀ p.1
            ∘L P) d) v =
          (trivializationAt F (TangentSpace I) y₀).continuousLinearMapAt ℝ p.1 (P d (g v)) := by
      rw [hL, ContinuousLinearMap.comp_apply, inTangentCoordinatesL_self_apply]
    exact (congrArg _ (hL _ _ v)).trans (hR (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ z)
      (α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val (w α) ((x.presentation α).φ z) p.1)
      (x.markDirection α p.2 ∘ (x.presentation α).φ.perm.symm) v).symm

/-- **The mark term** of a thickened map `x`, for unfoldings `w` of the charts at the points
`(x.presentation α).b`, with parameters `(α : A) → α.val.E` and for the structure `Jfam x.p`: the
sum over the data `α` of the perturbation terms of the mark terms of `α` (`ThickenedMap.markTerm`),
which depend on the map `u` through `u z` and its values at the extra marks of `α`, each read on the
`α`-th parameter (`ThickenedMap.markPerturbation_toFun_apply`). It vanishes at `u = x.u`
(`ThickenedMap.markPerturbation_toFun_u`). -/
def markPerturbation : Perturbation x.curve.X ((α : A) → α.val.E) (Jfam x.p) :=
  ∑ α : A, (Perturbation.ofMultipointLinear (fun k ↦ (x.presentation α).marking.point (.inr k))
    (x.isMultipointTerm_markTerm w α)).comp (ContinuousLinearMap.proj α)

/-- The value of the mark term of a thickened map: the sum over the data `α` of the mark terms of
`α` at `u z` and the values of `u` at the extra marks of `α`, applied to `e α`. -/
@[simp]
theorem markPerturbation_toFun_apply (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i)
    (e : (α : A) → α.val.E) :
    (x.markPerturbation w).toFun u z e =
      ∑ α : A, x.markTerm w α z (u z) (fun k ↦ u ((x.presentation α).marking.point (.inr k)))
          (e α) := by
  simp [markPerturbation, sum_apply]

/-- **The mark term vanishes at the map of a thickened map.** -/
@[simp]
theorem markPerturbation_toFun_u : (x.markPerturbation w).toFun x.u = 0 := by
  funext z
  ext1 e
  simp

/-- **The perturbation term of the regular locus** of a thickened map `x`, for unfoldings `w` of the
charts at the points `(x.presentation α).b` ([Pardon2016], Definition 9.2.5): the sum of the frozen
term (`ThickenedMap.frozenPerturbation`) and the mark term (`ThickenedMap.markPerturbation`).
Pardon's term moves the extra marks with the map; this one depends on the map only through `u z` and
its values at the extra marks, and the mark term stands for the motion of the marks to first order
at `x.u`. -/
def regPerturbation : Perturbation x.curve.X ((α : A) → α.val.E) (Jfam x.p) :=
  x.frozenPerturbation + x.markPerturbation w

theorem regPerturbation_def : x.regPerturbation w = x.frozenPerturbation + x.markPerturbation w :=
  (rfl)

/-- The value of the perturbation term of the regular locus: the value of the frozen term plus
that of the mark term. -/
@[simp]
theorem regPerturbation_toFun_apply (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i) :
    (x.regPerturbation w).toFun u z =
      x.frozenPerturbation.toFun u z + (x.markPerturbation w).toFun u z :=
  Perturbation.toFun_add _ _ u z

/-- **At the map of a thickened map, the perturbation term of the regular locus is the frozen
term**, since the mark term vanishes there. -/
@[simp]
theorem regPerturbation_toFun_u :
    (x.regPerturbation w).toFun x.u = x.frozenPerturbation.toFun x.u := by
  funext z
  rw [regPerturbation_toFun_apply, markPerturbation_toFun_u, Pi.zero_apply, add_zero]

/-- **The thickened equation through the perturbation term of the regular locus**: at the map and
the vectors of a thickened map `x`, `∂bar_{J_p} x.u` plus the value of `regPerturbation x w`
vanishes at every point. -/
theorem delbar_add_regPerturbation_eq_zero (z : Σ i, x.curve.X i) :
    delbar (Jfam x.p) x.u z + (x.regPerturbation w).toFun x.u z x.e = 0 := by
  rw [regPerturbation_toFun_u]
  exact x.delbar_add_frozenPerturbation_eq_zero z

/-! ### The followed marks to first order -/

variable {x w α} {u : ℝ → (Σ i, x.curve.X i) → M}

/-- **The motion of the extra marks along a smooth family.** Let `u` be a smooth family of maps
from the normalization (`StableMap.IsSmoothFamily`) and `σ` a map of the indices of the extra
marks of `α`. The motion of the marks (`ThickenedMap.markDirection`) of the values of `u t` at the
extra marks, with its entries reindexed by `σ`, has at `t = 0` the derivative whose `j`-th entry
is `ThickenedMap.markDirectionL α (σ j)` after the derivative at `0` of the displacement of
`u t x_(σ j)` from `x.u x_(σ j)` (`SymplecticGeometry.chartDisplacement`). -/
theorem hasMFDerivAt_markDirection_comp (hu : IsSmoothFamily I u)
    (σ : Fin α.val.r → Fin α.val.r) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
      (fun t ↦ x.markDirection α (fun k ↦ u t ((x.presentation α).marking.point (.inr k))) ∘ σ) 0
      (ContinuousLinearMap.pi fun j ↦ x.markDirectionL α (σ j) ∘L fderiv ℝ
        (fun t ↦ chartDisplacement I (x.u ((x.presentation α).marking.point (.inr (σ j))))
          (u t ((x.presentation α).marking.point (.inr (σ j))))) 0) := by
  have hD (k : Fin α.val.r) :
      DifferentiableAt ℝ
          (fun t ↦ chartDisplacement I (x.u ((x.presentation α).marking.point (.inr k)))
        (u t ((x.presentation α).marking.point (.inr k)))) 0 :=
    mdifferentiableAt_iff_differentiableAt.1 <|
      ((contMDiff_chartDisplacement I _).comp (hu.contMDiff_apply_left _)).mdifferentiable
        (by simp) 0
  exact hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_pi.2 fun j ↦
    ((x.markDirectionL α (σ j)).hasFDerivAt.comp (0 : ℝ)
      (hD (σ j)).hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun t ↦ x.markDirection_apply_eq_markDirectionL α _ (σ j)))

/-- **The velocity of the motion of the marks is linear in the variation at the extra marks.** Let
`u` be a smooth family of maps from the normalization (`StableMap.IsSmoothFamily`) with
`u 0 = x.u`, and `σ` a map of the indices of the extra marks of `α`. The derivative at `t = 0`,
on the unit vector, of the motion of the marks (`ThickenedMap.markDirection`) of the values of
`u t` at the extra marks, reindexed by `σ`, is the tuple whose `j`-th entry is
`ThickenedMap.markDirectionL α (σ j)` applied to the variation of `u` (`StableMap.variation`) at
the extra mark `x_(σ j)`. -/
theorem mfderiv_markDirection_comp_apply_one (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    (σ : Fin α.val.r → Fin α.val.r) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
        (fun t ↦ x.markDirection α (fun k ↦ u t ((x.presentation α).marking.point (.inr k))) ∘ σ) 0
            1 =
      fun j ↦ x.markDirectionL α (σ j)
          (variation I u ((x.presentation α).marking.point (.inr (σ j)))) := by
  rw [(hasMFDerivAt_markDirection_comp hu σ).mfderiv]
  funext j
  have h := (hasMFDerivAt_chartDisplacement_comp I
    (g := fun t ↦ u t ((x.presentation α).marking.point (.inr (σ j))))
    ((hu.contMDiff_apply_left _).mdifferentiable (by simp) 0) (congrFun h0 _)).mfderiv
  rw [mfderiv_eq_fderiv'] at h
  rw [variation_apply, Manifold.curveVelocity_apply, ← h]
  -- The vector `1` lies in `TangentSpace 𝓘(ℝ) 0`, which is `ℝ` only up to unfolding, so
  -- `ContinuousLinearMap.pi_apply` and `ContinuousLinearMap.comp_apply` do not rewrite the left
  -- side; the two sides agree up to this unfolding.
  rfl

/-- **The followed marks move smoothly, with their derivative given by the mark correction.** Let
`u` be a smooth family of maps from the normalization (`StableMap.IsSmoothFamily`) with
`u 0 = x.u`, and let `x_k` be the `k`-th extra mark of `α`. Then there is a map `ζ`, smooth near
`t = 0`, with `ζ 0 = x_k`, such that for `t` near `0` the `k`-th followed mark of `u t` is `ζ t`
(`CurveChart.Unfolding.followedMarks`), whenever `u t` follows the marks, which it does for `t`
near `0` (`ThickenedMap.eventually_followsMarks`). The derivative of `ζ` at `0` is the correction
(`ThickenedMap.markCorrection`) of the derivative at `0` of the displacement of `u t x_k` from
`x.u x_k` (`SymplecticGeometry.chartDisplacement`).

The point `ζ t` is the transverse intersection point of `u t` with the divisor that continues
`x_k`, by the implicit function theorem on the component of `x_k`
(`SymplecticGeometry.exists_contMDiffOn_mem_range_continuation_mfderiv`), where `u` is jointly
smooth on `ℝ × C i`; that `u t` meets the divisor at no other point of the neighbourhood of `x_k`
comes from the compactness of the components, on which `u t` is uniformly close to `x.u` by
joint continuity. The derivative of `ζ` is the one that keeps `u t (ζ t)` on the divisor to
first order; as in Pardon's moving marks ([Pardon2016], §9.1 and Definition 9.2.5). -/
theorem exists_contMDiffAt_followedMarks_eq_markCorrection (hu : IsSmoothFamily I u)
    (h0 : u 0 = x.u) (k : Fin α.val.r) :
    ∃ ζ : ℝ → Σ i, x.curve.X i, ζ 0 = (x.presentation α).marking.point (.inr k) ∧
      (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ ζ t) ∧
      (∀ᶠ t in 𝓝 0, ∀ h : x.FollowsMarks w α (u t), followedMarks h k = ζ t) ∧
      ∀ v : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 v = x.markCorrection α k
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, F)
          (fun t ↦ chartDisplacement I (x.u ((x.presentation α).marking.point (.inr k)))
            (u t ((x.presentation α).marking.point (.inr k)))) 0 v) := by
  obtain ⟨ζ, hζ0, hζs, hζd, hζ⟩ := x.exists_contMDiffAt_continuation_mem_markNbhd w α hu h0 k
  refine ⟨ζ, hζ0, hζs, ?_, fun v ↦ ?_⟩
  · filter_upwards [hζ] with t ht h
    exact (eq_followedMarks h (ht.ge rfl).1 (ht.ge rfl).2).symm
  rw [(hasMFDerivAt_chartDisplacement_comp I
      (g := fun t ↦ u t ((x.presentation α).marking.point (.inr k)))
    ((hu.contMDiff_apply_left _).mdifferentiable (by simp) 0) (congrFun h0 _)).mfderiv]
  refine x.eq_markCorrection_of_mfderiv_add_mem α k ?_
  rw [show mfderiv 𝓘(ℝ, ℂ) I x.u ((x.presentation α).marking.point (.inr k)) =
    mfderiv 𝓘(ℝ, ℂ) I (u 0) ((x.presentation α).marking.point (.inr k)) by rw [h0]]
  exact hζd v

/-- **The followed marks, carried to the fibre, move to first order as `markDirection` says.** Let
`u` be a smooth family of maps from the normalization (`StableMap.IsSmoothFamily`) with `u 0 = x.u`.
Then there is a tuple `ζ t` of points of the normalization, starting at the extra marks of `α`, such
that for `t` near `0` the followed marks of `u t` are `ζ t` (`CurveChart.Unfolding.followedMarks`),
whenever `u t` follows the marks, which it does for `t` near `0`
(`ThickenedMap.eventually_followsMarks`). The tuple `(x.presentation α).φ.mapPosition (ζ t)` of
positions of the auxiliary marks of the fibre over `(x.presentation α).b`, read in the charts of the
normalization of that fibre as the unfolding `w α` reads positions, has at `0` the derivative of the
motion of the marks (`ThickenedMap.markDirection`) of the values of `u t` at the extra marks, with
its entries indexed as the marks of the fibre: the `j`-th entry is the one of the extra mark
`(x.presentation α).φ.perm.symm j`, which `(x.presentation α).φ` carries to the `j`-th auxiliary
mark of the fibre.
Componentwise this is the chain rule for `(x.presentation α).φ` after the `k`-th followed mark,
whose derivative is the mark correction of that of the displacement
(`ThickenedMap.exists_contMDiffAt_followedMarks_eq_markCorrection`), while `markDirection` is the
differential of `(x.presentation α).φ` applied to the mark correction of the displacement
(`ThickenedMap.hasMFDerivAt_markDirection_comp`, `ThickenedMap.markDirectionL_apply`). Stable maps
and Floer trajectories share this chain-rule step
(`CurveChart.Unfolding.exists_hasMFDerivAt_mapPosition_followedMarks`). This follows Pardon's moving
marks ([Pardon2016], §9.1 and Definition 9.2.5). -/
theorem exists_hasMFDerivAt_mapPosition_followedMarks (hu : IsSmoothFamily I u)
    (h0 : u 0 = x.u) :
    ∃ ζ : ℝ → Fin α.val.r → Σ i, x.curve.X i, ζ 0 = (x.presentation α).marking.point ∘ Sum.inr ∧
      (∀ᶠ t in 𝓝 0, ∀ h : x.FollowsMarks w α (u t), followedMarks h = ζ t) ∧
      HasMFDerivAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ))
        (fun t ↦ (x.presentation α).φ.mapPosition (ζ t)) 0
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
          (fun t ↦ x.markDirection α (fun k ↦ u t ((x.presentation α).marking.point (.inr k))) ∘
            (x.presentation α).φ.perm.symm) 0) := by
  refine CurveChart.Unfolding.exists_hasMFDerivAt_mapPosition_followedMarks
    (a := fun k v ↦ x.markCorrection α k (mfderiv 𝓘(ℝ) 𝓘(ℝ, F)
      (fun t ↦ chartDisplacement I (x.u ((x.presentation α).marking.point (.inr k)))
        (u t ((x.presentation α).marking.point (.inr k)))) 0 v)) (fun k ↦ ?_) fun v j ↦ ?_
  · obtain ⟨ζ, hζ0, hζs, hζf, hζd⟩ :=
      x.exists_contMDiffAt_followedMarks_eq_markCorrection (w := w) hu h0 k
    exact ⟨ζ, hζ0, hζs.self_of_nhds.mdifferentiableAt (by simp), hζf, hζd⟩
  · rw [(hasMFDerivAt_markDirection_comp hu _).mfderiv, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, markDirectionL_apply, mfderiv_eq_fderiv']
    -- The two sides agree once the tangent spaces of `ℝ` and of `F` are unfolded to these spaces.
    rfl

end MarkTerm

end ThickenedMap

end StableMap

end SymplecticGeometry

end
