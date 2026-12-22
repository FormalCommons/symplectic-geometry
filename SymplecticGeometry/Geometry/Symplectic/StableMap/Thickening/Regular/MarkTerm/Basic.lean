/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MovingPullback.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
import TauCeti.Geometry.Manifold.MFDeriv.Pi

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
  the extra marks `x_k` of `α`, the motion of the auxiliary marks of the curve over `x.b α`. The
  displacement of `ys k` from `x.u x_k`, read in the extended chart of `M` at `x.u x_k` and cut
  off there by a `SmoothBumpFunction` (`ThickenedMap.markDisplacement`), is sent to the tangent
  space of the curve at `x_k` by minus the inverse of the transversality isomorphism
  (`ThickenedMap.markCorrection`, from `IsTransverse.mfderivEquivQuotient`), so that the moved
  mark stays on the divisor to first order (`ThickenedMap.mfderiv_markCorrection_add_mem_range`),
  and then carried by the differential of `x.φ α`. It is smooth in `ys` and vanishes at the
  values of `x.u` (`ThickenedMap.contMDiff_markDirection`,
  `ThickenedMap.contMDiff_markDirection_comp`, `ThickenedMap.markDirection_u`). Its entries are
  indexed by the extra marks: the `k`-th one is a tangent vector at the auxiliary mark
  `(x.φ α).perm k` of the fibre.
* `SymplecticGeometry.StableMap.ThickenedMap.markTermIn x w α z y d`: the linear map sending `e`
  to the antilinear part, for `Jfam x.p` at `y`, of the derivative in the marks of the pullback
  (`Datum.pullbackIsoDeriv`) at `x.φ α z`, for the constant map with value `y`, in a direction
  `d` of the auxiliary marks, composed with the differential of `x.φ α` at `z`; linear in `d`.
* `SymplecticGeometry.StableMap.ThickenedMap.markTerm x w α z y ys`: `markTermIn` in the direction
  `markDirection x α ys ∘ (x.φ α).perm.symm`, whose `j`-th entry is the one of the extra mark that
  `x.φ α` carries to the `j`-th auxiliary mark of the fibre, the mark that `Datum.pullbackIsoDeriv`
  moves in its `j`-th entry. These are multipoint terms (`ThickenedMap.isMultipointTerm_markTerm`),
  by the smoothness of the derivative in the target point.
* `SymplecticGeometry.StableMap.ThickenedMap.markPerturbation x w`: the mark term, the sum over the
  data `α` of the perturbation terms of these (`Perturbation.ofMultipointLinear`), each read on
  the `α`-th parameter, at the extra marks of `α`. It vanishes at `u = x.u`
  (`ThickenedMap.markPerturbation_toFun_u`).
* `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation x w`: the frozen term plus the mark
  term. At `u = x.u` it is the frozen term, so the thickened equation holds for it
  (`ThickenedMap.regPerturbation_toFun_u`,
  `ThickenedMap.delbar_add_regPerturbation_eq_zero`).

The followed marks move smoothly, and to first order as the mark term moves the auxiliary marks:
along a smooth family `u` with `u 0 = x.u`, the `k`-th followed mark of `u t` is, for `t` near
`0`, a point `ζ t` that is smooth in `t`, and the derivative of `ζ` at `0` is the correction
of the derivative of the displacement of `u t x_k`
(`ThickenedMap.exists_contMDiffAt_followedMarks_eq_markCorrection`). The continuation lemma keeps
`u t (ζ t)` on the divisor to first order, and the mark correction is the only motion that does
(`ThickenedMap.eq_markCorrection_of_mfderiv_add_mem`, through
`SymplecticGeometry.StableMap.IsTransverse.eq_neg_mfderivEquivQuotient_symm_mk_of_add_mem`); the
displacement has the identity as derivative at the mark
(`ThickenedMap.hasMFDerivAt_markDisplacement`), so along `u` it has the derivative of
`t ↦ u t x_k` (`ThickenedMap.hasMFDerivAt_markDisplacement_comp`). The derivative of
`markDirection` along `u`, with its entries reindexed, is entrywise `markDirectionL` after the
derivative of the displacement (`ThickenedMap.hasMFDerivAt_markDirection_comp`); given
`u 0 = x.u`, its value on the unit vector is the tuple whose `j`-th entry is `markDirectionL` at
`σ j` applied to the variation of `u` (`SymplecticGeometry.StableMap.variation`) at the extra mark
`x_(σ j)` (`ThickenedMap.mfderiv_markDirection_comp_apply_one`). Carried to the
fibre by `x.φ α`, the tuple of followed marks is then smooth near `t = 0` as a position of the
auxiliary marks of the fibre, and its derivative at `0` is that of `markDirection` at the values
of `u t` at the extra marks, with the entries reindexed by the permutation of `x.φ α`, since
`mapPosition` puts the image of the `k`-th mark at the place `(x.φ α).perm k`
(`ThickenedMap.exists_hasMFDerivAt_mapPosition_followedMarks`, by Tau Ceti's
`TauCeti.hasMFDerivAt_pi`). This reindexed tuple is the direction in which the mark term moves
the auxiliary marks of the fibre.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1, Definitions 9.2.3 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} (x : ThickenedMap Jfam β A)

/-! ### The mark term and the perturbation of the regular locus -/

section MarkTerm

variable (w : ∀ α : A, α.val.chart.Unfolding (x.b α)) (α : A)

/-- **The correction of the `k`-th extra mark** of a datum `α`: minus the inverse of the
transversality isomorphism at that mark (`IsTransverse.mfderivEquivQuotient`), after the quotient
map, a real linear map from the tangent space of `M` at the image `x.u x_k` of the mark to the
tangent space of the curve at `x_k`. For a displacement `v` of `x.u x_k`, the differential of
`x.u` at `x_k` applied to the correction of `v`, plus `v`, is tangent to the divisor
(`ThickenedMap.mfderiv_markCorrection_add_mem_range`). -/
def markCorrection (k : Fin α.val.r) : F →ₗ[ℝ] ℂ :=
  -(((x.isTransverse α).mfderivEquivQuotient
      α.val.divisor.exists_parametrization.choose_spec.1
      (x.u_marking_inr_mem_range α k).choose_spec).symm.toLinearMap ∘ₗ Submodule.mkQ _ :
        F →ₗ[ℝ] ℂ)

/-- The correction of an extra mark: the image of a vector `v` of the tangent space of `M` under
minus the inverse of the transversality isomorphism, applied to the class of `v`. -/
theorem markCorrection_apply (k : Fin α.val.r)
    (v : TangentSpace I (x.u ((x.marking α).point (.inr k)))) :
    x.markCorrection α k v = -((x.isTransverse α).mfderivEquivQuotient
      α.val.divisor.exists_parametrization.choose_spec.1
      (x.u_marking_inr_mem_range α k).choose_spec).symm (Submodule.Quotient.mk v) :=
  (rfl)

/-- **The motion of an extra mark keeps it on the divisor to first order**: for a displacement `v`
of the image `x.u x_k` of the `k`-th extra mark, the differential of `x.u` at `x_k` applied to the
correction of `v`, plus `v`, is tangent to the divisor of `α`: it lies in the range of the
differential of the chosen parametrization at a preimage of `x.u x_k`. -/
theorem mfderiv_markCorrection_add_mem_range (k : Fin α.val.r)
    (v : TangentSpace I (x.u ((x.marking α).point (.inr k)))) :
    mfderiv 𝓘(ℝ, ℂ) I x.u ((x.marking α).point (.inr k)) (x.markCorrection α k v) + v ∈
      (mfderiv α.val.divisor.exists_parametrization.choose.J I
        α.val.divisor.exists_parametrization.choose.ι
        (x.u_marking_inr_mem_range α k).choose).range := by
  rw [markCorrection_apply, map_neg, neg_add_eq_sub, ← neg_sub]
  exact Submodule.neg_mem _ <|
    (x.isTransverse α).mfderiv_mfderivEquivQuotient_symm_mk_sub_mem_range _ _ v

/-- **The mark correction is the only such motion**: a tangent vector `a` of the curve at the
`k`-th extra mark `x_k` whose image under the differential of `x.u` at `x_k`, plus a displacement
`v` of `x.u x_k`, is tangent to the divisor of `α` is the correction of `v`. -/
theorem eq_markCorrection_of_mfderiv_add_mem (k : Fin α.val.r) {a : ℂ}
    {v : TangentSpace I (x.u ((x.marking α).point (.inr k)))}
    (h : mfderiv 𝓘(ℝ, ℂ) I x.u ((x.marking α).point (.inr k)) a + v ∈
      (mfderiv α.val.divisor.exists_parametrization.choose.J I
        α.val.divisor.exists_parametrization.choose.ι
        (x.u_marking_inr_mem_range α k).choose).range) :
    a = x.markCorrection α k v :=
  ((x.isTransverse α).eq_neg_mfderivEquivQuotient_symm_mk_of_add_mem _ _ h).trans
    (x.markCorrection_apply α k v).symm

/-- **The mark terms of a datum in a given direction**: for a point `z`, a target point `y`, a
direction `d` of the auxiliary marks of the curve over `x.b α` and a vector `e`, the antilinear
part, for the structure of the curve at `z` and `Jfam x.p` at `y`, of the derivative in the marks
along `d` of the pullback of the perturbation of `e` (`Datum.pullbackIsoDeriv`) at `x.φ α z`, for
the constant map with value `y`, composed with the differential of `x.φ α` at `z`. -/
def markTermIn (z : Σ i, x.curve.X i) (y : M) :
    (Fin α.val.r → ℂ) →ₗ[ℝ] α.val.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y :=
  (((ContinuousLinearMap.coeLM ℝ).comp (α.val.pullbackIsoDerivₗ (w α) (x.φ α z) y)).flip).compr₂
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt y).toLinearMap ∘ₗ
      (ContinuousLinearMap.coeLM ℝ : (ℂ →L[ℝ] F) →ₗ[ℝ] ℂ →ₗ[ℝ] F) ∘ₗ
      ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)).toLinearMap)

theorem markTermIn_def (z : Σ i, x.curve.X i) (y : M) : x.markTermIn w α z y =
    (((ContinuousLinearMap.coeLM ℝ).comp (α.val.pullbackIsoDerivₗ (w α) (x.φ α z) y)).flip).compr₂
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt y).toLinearMap ∘ₗ
        (ContinuousLinearMap.coeLM ℝ : (ℂ →L[ℝ] F) →ₗ[ℝ] ℂ →ₗ[ℝ] F) ∘ₗ
        ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)).toLinearMap) :=
  (rfl)

/-- The value of the mark terms of a datum in a given direction, unbundled. -/
theorem markTermIn_apply (z : Σ i, x.curve.X i) (y : M) (d : Fin α.val.r → ℂ) (e : α.val.E) :
    x.markTermIn w α z y d e = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt y).toLinearMap
      ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)
        (α.val.pullbackIsoDeriv e (w α) (x.φ α z) y d) : ℂ →ₗ[ℝ] F)) := by
  simp only [markTermIn_def, LinearMap.compr₂_apply, LinearMap.flip_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coeLM_apply, Datum.pullbackIsoDerivₗ_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe]
  -- `LinearMap.comp_apply` misses the last composition: its middle space is typed in two ways.
  rfl

variable [FiniteDimensional ℝ F]

/-- The cut-off at the `k`-th extra mark of a datum `α`: a smooth bump function of `M` at the
image `x.u x_k` of the mark, supported in the chart of `M` there. -/
def markBump (k : Fin α.val.r) : SmoothBumpFunction I (x.u ((x.marking α).point (.inr k))) :=
  Classical.arbitrary _

omit [FiniteDimensional ℝ F] in
theorem markBump_def (k : Fin α.val.r) :
    x.markBump α k =
      Classical.arbitrary (SmoothBumpFunction I (x.u ((x.marking α).point (.inr k)))) :=
  (rfl)

/-- **The displacement from the `k`-th extra mark** of a datum `α`: for a point `q` of `M`, the
difference of `q` and of the image `x.u x_k` of the mark in the extended chart of `M` at
`x.u x_k`, cut off by `ThickenedMap.markBump`. -/
def markDisplacement (k : Fin α.val.r) (q : M) : F :=
  x.markBump α k q • (extChartAt I (x.u ((x.marking α).point (.inr k))) q -
    extChartAt I (x.u ((x.marking α).point (.inr k))) (x.u ((x.marking α).point (.inr k))))

theorem markDisplacement_def (k : Fin α.val.r) (q : M) :
    x.markDisplacement α k q = x.markBump α k q •
      (extChartAt I (x.u ((x.marking α).point (.inr k))) q -
        extChartAt I (x.u ((x.marking α).point (.inr k))) (x.u ((x.marking α).point (.inr k)))) :=
  (rfl)

/-- The displacement from an extra mark vanishes at the image of the mark. -/
@[simp]
theorem markDisplacement_self (k : Fin α.val.r) :
    x.markDisplacement α k (x.u ((x.marking α).point (.inr k))) = 0 := by
  rw [markDisplacement_def, sub_self, smul_zero]

variable {x α} in
/-- **The displacement from an extra mark depends only on its image**: if the `k`-th extra mark
of `x` for `α` and the `k'`-th one of `y` for `α'` have the same image in `M`, the displacements
from them are the same function on `M`. -/
theorem markDisplacement_eq_of_u_eq {y : ThickenedMap Jfam β A} {α' : A} {k : Fin α.val.r}
    {k' : Fin α'.val.r}
    (h : x.u ((x.marking α).point (.inr k)) = y.u ((y.marking α').point (.inr k'))) :
    x.markDisplacement α k = y.markDisplacement α' k' := by
  funext q
  rw [markDisplacement_def, markDisplacement_def, markBump_def, markBump_def]
  generalize x.u ((x.marking α).point (.inr k)) = p at h ⊢
  subst h
  rfl

/-- **The displacement from an extra mark has the identity as derivative at the mark**: at the
image `x.u x_k` of the `k`-th extra mark, the displacement from `x.u x_k` has the identity of `F`
as derivative. Near `x.u x_k` the cut-off `ThickenedMap.markBump` is `1`, and the displacement is
read in the extended chart of `M` at `x.u x_k`, whose derivative there is the identity. -/
theorem hasMFDerivAt_markDisplacement (k : Fin α.val.r) :
    HasMFDerivAt I 𝓘(ℝ, F) (x.markDisplacement α k) (x.u ((x.marking α).point (.inr k)))
      (ContinuousLinearMap.id ℝ F) := by
  set q := x.u ((x.marking α).point (.inr k))
  have hev : x.markDisplacement α k =ᶠ[𝓝 q] fun p ↦ extChartAt I q p - extChartAt I q q := by
    filter_upwards [(x.markBump α k).eventuallyEq_one] with p hp
    rw [markDisplacement_def, hp, Pi.one_apply, one_smul]
  have h := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H q)).hasMFDerivAt.sub
    (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, F)) (extChartAt I q q) q)
  rw [mfderiv_extChartAt_self] at h
  -- `TangentSpace I q` is `F` by definition, which `sub_zero` and the `_abuse` lemma use.
  exact (h.congr_mfderiv (sub_zero _)).congr_of_eventuallyEq_abuse hev

/-- **The motion of the extra marks** of a datum `α` for values `ys k` of a map at the extra marks:
the tuple of tangent vectors at the auxiliary marks of the curve over `x.b α`, whose `k`-th entry
is the correction (`ThickenedMap.markCorrection`) of the displacement of `ys k` from the image of
the `k`-th extra mark (`ThickenedMap.markDisplacement`), carried by the differential of `x.φ α`. -/
def markDirection (ys : Fin α.val.r → M) : Fin α.val.r → ℂ := fun k ↦
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k))
    (x.markCorrection α k (x.markDisplacement α k (ys k)))

theorem markDirection_apply (ys : Fin α.val.r → M) (k : Fin α.val.r) :
    x.markDirection α ys k = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k))
      (x.markCorrection α k (x.markDisplacement α k (ys k))) :=
  (rfl)

/-- The linear map behind the `k`-th entry of the motion of the extra marks: the mark correction
(`ThickenedMap.markCorrection`) followed by the differential of `x.φ α` at the `k`-th extra mark,
read as a map `ℂ →L[ℝ] ℂ`. -/
def markDirectionL (k : Fin α.val.r) : F →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k)) :
      ℂ →L[ℝ] ℂ).toLinearMap ∘ₗ x.markCorrection α k)

theorem markDirectionL_apply (k : Fin α.val.r) (v : F) :
    x.markDirectionL α k v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k))
      (x.markCorrection α k v) :=
  (rfl)

/-- The `k`-th entry of the motion of the extra marks is `ThickenedMap.markDirectionL` applied to
the displacement of `ys k`. -/
theorem markDirection_apply_eq_markDirectionL (ys : Fin α.val.r → M) (k : Fin α.val.r) :
    x.markDirection α ys k = x.markDirectionL α k (x.markDisplacement α k (ys k)) :=
  (x.markDirectionL_apply α k _).symm

/-- At the values of `x.u` at the extra marks, the extra marks do not move. -/
@[simp]
theorem markDirection_u : x.markDirection α (fun k ↦ x.u ((x.marking α).point (.inr k))) = 0 := by
  funext k
  simp only [markDirection_apply, markDisplacement_self, map_zero, Pi.zero_apply]
  exact map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k)))

/-- **The mark terms** of a datum `α`, for unfoldings `w` of the charts at the points `x.b α`, at
values `ys` at the extra marks: `ThickenedMap.markTermIn` in the direction of the motion of the
extra marks (`ThickenedMap.markDirection`), reindexed so that its `j`-th entry is that of the extra
mark `(x.φ α).perm.symm j`, which `x.φ α` carries to the `j`-th auxiliary mark of the fibre. -/
def markTerm (z : Σ i, x.curve.X i) (y : M) (ys : Fin α.val.r → M) :
    α.val.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I y :=
  x.markTermIn w α z y (x.markDirection α ys ∘ (x.φ α).perm.symm)

theorem markTerm_def (z : Σ i, x.curve.X i) (y : M) (ys : Fin α.val.r → M) :
    x.markTerm w α z y ys = x.markTermIn w α z y (x.markDirection α ys ∘ (x.φ α).perm.symm) :=
  (rfl)

theorem markTerm_apply (z : Σ i, x.curve.X i) (y : M) (ys : Fin α.val.r → M) (e : α.val.E) :
    x.markTerm w α z y ys e = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt y).toLinearMap
      ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)
        (α.val.pullbackIsoDeriv e (w α) (x.φ α z) y
          (x.markDirection α ys ∘ (x.φ α).perm.symm)) : ℂ →ₗ[ℝ] F)) := by
  rw [markTerm_def, markTermIn_apply]

/-- At the values of `x.u` at the extra marks, the mark terms vanish. -/
@[simp]
theorem markTerm_u (z : Σ i, x.curve.X i) (y : M) :
    x.markTerm w α z y (fun k ↦ x.u ((x.marking α).point (.inr k))) = 0 := by
  ext e : 1
  rw [markTerm_apply, markDirection_u, Pi.zero_comp, map_zero, map_zero,
    ContinuousLinearMap.toLinearMap_zero]
  exact (congrArg LinearMap.toContinuousLinearMap (map_zero _)).trans (map_zero _)

variable [T2Space M]

/-- The displacement from an extra mark is a smooth function on `M`. -/
theorem contMDiff_markDisplacement (k : Fin α.val.r) :
    ContMDiff I 𝓘(ℝ, F) ∞ (x.markDisplacement α k) :=
  (x.markBump α k).contMDiff_smul (contMDiffOn_extChartAt.sub contMDiffOn_const)

/-- The motion of the extra marks is smooth in the values at the marks. -/
theorem contMDiff_markDirection :
    ContMDiff (ModelWithCorners.pi fun _ : Fin α.val.r ↦ I) 𝓘(ℝ, Fin α.val.r → ℂ) ∞
      (x.markDirection α) := by
  refine contMDiff_pi_module_iff.2 fun k ↦ ?_
  exact (((x.markDirectionL α k).contMDiff.comp (x.contMDiff_markDisplacement α k)).comp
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
(`Datum.contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv`) and the motion of the marks is
smooth in the values, also after reindexing (`ThickenedMap.contMDiff_markDirection_comp`). -/
theorem isMultipointTerm_markTerm (e : α.val.E) :
    Perturbation.IsMultipointTerm (Jfam x.p) fun z y ys ↦ x.markTerm w α z y ys e where
  isComplexAntilinear z y ys :=
    isComplexAntilinear_complexAntilinearPart (AlmostComplexStructure.square_neg _)
      (AlmostComplexStructure.square_neg _) _
  contMDiffOn_continuousLinearMapAt_comp z y₀ := by
    have h := ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z)).contMDiff.comp_contMDiffOn
        (((α.val.contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv e (w α)
          (x.φ α z) y₀).comp contMDiffOn_fst
            (Set.mapsTo_fst_prod (t := (Set.univ : Set (Fin α.val.r → M))))).clm_apply
            ((x.contMDiff_markDirection_comp α (x.φ α).perm.symm).comp
              contMDiff_snd).contMDiffOn)
    refine ((Jfam x.p).contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_comp _
      contMDiffOn_fst _ (fun p hp ↦ by simpa using hp.1) (h.congr fun p _ ↦ ?_)).of_le
        (by simp)
    ext v
    simp only [LinearMap.flip_apply, LinearMap.comp_apply, Datum.pullbackIsoDerivₗ_apply]
    -- Both sides compose the same maps; `ContinuousLinearMap.flip_apply` does not fire, since
    -- the differential of `x.φ α` is typed by tangent spaces rather than by `ℂ →L[ℝ] ℂ`.
    rfl

/-- **The mark term** of a thickened map `x`, for unfoldings `w` of the charts at the points
`x.b α`, with parameters `(α : A) → α.val.E` and for the structure `Jfam x.p`: the sum over the
data `α` of the perturbation terms of the mark terms of `α` (`ThickenedMap.markTerm`), which
depend on the map `u` through `u z` and its values at the extra marks of `α`, each read on the
`α`-th parameter (`ThickenedMap.markPerturbation_toFun_apply`). It vanishes at `u = x.u`
(`ThickenedMap.markPerturbation_toFun_u`). -/
def markPerturbation : Perturbation x.curve.X ((α : A) → α.val.E) (Jfam x.p) :=
  ∑ α : A, (Perturbation.ofMultipointLinear (fun k ↦ (x.marking α).point (.inr k))
    (x.isMultipointTerm_markTerm w α)).comp (ContinuousLinearMap.proj α)

/-- The value of the mark term of a thickened map: the sum over the data `α` of the mark terms of
`α` at `u z` and the values of `u` at the extra marks of `α`, applied to `e α`. -/
@[simp]
theorem markPerturbation_toFun_apply (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i)
    (e : (α : A) → α.val.E) :
    (x.markPerturbation w).toFun u z e =
      ∑ α : A, x.markTerm w α z (u z) (fun k ↦ u ((x.marking α).point (.inr k))) (e α) := by
  simp [markPerturbation, sum_apply]

/-- **The mark term vanishes at the map of a thickened map.** -/
@[simp]
theorem markPerturbation_toFun_u : (x.markPerturbation w).toFun x.u = 0 := by
  funext z
  ext1 e
  simp

/-- **The perturbation term of the regular locus** of a thickened map `x`, for unfoldings `w` of
the charts at the points `x.b α` ([Pardon2016], Definition 9.2.5): the sum of the frozen term
(`ThickenedMap.frozenPerturbation`) and the mark term (`ThickenedMap.markPerturbation`). Pardon's
term moves the extra marks with the map; this one depends on the map only through `u z` and its
values at the extra marks, and the mark term stands for the motion of the marks to first order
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

omit [T2Space M] in
/-- **The displacement from an extra mark along a smooth family.** Let `u` be a smooth family of
maps from the normalization (`StableMap.IsSmoothFamily`) with `u 0 = x.u`. At `t = 0`, the
displacement of `u t x_k` from the image of the `k`-th extra mark
(`ThickenedMap.markDisplacement`) has the same derivative as `t ↦ u t x_k`, since the
displacement has the identity as derivative at that image
(`ThickenedMap.hasMFDerivAt_markDisplacement`). -/
theorem hasMFDerivAt_markDisplacement_comp (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    (k : Fin α.val.r) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, F)
      (fun t ↦ x.markDisplacement α k (u t ((x.marking α).point (.inr k)))) 0
      (mfderiv 𝓘(ℝ) I (fun t ↦ u t ((x.marking α).point (.inr k))) 0) := by
  have hg : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t ((x.marking α).point (.inr k))) 0 :=
    (hu.contMDiff_apply_left _).mdifferentiable (by simp) 0
  have hd : HasMFDerivAt I 𝓘(ℝ, F) (x.markDisplacement α k) (u 0 ((x.marking α).point (.inr k)))
      (ContinuousLinearMap.id ℝ F) := congrFun h0 _ ▸ x.hasMFDerivAt_markDisplacement α k
  exact (hd.comp 0 hg.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)

/-- **The motion of the extra marks along a smooth family.** Let `u` be a smooth family of maps
from the normalization (`StableMap.IsSmoothFamily`) and `σ` a map of the indices of the extra
marks of `α`. The motion of the marks (`ThickenedMap.markDirection`) of the values of `u t` at the
extra marks, with its entries reindexed by `σ`, has at `t = 0` the derivative whose `j`-th entry
is `ThickenedMap.markDirectionL α (σ j)` after the derivative at `0` of the displacement of
`u t x_(σ j)` (`ThickenedMap.markDisplacement`). -/
theorem hasMFDerivAt_markDirection_comp (hu : IsSmoothFamily I u)
    (σ : Fin α.val.r → Fin α.val.r) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
      (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘ σ) 0
      (ContinuousLinearMap.pi fun j ↦ x.markDirectionL α (σ j) ∘L fderiv ℝ
        (fun t ↦ x.markDisplacement α (σ j) (u t ((x.marking α).point (.inr (σ j))))) 0) := by
  have hD (k : Fin α.val.r) :
      DifferentiableAt ℝ (fun t ↦ x.markDisplacement α k (u t ((x.marking α).point (.inr k)))) 0 :=
    mdifferentiableAt_iff_differentiableAt.1 <|
      ((x.contMDiff_markDisplacement α k).comp (hu.contMDiff_apply_left _)).mdifferentiable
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
        (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘ σ) 0 1 =
      fun j ↦ x.markDirectionL α (σ j) (variation I u ((x.marking α).point (.inr (σ j)))) := by
  rw [(hasMFDerivAt_markDirection_comp hu σ).mfderiv]
  funext j
  have h := (hasMFDerivAt_markDisplacement_comp hu h0 (σ j)).mfderiv
  rw [mfderiv_eq_fderiv] at h
  rw [variation_apply, Manifold.curveVelocity_apply, ← h]
  -- The vector `1` lies in `TangentSpace 𝓘(ℝ) 0`, which is `ℝ` only up to unfolding, so
  -- `ContinuousLinearMap.pi_apply` and `ContinuousLinearMap.comp_apply` do not rewrite the left
  -- side, and `NormedSpace.fromTangentSpace` is the identity of `ℝ` and of `F` by definition: the
  -- two sides agree up to these unfoldings.
  rfl

/-- **The followed marks move smoothly, with their derivative given by the mark correction.** Let
`u` be a smooth family of maps from the normalization (`StableMap.IsSmoothFamily`) with
`u 0 = x.u`, and let `x_k` be the `k`-th extra mark of `α`. Then there is a map `ζ`, smooth near
`t = 0`, with `ζ 0 = x_k`, such that for `t` near `0` the `k`-th followed mark of `u t` is `ζ t`
(`ThickenedMap.followedMarks`), whenever `u t` follows the marks, which it does for `t` near `0`
(`ThickenedMap.eventually_followsMarks`). The derivative of `ζ` at `0` is the correction
(`ThickenedMap.markCorrection`) of the derivative at `0` of the displacement of `u t x_k` from
`x.u x_k` (`ThickenedMap.markDisplacement`).

The point `ζ t` is the transverse intersection point of `u t` with the divisor that continues
`x_k`, by the implicit function theorem on the component of `x_k`
(`SymplecticGeometry.exists_contMDiffOn_mem_range_continuation_mfderiv`), where `u` is jointly
smooth on `ℝ × C i`; that `u t` meets the divisor at no other point of the neighbourhood of `x_k`
comes from the compactness of the components, on which `u t` is uniformly close to `x.u` by
joint continuity. The derivative of `ζ` is the one that keeps `u t (ζ t)` on the divisor to
first order; as in Pardon's moving marks ([Pardon2016], §9.1 and Definition 9.2.5). -/
theorem exists_contMDiffAt_followedMarks_eq_markCorrection (hu : IsSmoothFamily I u)
    (h0 : u 0 = x.u) (k : Fin α.val.r) :
    ∃ ζ : ℝ → Σ i, x.curve.X i, ζ 0 = (x.marking α).point (.inr k) ∧
      (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ ζ t) ∧
      (∀ᶠ t in 𝓝 0, ∀ h : x.FollowsMarks w α (u t), followedMarks h k = ζ t) ∧
      ∀ v : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 v = x.markCorrection α k
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, F)
          (fun t ↦ x.markDisplacement α k (u t ((x.marking α).point (.inr k)))) 0 v) := by
  obtain ⟨ζ, hζ0, hζs, hζd, hζ⟩ := x.exists_contMDiffAt_continuation_mem_markNbhd w α hu h0 k
  refine ⟨ζ, hζ0, hζs, ?_, fun v ↦ ?_⟩
  · filter_upwards [hζ] with t ⟨hN, hiff⟩ h
    exact (eq_followedMarks h hN ((hiff _ hN).2 rfl)).symm
  rw [(hasMFDerivAt_markDisplacement_comp hu h0 k).mfderiv]
  refine x.eq_markCorrection_of_mfderiv_add_mem α k ?_
  rw [show mfderiv 𝓘(ℝ, ℂ) I x.u ((x.marking α).point (.inr k)) =
    mfderiv 𝓘(ℝ, ℂ) I (u 0) ((x.marking α).point (.inr k)) by rw [h0]]
  exact hζd v

/-- **The followed marks, carried to the fibre, move to first order as `markDirection` says.** Let
`u` be a smooth family of maps from the normalization (`StableMap.IsSmoothFamily`) with
`u 0 = x.u`. Then there is a tuple `ζ t` of points of the normalization, starting at the extra
marks of `α`, such that for `t` near `0` the followed marks of `u t` are `ζ t`
(`ThickenedMap.followedMarks`), whenever `u t` follows the marks, which it does for `t` near `0`
(`ThickenedMap.eventually_followsMarks`). The tuple `(x.φ α).mapPosition (ζ t)` of positions of
the auxiliary marks of the fibre over `x.b α`, read in the charts of the normalization of that
fibre as the unfolding `w α` reads positions, is smooth near `t = 0`, and its derivative at `0` is
that of the motion of the marks (`ThickenedMap.markDirection`) of the values of `u t` at the
extra marks, with its entries indexed as the marks of the fibre: the `j`-th entry is the one of
the extra mark `(x.φ α).perm.symm j`, which `x.φ α` carries to the `j`-th auxiliary mark of the
fibre.

Componentwise this is the chain rule for `x.φ α` after the `k`-th followed mark, whose derivative
is the mark correction of that of the displacement
(`ThickenedMap.exists_contMDiffAt_followedMarks_eq_markCorrection`), while `markDirection` is
the differential of `x.φ α` applied to the mark correction of the displacement; as in Pardon's
moving marks ([Pardon2016], §9.1 and Definition 9.2.5). -/
theorem exists_hasMFDerivAt_mapPosition_followedMarks (hu : IsSmoothFamily I u)
    (h0 : u 0 = x.u) :
    ∃ ζ : ℝ → Fin α.val.r → Σ i, x.curve.X i, ζ 0 = (x.marking α).point ∘ Sum.inr ∧
      (∀ᶠ t in 𝓝 0, ∀ h : x.FollowsMarks w α (u t), followedMarks h = ζ t) ∧
      (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ)) ∞
        (fun t ↦ (x.φ α).mapPosition (ζ t)) t) ∧
      HasMFDerivAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : Fin α.val.r ↦ 𝓘(ℝ, ℂ))
        (fun t ↦ (x.φ α).mapPosition (ζ t)) 0
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
          (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘
            (x.φ α).perm.symm) 0) := by
  choose ζ hζ0 hζs hζf hζd using
    fun k ↦ x.exists_contMDiffAt_followedMarks_eq_markCorrection (w := w) hu h0 k
  have hZ : (fun t ↦ (x.φ α).mapPosition fun k ↦ ζ k t) =
      fun t j ↦ x.φ α (ζ ((x.φ α).perm.symm j) t) :=
    funext fun t ↦ funext fun j ↦ (x.φ α).mapPosition_apply _ j
  refine ⟨fun t k ↦ ζ k t, funext hζ0, ?_, ?_, ?_⟩ <;> beta_reduce <;> try rw [hZ]
  · filter_upwards [Filter.eventually_all.2 hζf] with t ht h
    exact funext fun k ↦ ht k h
  · filter_upwards [Filter.eventually_all.2 hζs] with t ht
    exact contMDiffAt_pi_iff.2 fun j ↦
      ((x.φ α).contMDiff_real _).comp t (ht ((x.φ α).perm.symm j))
  set σ := (x.φ α).perm.symm
  have hφd (k : Fin α.val.r) : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) (ζ k 0)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k)) : ℂ →L[ℝ] ℂ) := by
    rw [hζ0]
    exact ((x.φ α).mdifferentiableAt_real _).hasMFDerivAt
  rw [(hasMFDerivAt_markDirection_comp hu σ).mfderiv]
  refine hasMFDerivAt_pi fun j ↦ ((hφd _).comp 0
    ((hζs _).self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
  have h := hζd (σ j) v
  rw [mfderiv_eq_fderiv] at h
  -- The left side is read through the identification of the tangent spaces of the curve with
  -- `ℂ`, under which `ζ (σ j) 0` is the extra mark (`hζ0`) and `h` is stated in `F`.
  exact (congrArg
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr (σ j))) : ℂ →L[ℝ] ℂ) h).trans
      ((x.markDirectionL_apply α (σ j) _).symm.trans (ContinuousLinearMap.comp_apply _ _ _).symm)

end MarkTerm

end ThickenedMap

end StableMap

end SymplecticGeometry

end
