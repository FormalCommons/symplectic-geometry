/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening
public import SymplecticGeometry.Geometry.Symplectic.StableMap.InhomogeneousPerturbation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Manifold.Transversality.IntersectionContinuation
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic

/-!
# The regular locus of the thickened spaces

This file begins the regular locus of the thickened spaces of stable maps ([Pardon2016],
Definition 9.2.5) with the frozen perturbation term of a thickened map, the moving term, in which
the extra marks move with the map, and the perturbation term that the regular locus uses, the
frozen term plus a mark term.

* `SymplecticGeometry.StableMap.Datum.pullbackPerturbation J α φ`: for a thickening datum `α`
  and an isomorphism `φ` from a marked curve to a fibre of its chart, the perturbation term with
  parameters in the obstruction space `α.E` whose value at a map `u`, a point `z` and a vector
  `e` is the antilinear part, for the complex structure of the curve and for `J` at `u z`, of
  `α.pullback e φ u z` (`SymplecticGeometry.StableMap.Datum.pullback`). The pullback is only known
  to be differentiable in the point of the curve, so the term is built from
  `SymplecticGeometry.StableMap.Perturbation.ofPointwise`, which asks smoothness in `u z` alone
  (`SymplecticGeometry.StableMap.Datum.isPointwiseTerm_complexAntilinearPart_pullback`); since
  these terms are linear in `e`, it is
  `SymplecticGeometry.StableMap.Perturbation.ofPointwiseLinear` of them.
* `SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation x`: for a thickened map `x`, the
  sum over the data `α` of the terms of `α` along the fixed isomorphisms `x.φ α`, each read on
  the `α`-th factor of the parameters `(α : A) → α.val.E`, for the structure `Jfam x.p`. It is
  linear in the parameters, as every perturbation term is, and by the thickened equation
  `∂bar_{J_p} x.u` plus its value at `(x.u, x.e)` vanishes
  (`SymplecticGeometry.StableMap.ThickenedMap.delbar_add_frozenPerturbation_eq_zero`).

The isomorphisms `x.φ α` are held fixed in the frozen term. In Pardon's definition the extra
marks, and with them `φ α`, move with the map ([Pardon2016], §9.1 and Definition 9.2.5); the
moving term follows them, for unfoldings `w α` of the charts at the points `x.b α`
(`SymplecticGeometry.CurveChart.Unfolding`):

* `SymplecticGeometry.StableMap.ThickenedMap.markNbhd x w α k`: an open neighbourhood of the
  `k`-th extra mark of `α`, with no other extra mark in its closure, such that tuples of points of
  these neighbourhoods are carried by `x.φ α` into the open set of `w α`
  (`TauCeti.NodalGluing.AuxiliaryIso.mapPosition`).
* `SymplecticGeometry.StableMap.ThickenedMap.FollowsMarks x w α u`: each of these neighbourhoods
  has exactly one point that `u` sends into the divisor of `α`; these points are the followed
  marks (`SymplecticGeometry.StableMap.ThickenedMap.followedMarks`). The map `x.u` follows the
  marks, and its followed marks are the extra marks
  (`SymplecticGeometry.StableMap.ThickenedMap.followedMarks_u`).
* `SymplecticGeometry.StableMap.ThickenedMap.movingPullback x w α e u`: for a map `u` that follows
  the marks, the pullback of the perturbation of `e` along `x.φ α`, read with the extra marks
  moved to the followed marks, followed by the arrow of `w α` to a curve of the chart
  (`SymplecticGeometry.StableMap.ThickenedMap.movingIso`); for any other map, the pullback along
  `x.φ α`. It is linear in `e`, and at `u = x.u` it is the pullback along `x.φ α`
  (`SymplecticGeometry.StableMap.ThickenedMap.movingPullback_u`), since the arrow of an unfolding
  at the present position of the marks is an identity of the total space
  (`SymplecticGeometry.StableMap.Datum.pullback_trans_eq_of_fibreHomeomorph`).
  For a map that follows the marks, the moving term at `z` is the pullback along the arrow of the
  unfolding at `x.φ α z`, for the constant map with value `u z`, composed with the differential
  of `x.φ α` (`SymplecticGeometry.StableMap.ThickenedMap.movingPullback_eq_comp_of_followsMarks`,
  and `movingPullback_apply_of_followsMarks` on a tangent vector), by the pullback along a
  composite (`SymplecticGeometry.StableMap.Datum.pullback_trans`). The same holds for the
  pullback along `movingIso` of any map (`ThickenedMap.pullback_movingIso_apply`), and so the
  frozen pullback along `x.φ α` is, for every map, the pullback along the arrow of the unfolding
  at the present position of the marks, after the differential of `x.φ α`
  (`ThickenedMap.pullback_eq_comp_iso_center`).

The moving term is a plain function of the map, not a perturbation term: it has the meaning of
Pardon's term only near `x.u`. Near `x.u` the marks can be followed: along a smooth family `u`
(`SymplecticGeometry.StableMap.IsSmoothFamily`) with `u 0 = x.u`, for `t` near `0` the map `u t`
follows the extra marks, and its followed marks are positions `ζ t`, continuous at `t = 0`, that
start at the extra marks
(`SymplecticGeometry.StableMap.ThickenedMap.exists_continuousAt_followedMarks_eq`,
`ThickenedMap.eventually_followsMarks`, `ThickenedMap.eventually_followedMarks_mem`). Near each
mark this is the continuation of a transverse intersection point,
`SymplecticGeometry.exists_contMDiffOn_mem_range_continuation_mfderiv`, applied on the
component of the mark, where `u` is jointly smooth; on the rest of the closure of the
neighbourhood of the mark, a compact set that `x.u` sends off the divisor, `u t` stays off the
divisor for small `t` by joint continuity
(`SymplecticGeometry.StableMap.IsSmoothFamily.continuous_uncurry`).

Along an unfolding `w` of a chart at `b`, the pullback at a point `z` of the curve over `b`, off
its flag points, for the constant map with value `q`, is smooth jointly in the position `y` of the
marks and in `q`, read in a trivialization of `TM`; so is its antilinear part for an almost
complex structure of `M`
(`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_pullback_iso`,
`Datum.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso`). Near each
point the perturbation is the restriction of a smooth section of `Hom(TY, TM)` over `Y × M`, and
the pullback is that section, along a moving point of `Y × M`, composed with the differential of
the lift along `w.iso y`, which is smooth in `y` in tangent coordinates
(`CurveChart.Unfolding.contMDiffAt_inTangentCoordinates_mfderiv_normalizationLift_iso`); such a
composite is smooth by
`TauCeti.DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`.
The proof follows the one in the target point alone,
`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_pullback`.

The moving term changes with the positions of the marks, so the mark term needs the derivative of
this pullback in the marks:

* `SymplecticGeometry.StableMap.Datum.pullbackIsoDeriv α e w z q`: the differential, at the
  present position of the auxiliary marks, of the map sending a position `y ∈ w.U` to the
  pullback of the perturbation of `e` at `z` along `w.iso y`, for the constant map with value
  `q`. The pullback is smooth in `y` for every `z`
  (`SymplecticGeometry.StableMap.Datum.contMDiff_pullback_iso`), so the derivative is linear in
  `e`: it is the real linear map `Datum.pullbackIsoDerivₗ w z q` of `e`, so it is additive and
  homogeneous in `e` and commutes with finite sums (`Datum.pullbackIsoDeriv_add`,
  `Datum.pullbackIsoDeriv_smul`, `Datum.pullbackIsoDeriv_sum`). Read in a trivialization of `TM`,
  it is smooth in `q`, and so is its antilinear part
  (`Datum.contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv`,
  `Datum.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullbackIsoDeriv`), by
  Tau Ceti's `TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry`, the derivative at
  a fixed point of a jointly smooth family, applied to the joint smoothness above. It vanishes
  where the perturbation vanishes near the image of `z` (`Datum.pullbackIsoDeriv_eq_zero`), hence
  near the nodes and the marks (`Datum.eventually_pullbackIsoDeriv_eq_zero`).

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
(`ThickenedMap.hasMFDerivAt_markDisplacement`). Carried to the fibre by `x.φ α`, the tuple of
followed marks is then smooth near `t = 0` as a position of the auxiliary marks of the fibre, and
its derivative at `0` is that of `markDirection` at the values of `u t` at the extra marks, with
the entries reindexed by the permutation of `x.φ α`, since `mapPosition` puts the image of the
`k`-th mark at the place `(x.φ α).perm k`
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

namespace Datum

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] {d : FlagPairData ι Flag X}
  (J : SmoothAlmostComplexStructure I M) (α : Datum I M g n) {m : Marking d (Fin n ⊕ Fin α.r)}
  {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking)

/-- At each point `z` and target point `y`, the antilinear part, for the complex structure of the
component of `z` and for `J y`, of the pullback of the perturbation of `e` along `φ` for the
constant map with value `y` is a pointwise term. -/
theorem isPointwiseTerm_complexAntilinearPart_pullback (e : α.E) :
    Perturbation.IsPointwiseTerm J fun (z : Σ i, X i) (y : M) ↦
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt y).toLinearMap (α.pullback e φ (fun _ ↦ y) z) :
          ℂ →ₗ[ℝ] TangentSpace I y) where
  isComplexAntilinear z y :=
    isComplexAntilinear_complexAntilinearPart (AlmostComplexStructure.square_neg _)
      (AlmostComplexStructure.square_neg _) _
  contMDiffOn_continuousLinearMapAt_comp z y₀ :=
    (α.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback J e φ z y₀).of_le
      (by simp)

/-- **The perturbation term of a datum along an isomorphism** `φ` from a marked curve to a fibre
of its chart, with parameters in the obstruction space `α.E`: its value at a map `u`, a point `z`
and a vector `e` is the antilinear part, for the complex structure of the component of `z` and for
`J` at `u z`, of the pullback of the perturbation of `e` along `φ`
(`Datum.pullbackPerturbation_toFun_apply`). It is the perturbation term of the pointwise terms of
`Datum.isPointwiseTerm_complexAntilinearPart_pullback`, which are linear in `e`
(`Perturbation.ofPointwiseLinear`), as the composite of `Datum.pullbackₗ` at the constant map with
the antilinear part. -/
def pullbackPerturbation : Perturbation X α.E J :=
  Perturbation.ofPointwiseLinear (T := fun z y ↦
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt y).toLinearMap ∘ₗ α.pullbackₗ φ (fun _ ↦ y) z)
    fun e ↦ by
      simpa only [LinearMap.comp_apply, pullbackₗ_apply, LinearEquiv.coe_toLinearMap] using
        α.isPointwiseTerm_complexAntilinearPart_pullback J φ e

/-- The value of the perturbation term of a datum along `φ`: the antilinear part, for the complex
structure of the component of `z` and for `J (u z)`, of the pullback of the perturbation of `e`
along `φ`. -/
@[simp]
theorem pullbackPerturbation_toFun_apply (u : (Σ i, X i) → M) (z : Σ i, X i) (e : α.E) :
    (α.pullbackPerturbation J φ).toFun u z e = LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt (u z)).toLinearMap (α.pullback e φ u z)) := by
  rw [pullbackPerturbation, Perturbation.ofPointwiseLinear_toFun_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, pullbackₗ_apply, LinearEquiv.coe_toLinearMap,
    ← α.pullback_eq_pullback_const e φ u z]

omit [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] in
/-- **The pullback along an arrow followed by an identity of the total space.** If `ψ` acts as
`φ`, and `f` is an arrow from the curve over `b`, with any marking, to the curve over `b'` that
sends each point to itself in the total space of the chart, then the pullback along `ψ` followed
by `f` is the pullback along `φ`: such an arrow lies over `b' = b` and acts as the identity. -/
theorem pullback_trans_eq_of_fibreHomeomorph (e : α.E) {m m' : Marking d (Fin n ⊕ Fin α.r)}
    {b b' : α.chart.B} {m₁ : Marking (α.chart.fibre b).data (Fin n ⊕ Fin α.r)}
    (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m m₁) (f : AuxiliaryIso 𝓘(ℂ) ∞ m₁ (α.chart.fibre b').marking)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (α.chart.fibre b).marking) (hψ : ∀ z, ψ z = φ z)
    (hf : ∀ z, (α.chart.fibreHomeomorph b' (Quotient.mk _ (f z)) : α.chart.X) =
      α.chart.fibreHomeomorph b (Quotient.mk _ z))
    (u : (Σ i, X i) → M) : α.pullback e (ψ.trans f) u = α.pullback e φ u := by
  obtain rfl : b' = b := α.chart.eq_of_fibreHomeomorph _ hf
  have hf' := α.chart.toIso_eq_refl_of_fibreHomeomorph f hf
  refine α.pullback_congr e (funext fun z ↦ ?_) u
  rw [AuxiliaryIso.trans_apply, ← AuxiliaryIso.coe_toIso f, hf', Iso.refl_apply, hψ]

end Datum

namespace Datum

/-! ### Smoothness of the pullback along an unfolding -/

section Unfolding

variable (α : Datum I M g n) (e : α.E) {b : α.chart.B} (w : α.chart.Unfolding b)
  {z : Σ i, (α.chart.fibre b).X i}

/-- **The pullback along an unfolding is smooth in the marks and the target point.** For a point
`z` of the normalization of the curve over `b`, not a flag point, the pullback of the perturbation
of `e` at `z` along the arrow `w.iso y` of an unfolding, for the constant map with value `q`, read
in the trivialization of the tangent bundle of `M` at `q₀`, is smooth in `(y, q)` on
`w.U × (chartAt H q₀).source`.

Near a point `(y₀, q₁)`, the perturbation is a smooth section `A` of `Hom(TY, TM)` over
`Y × M`, and the pullback is `A` at `(L y, q)`, `L y` the lift of `w.iso y z` to the smooth locus,
applied to the differential at `z` of the lift along `w.iso y`
(`Datum.pullback_apply_eq_of_coe_eq`). That differential is smooth in `y` in tangent coordinates
(`CurveChart.Unfolding.contMDiffAt_inTangentCoordinates_mfderiv_normalizationLift_iso`), so the
composite is smooth by
`TauCeti.DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_pullback_iso
    (hz : z ∉ flagPointSet (α.chart.fibre b).data) (q₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) ((ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)).prod I)
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : w.U × M ↦ (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2 ∘L
        LinearMap.toContinuousLinearMap
          (α.pullback e (w.iso p.1) (fun _ ↦ p.2) z : ℂ →ₗ[ℝ] TangentSpace I p.2))
      (Set.univ ×ˢ (chartAt H q₀).source) := by
  rintro ⟨y₀, q₁⟩ ⟨-, hq₁⟩
  -- The lift of the image of `z` to the smooth locus, as a function of the marks.
  set L : w.U → α.chart.Y := fun y ↦ α.chart.normalizationLift (w.base y) ((w.iso y).toIso z)
  have hL : ContMDiffAt (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) ∞ L y₀ :=
    (w.contMDiffAt_normalizationLift_iso hz y₀).comp y₀ (contMDiffAt_id.prodMk contMDiffAt_const)
  have hL' := hL.comp (y₀, q₁)
    (contMDiffAt_fst (I := ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)) (J := I))
  -- Near `(L y₀, q₁)` the perturbation is the restriction of a smooth section `A`.
  obtain ⟨A, hA⟩ :=
    NodalCurveFamily.mem_smoothRelativeForms_iff.mp (α.perturbation_mem_smoothRelativeForms e)
      (L y₀, q₁)
  -- `A` at `(L y, q)`, after the differential at `z` of the lift along `w.iso y` (smooth in
  -- `y` in tangent coordinates), read at `q₀`.
  have hR := DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp A
    (IQ := 𝓘(ℝ, ℂ)) (b := fun p : w.U × M ↦ (L p.1, p.2)) (hL'.prodMk contMDiffAt_snd)
    ((w.contMDiffAt_inTangentCoordinates_mfderiv_normalizationLift_iso hz y₀).comp (y₀, q₁)
      contMDiffAt_fst) hq₁
  refine (hR.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(hL'.continuousAt.prodMk continuousAt_snd).preimage_mem_nhds hA]
    with ⟨y, q⟩ hy
  ext v
  have hzy : (w.iso y).toIso z ∉ flagPointSet (α.chart.fibre (w.base y)).data :=
    (Iso.apply_mem_flagPointSet_iff _ z).not.mpr hz
  -- The differential at `z` of the lift along `w.iso y`.
  set D := mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ))
    (fun z' ↦ α.chart.normalizationLift (w.base y) ((w.iso y).toIso z')) z
  have hV : (α.chart.verticalDeriv (w.base y) ((w.iso y).toIso z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (w.iso y).toIso z v) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) (L y)) = D v :=
    α.chart.coe_verticalDeriv_mfderiv_apply _ ((w.iso y).toIso.mdifferentiableAt_real z) hzy v
  have hP : LinearMap.toContinuousLinearMap (α.pullback e (w.iso y) (fun _ ↦ q) z) v =
      A.tangentHom (L y, q) (D v) := by
    rw [LinearMap.coe_toContinuousLinearMap']
    refine (pullback_apply ..).trans ?_
    rw [← AuxiliaryIso.coe_toIso (w.iso y)]
    exact (hy _).trans (congrArg (A.tangentHom (L y, q)) hV)
  -- Both sides are the trivialization at `q₀` applied to `hP`'s two sides, through the
  -- compositions of continuous linear maps.
  exact congrArg _ hP

/-- **The antilinear part of the pullback along an unfolding is smooth in the marks and the
target point.** For a point `z` of the normalization of the curve over `b`, not a flag point, the
complex-antilinear part, for the complex structure of the component of `z` and for `J` at `q`, of
the pullback of the perturbation of `e` at `z` along the arrow `w.iso y` of an unfolding, for the
constant map with value `q`, read in the trivialization of the tangent bundle of `M` at `q₀`, is
smooth in `(y, q)` on `w.U × (chartAt H q₀).source`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback_iso
    (J : SmoothAlmostComplexStructure I M) (hz : z ∉ flagPointSet (α.chart.fibre b).data)
    (q₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) ((ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)).prod I)
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : w.U × M ↦ (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ p.2 ∘L
        LinearMap.toContinuousLinearMap (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            ((α.chart.fibre b).X z.1)).almostComplexStructureAt z.2).toLinearMap
          (J.almostComplexStructureAt p.2).toLinearMap
          (α.pullback e (w.iso p.1) (fun _ ↦ p.2) z) : ℂ →ₗ[ℝ] TangentSpace I p.2))
      (Set.univ ×ˢ (chartAt H q₀).source) :=
  J.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_comp _ contMDiffOn_snd _
    (fun _ hp ↦ by simpa using hp.2)
    (α.contMDiffOn_continuousLinearMapAt_comp_pullback_iso e w hz q₀)

/-! ### The derivative of the pullback along an unfolding in the marks -/

/-- **The pullback along an unfolding is smooth in the marks.** For every point `z` of the
normalization of the curve over `b` and every `q : M`, the pullback of the perturbation of `e` at
`z` along the arrow `w.iso y` of an unfolding, for the constant map with value `q`, is smooth in
`y ∈ w.U`. At a flag point `z` it vanishes for every `y`; elsewhere this is
`Datum.contMDiffOn_continuousLinearMapAt_comp_pullback_iso` at `q₀ = q`, where the trivialization
at `q` is the identity over `q`. -/
theorem contMDiff_pullback_iso (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    ContMDiff (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun y : w.U ↦ LinearMap.toContinuousLinearMap
        (α.pullback e (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q)) := by
  by_cases hz : z ∈ flagPointSet (α.chart.fibre b).data
  · refine (contMDiff_const (c := (0 : ℂ →L[ℝ] F))).congr fun y ↦ ?_
    have h0 := α.pullback_eq_zero_of_mem e (w.iso y) (fun _ ↦ q) (z := z)
      ((AuxiliaryIso.apply_mem_flagPointSet_iff _ z).mpr hz)
    ext v
    exact LinearMap.congr_fun h0 v
  refine ((α.contMDiffOn_continuousLinearMapAt_comp_pullback_iso e w hz q).comp_contMDiff
    (contMDiff_id.prodMk contMDiff_const) fun _ ↦ ⟨trivial, mem_chart_source H q⟩).congr
      fun y ↦ ?_
  ext v
  exact (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self q _).symm

/-- **The derivative of the pullback along an unfolding in the marks.** For a point `z` of the
normalization of the curve over `b` and `q : M`, the differential, at the present position of the
auxiliary marks, of the map that sends a position `y ∈ w.U` of the marks to the pullback of the
perturbation of `e` at `z` along `w.iso y`, for the constant map with value `q`. Its value on a
vector `v` of the space of tuples is a real linear map from the tangent space at `z` to
`T_q M`. -/
def pullbackIsoDeriv (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    (Fin α.r → ℂ) →L[ℝ] ℂ →L[ℝ] F :=
  mfderiv (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
    𝓘(ℝ, ℂ →L[ℝ] F)
    (fun y : w.U ↦ LinearMap.toContinuousLinearMap
      (α.pullback e (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q)) ⟨_, w.center_mem⟩

theorem pullbackIsoDeriv_def (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv e w z q =
      mfderiv (M' := ℂ →L[ℝ] F) (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
        𝓘(ℝ, ℂ →L[ℝ] F)
        (fun y : w.U ↦ LinearMap.toContinuousLinearMap
          (α.pullback e (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q))
        ⟨_, w.center_mem⟩ :=
  (rfl)

/-- The derivative of the pullback along an unfolding vanishes when the pullback vanishes for the
positions of the marks near their present position. -/
theorem pullbackIsoDeriv_eq_zero_of_eventually {z : Σ i, (α.chart.fibre b).X i} {q : M}
    (h : ∀ᶠ y in 𝓝 (⟨_, w.center_mem⟩ : w.U), α.pullback e (w.iso y) (fun _ ↦ q) z = 0) :
    α.pullbackIsoDeriv e w z q = 0 := by
  have h' : (fun y : w.U ↦ (LinearMap.toContinuousLinearMap
      (α.pullback e (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q) : ℂ →L[ℝ] F))
        =ᶠ[𝓝 (⟨_, w.center_mem⟩ : w.U)] fun _ ↦ 0 := by
    filter_upwards [h] with y hy
    ext v
    exact LinearMap.congr_fun hy v
  rw [pullbackIsoDeriv_def, h'.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  rfl

/-- The derivative of the pullback along an unfolding vanishes at the flag points, where the
pullback vanishes for every position of the marks. -/
theorem pullbackIsoDeriv_eq_zero_of_mem {z : Σ i, (α.chart.fibre b).X i}
    (hz : z ∈ flagPointSet (α.chart.fibre b).data) (q : M) : α.pullbackIsoDeriv e w z q = 0 :=
  α.pullbackIsoDeriv_eq_zero_of_eventually e w <| .of_forall fun y ↦
    α.pullback_eq_zero_of_mem e (w.iso y) _
      ((AuxiliaryIso.apply_mem_flagPointSet_iff _ z).mpr hz)

variable {α e w} in
/-- **The derivative of the pullback along an unfolding vanishes where the perturbation vanishes
near the point.** If the perturbation of `e` vanishes at every point of the smooth locus whose
image in the total space is near the image of `z`, then the derivative at `z` is zero, for every
`q`. -/
theorem pullbackIsoDeriv_eq_zero {z : Σ i, (α.chart.fibre b).X i}
    (h : ∀ᶠ x in 𝓝 (α.chart.fibreHomeomorph b (Quotient.mk _ z) : α.chart.X), ∀ p : α.chart.Y × M,
      α.chart.family.incl p.1 = x → (α.perturbation e : α.chart.family.RelativeForms I M) p = 0)
    (q : M) : α.pullbackIsoDeriv e w z q = 0 := by
  by_cases hz : z ∈ flagPointSet (α.chart.fibre b).data
  · exact α.pullbackIsoDeriv_eq_zero_of_mem e w hz q
  refine α.pullbackIsoDeriv_eq_zero_of_eventually e w ?_
  have hc := (w.continuous_fibreHomeomorph_iso hz).continuousAt (x := ⟨_, w.center_mem⟩)
  rw [ContinuousAt, w.fibreHomeomorph_iso_center z] at hc
  filter_upwards [hc h] with y hy
  have hzy : (w.iso y).toIso z ∉ flagPointSet (α.chart.fibre (w.base y)).data :=
    (Iso.apply_mem_flagPointSet_iff _ z).not.mpr hz
  ext v
  exact (pullback_apply ..).trans (LinearMap.congr_fun
    (hy (α.chart.normalizationLift (w.base y) ((w.iso y).toIso z), q)
      (α.chart.normalizationLift_spec _ hzy).1) _)

variable {α e w} in
/-- **The derivative of the pullback along an unfolding vanishes near the nodes and the marks**:
on a neighbourhood of the nodes and the marks of the fibres in the total space of the chart, the
derivative vanishes at every point `z` of the normalization of the curve over `b` whose image lies
there, for every `q`. -/
theorem eventually_pullbackIsoDeriv_eq_zero :
    ∀ᶠ x in 𝓝ˢ (α.chart.family.nodes ∪ α.chart.markSet), ∀ z : Σ i, (α.chart.fibre b).X i,
      (α.chart.fibreHomeomorph b (Quotient.mk _ z) : α.chart.X) = x →
        ∀ q, α.pullbackIsoDeriv e w z q = 0 := by
  filter_upwards [(NodalCurveFamily.mem_relativeFormsVanishingNear_iff.mp
    (α.perturbation_mem_relativeFormsVanishingNear e)).eventually_nhdsSet] with x hx z hz
  exact pullbackIsoDeriv_eq_zero (hz ▸ hx)

/-- The derivative in the marks of the pullback along an unfolding, at `z` and for the constant
map with value `q`, as a real linear map of the vector of the obstruction space:
`e ↦ α.pullbackIsoDeriv e w z q`. -/
def pullbackIsoDerivₗ (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.E →ₗ[ℝ] (Fin α.r → ℂ) →L[ℝ] ℂ →L[ℝ] F where
  toFun e := α.pullbackIsoDeriv e w z q
  map_add' e e' := by
    refine ((((α.contMDiff_pullback_iso e w z q).mdifferentiableAt (by simp)).hasMFDerivAt.add
      ((α.contMDiff_pullback_iso e' w z q).mdifferentiableAt (by simp)).hasMFDerivAt)
        |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).mfderiv
    ext v
    exact LinearMap.congr_fun (α.pullback_add e e' (w.iso y) (fun _ ↦ q) z) v
  map_smul' t e := by
    refine ((((α.contMDiff_pullback_iso e w z q).mdifferentiableAt
      (by simp)).hasMFDerivAt.const_smul t).congr_of_eventuallyEq
        (.of_forall fun y ↦ ?_)).mfderiv
    ext v
    exact LinearMap.congr_fun (α.pullback_smul t e (w.iso y) (fun _ ↦ q) z) v

/-- The bundled derivative at `e` is the derivative of the pullback of the perturbation of
`e`. -/
@[simp]
theorem pullbackIsoDerivₗ_apply (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDerivₗ w z q e = α.pullbackIsoDeriv e w z q :=
  (rfl)

/-- The derivative of the pullback of the zero vector along an unfolding is zero. -/
@[simp]
theorem pullbackIsoDeriv_zero (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv 0 w z q = 0 :=
  map_zero (α.pullbackIsoDerivₗ w z q)

/-- The derivative of the pullback along an unfolding is additive in the vector of the
obstruction space. -/
theorem pullbackIsoDeriv_add (e' : α.E) (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv (e + e') w z q =
      α.pullbackIsoDeriv e w z q + α.pullbackIsoDeriv e' w z q :=
  map_add (α.pullbackIsoDerivₗ w z q) e e'

/-- The derivative of the pullback along an unfolding of a finite sum of vectors of the
obstruction space is the sum of the derivatives. -/
theorem pullbackIsoDeriv_sum {κ : Type*} (s : Finset κ) (e : κ → α.E)
    (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv (∑ k ∈ s, e k) w z q = ∑ k ∈ s, α.pullbackIsoDeriv (e k) w z q :=
  map_sum (α.pullbackIsoDerivₗ w z q) e s

/-- The derivative of the pullback along an unfolding is homogeneous in the vector of the
obstruction space. -/
theorem pullbackIsoDeriv_smul (t : ℝ) (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv (t • e) w z q = t • α.pullbackIsoDeriv e w z q :=
  map_smul (α.pullbackIsoDerivₗ w z q) t e

/-- **The derivative of the pullback along an unfolding is smooth in the target point.** For a
point `z` of the normalization of the curve over `b`, the derivative in the marks of the pullback
of the perturbation of `e` at `z` along `w.iso y`, for the constant map with value `q`, read in
the trivialization of the tangent bundle of `M` at `q₀`, is smooth in `q` on the chart source at
`q₀`. This follows from the joint smoothness
`Datum.contMDiffOn_continuousLinearMapAt_comp_pullback_iso` by Tau Ceti's
`TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv
    (z : Σ i, (α.chart.fibre b).X i) (q₀ : M) :
    ContMDiffOn I 𝓘(ℝ, (Fin α.r → ℂ) →L[ℝ] ℂ →L[ℝ] F) ∞
      (fun q ↦ ContinuousLinearMap.compL ℝ ℂ F F
        ((trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ q) ∘L
          α.pullbackIsoDeriv e w z q)
      (chartAt H q₀).source := by
  by_cases hz : z ∈ flagPointSet (α.chart.fibre b).data
  · refine contMDiffOn_const (c := 0).congr fun q _ ↦ ?_
    rw [α.pullbackIsoDeriv_eq_zero_of_mem e w hz, ContinuousLinearMap.comp_zero]
  intro q₁ hq₁
  set T := trivializationAt F (TangentSpace I) q₀
  set c : w.U := ⟨_, w.center_mem⟩
  -- The pullback along `w.iso y` read in `T`, as a function of `q` and `y`.
  set G : M → w.U → ℂ →L[ℝ] F := fun q y ↦ T.continuousLinearMapAt ℝ q ∘L
    LinearMap.toContinuousLinearMap
      (α.pullback e (w.iso y) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q)
  have hG : ContMDiffAt (I.prod (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)))
      𝓘(ℝ, ℂ →L[ℝ] F) ∞ (Function.uncurry G) (q₁, c) :=
    ((α.contMDiffOn_continuousLinearMapAt_comp_pullback_iso e w hz q₀).contMDiffAt
      (prod_mem_nhds Filter.univ_mem ((chartAt H q₀).open_source.mem_nhds hq₁))).comp (q₁, c)
      (contMDiffAt_snd.prodMk contMDiffAt_fst)
  refine ((TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry hG
    (by simp)).congr_of_eventuallyEq (.of_forall fun q ↦ ?_)).contMDiffWithinAt
  -- The differential of `G q` is that of the pullback followed by the trivialization at `q`.
  -- The `mfderiv` in `pullbackIsoDeriv` unfolds here to `mvfderiv`, its value in `ℂ →L[ℝ] F`.
  exact ((ContinuousLinearMap.compL ℝ ℂ F F (T.continuousLinearMapAt ℝ q)).mvfderiv_comp
    ((α.contMDiff_pullback_iso e w z q).mdifferentiableAt (by simp))).symm

/-- **The antilinear part of the derivative of the pullback along an unfolding is smooth in the
target point.** For a point `z` of the normalization of the curve over `b` and a direction `v` of
the space of tuples, the complex-antilinear part, for the complex structure of the component of
`z` and for `J` at `q`, of the derivative in the marks at `v` of the pullback of the perturbation
of `e` at `z`, for the constant map with value `q`, read in the trivialization of the tangent
bundle of `M` at `q₀`, is smooth in `q` on the chart source at `q₀`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullbackIsoDeriv
    (J : SmoothAlmostComplexStructure I M) (z : Σ i, (α.chart.fibre b).X i) (v : Fin α.r → ℂ)
    (q₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) I 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun q ↦ (trivializationAt F (TangentSpace I) q₀).continuousLinearMapAt ℝ q ∘L
        LinearMap.toContinuousLinearMap (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            ((α.chart.fibre b).X z.1)).almostComplexStructureAt z.2).toLinearMap
          (J.almostComplexStructureAt q).toLinearMap
          ((α.pullbackIsoDeriv e w z q v : ℂ →ₗ[ℝ] F) : ℂ →ₗ[ℝ] TangentSpace I q)))
      (chartAt H q₀).source :=
  J.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart _ _
    (fun _ hq ↦ by simpa using hq)
    ((α.contMDiffOn_continuousLinearMapAt_comp_pullbackIsoDeriv e w z q₀).clm_apply
      contMDiffOn_const)

end Unfolding

end Datum

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} (x : ThickenedMap Jfam β A)

/-- **The frozen perturbation term** of a thickened map `x`, for the structure `Jfam x.p` on the
normalization of its curve, with parameters `(α : A) → α.val.E`: the sum over the data `α` of the
perturbation terms of `α` along the fixed isomorphisms `x.φ α`, each read on the `α`-th
parameter. Its value at a map `u`, a point `z` and parameters `e` is the sum over `α` of the
antilinear parts, for `Jfam x.p` at `u z`, of the pullbacks of the perturbations of `e α` along
`x.φ α` (`ThickenedMap.frozenPerturbation_toFun_apply`), so it depends on `u` only through
`u z`. -/
def frozenPerturbation : Perturbation x.curve.X ((α : A) → α.val.E) (Jfam x.p) :=
  ∑ α : A, (α.val.pullbackPerturbation (Jfam x.p) (x.φ α)).comp (ContinuousLinearMap.proj α)

/-- The value of the frozen perturbation term of a thickened map `x`: the sum over the data `α`
of the antilinear parts, for the complex structure of the curve and for `Jfam x.p` at `u z`, of
the pullbacks of the perturbations of `e α` along `x.φ α`. -/
@[simp]
theorem frozenPerturbation_toFun_apply (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i)
    (e : (α : A) → α.val.E) :
    x.frozenPerturbation.toFun u z e = ∑ α : A, LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u z)).toLinearMap
        (α.val.pullback (e α) (x.φ α) u z)) := by
  simp [frozenPerturbation, sum_apply]

/-- **The thickened equation through the frozen term**: at the map and the vectors of a thickened
map `x`, `∂bar_{J_p} x.u` plus the frozen perturbation term vanishes at every point. -/
theorem delbar_add_frozenPerturbation_eq_zero (z : Σ i, x.curve.X i) :
    delbar (Jfam x.p) x.u z + x.frozenPerturbation.toFun x.u z x.e = 0 := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [frozenPerturbation_toFun_apply, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_zero]
  simpa using x.delbar_add_sum_eq_zero z

/-! ### The moving term -/

section MovingPullback

variable (w : ∀ α : A, α.val.chart.Unfolding (x.b α)) (α : A)

/-- Neighbourhoods of the extra marks of a datum: open, each containing its mark and no other
mark in its closure, and with product carried by `x.φ α` into the open set of the unfolding. -/
theorem exists_markNbhd : ∃ N : Fin α.val.r → Set (Σ i, x.curve.X i),
    (∀ k, IsOpen (N k)) ∧ (∀ k, (x.marking α).point (.inr k) ∈ N k) ∧
    (∀ j k, j ≠ k → (x.marking α).point (.inr j) ∉ closure (N k)) ∧
    Set.univ.pi N ⊆ (x.φ α).mapPosition ⁻¹' (w α).U := by
  have hS : (x.φ α).mapPosition ⁻¹' (w α).U ∈ 𝓝 ((x.marking α).point ∘ Sum.inr) :=
    ((w α).U.isOpen.preimage (x.φ α).continuous_mapPosition).mem_nhds
      (by simpa using (w α).center_mem)
  rw [nhds_pi, Filter.mem_pi'] at hS
  obtain ⟨s, t, ht, hst⟩ := hS
  have hO (k : Fin α.val.r) : t k ∩ {z | ∀ j, j ≠ k → z ≠ (x.marking α).point (.inr j)} ∈
      𝓝 ((x.marking α).point (.inr k)) := by
    refine Filter.inter_mem (ht k) (Filter.eventually_all.2 fun j ↦ ?_)
    by_cases hjk : j = k
    · exact .of_forall fun _ h ↦ (h hjk).elim
    · filter_upwards [compl_singleton_mem_nhds fun h ↦
        hjk (Sum.inr_injective ((x.marking α).point_injective h)).symm] with z hz _
      exact hz
  choose C hC hCc hCs using fun k ↦ exists_mem_nhds_isClosed_subset (hO k)
  refine ⟨fun k ↦ interior (C k), fun k ↦ isOpen_interior,
    fun k ↦ mem_interior_iff_mem_nhds.mpr (hC k), fun j k hjk h ↦ ?_,
    fun y hy ↦ hst fun k _ ↦ (hCs k (interior_subset (hy k trivial))).1⟩
  exact (hCs k (closure_minimal interior_subset (hCc k) h)).2 j hjk rfl

/-- **The neighbourhoods of the extra marks** of a datum `α` in which the moving term looks for
the points that a map sends into the divisor of `α`: the `k`-th is an open set that contains the
`k`-th extra mark of `x` and no other extra mark in its closure, and a tuple with its `k`-th point
in the `k`-th set, for each `k`, is carried by `x.φ α` into the open set of the unfolding `w α`. -/
def markNbhd (k : Fin α.val.r) : Set (Σ i, x.curve.X i) :=
  (x.exists_markNbhd w α).choose k

/-- The neighbourhoods of the extra marks are open. -/
theorem isOpen_markNbhd (k : Fin α.val.r) : IsOpen (x.markNbhd w α k) :=
  (x.exists_markNbhd w α).choose_spec.1 k

/-- The `k`-th neighbourhood contains the `k`-th extra mark. -/
theorem point_inr_mem_markNbhd (k : Fin α.val.r) :
    (x.marking α).point (.inr k) ∈ x.markNbhd w α k :=
  (x.exists_markNbhd w α).choose_spec.2.1 k

/-- The closure of the `k`-th neighbourhood contains no other extra mark. -/
theorem point_inr_notMem_closure_markNbhd {j k : Fin α.val.r} (hjk : j ≠ k) :
    (x.marking α).point (.inr j) ∉ closure (x.markNbhd w α k) :=
  (x.exists_markNbhd w α).choose_spec.2.2.1 j k hjk

/-- A tuple with its `k`-th point in the `k`-th neighbourhood, for each `k`, is carried by `x.φ α`
into the open set of the unfolding `w α`. -/
theorem mapPosition_mem_of_forall_mem_markNbhd {t : Fin α.val.r → Σ i, x.curve.X i}
    (ht : ∀ k, t k ∈ x.markNbhd w α k) : (x.φ α).mapPosition t ∈ (w α).U :=
  (x.exists_markNbhd w α).choose_spec.2.2.2 fun k _ ↦ ht k

/-- **A map follows the extra marks** of a datum `α`: for each `k`, exactly one point of the
`k`-th neighbourhood `x.markNbhd w α k` is sent into the divisor of `α`. -/
def FollowsMarks (u : (Σ i, x.curve.X i) → M) : Prop :=
  ∀ k, ∃! z, z ∈ x.markNbhd w α k ∧ z ∈ transversePoints u α.val.divisor

/-- A map follows the extra marks of `α` if and only if, for each `k`, exactly one point of the
`k`-th neighbourhood is sent into the divisor of `α`. -/
theorem followsMarks_iff (u : (Σ i, x.curve.X i) → M) : x.FollowsMarks w α u ↔
    ∀ k, ∃! z, z ∈ x.markNbhd w α k ∧ z ∈ transversePoints u α.val.divisor :=
  Iff.rfl

variable {x w α} {u : (Σ i, x.curve.X i) → M}

/-- **The extra marks followed** by a map that follows them: the `k`-th is the point of the
`k`-th neighbourhood that the map sends into the divisor. -/
def followedMarks (h : x.FollowsMarks w α u) (k : Fin α.val.r) : Σ i, x.curve.X i :=
  (h k).exists.choose

/-- The `k`-th followed mark lies in the `k`-th neighbourhood. -/
theorem followedMarks_mem_markNbhd (h : x.FollowsMarks w α u) (k : Fin α.val.r) :
    followedMarks h k ∈ x.markNbhd w α k :=
  (h k).exists.choose_spec.1

/-- The map sends each followed mark into the divisor. -/
theorem followedMarks_mem_transversePoints (h : x.FollowsMarks w α u) (k : Fin α.val.r) :
    followedMarks h k ∈ transversePoints u α.val.divisor :=
  (h k).exists.choose_spec.2

/-- The point of the `k`-th neighbourhood that a map following the marks sends into the divisor
is the `k`-th followed mark. -/
theorem eq_followedMarks (h : x.FollowsMarks w α u) {k : Fin α.val.r} {z : Σ i, x.curve.X i}
    (hz : z ∈ x.markNbhd w α k) (hu : z ∈ transversePoints u α.val.divisor) :
    z = followedMarks h k :=
  (h k).unique ⟨hz, hu⟩ (h k).exists.choose_spec

/-- The followed marks, carried by `x.φ α`, lie in the open set of the unfolding. -/
theorem mapPosition_followedMarks_mem (h : x.FollowsMarks w α u) :
    (x.φ α).mapPosition (followedMarks h) ∈ (w α).U :=
  x.mapPosition_mem_of_forall_mem_markNbhd w α (followedMarks_mem_markNbhd h)

/-- The followed marks are a position of the extra marks. -/
theorem followedMarks_mem_auxiliaryPositions (h : x.FollowsMarks w α u) :
    followedMarks h ∈ (x.marking α).auxiliaryPositions :=
  (x.φ α).mapPosition_mem_auxiliaryPositions_iff.mp
    ((w α).subset_auxiliaryPositions (mapPosition_followedMarks_mem h))

variable (x w α)

/-- **The map of a thickened map follows its extra marks**, and they are its followed marks. -/
theorem followsMarks_u : x.FollowsMarks w α x.u := by
  intro k
  refine ⟨_, ⟨x.point_inr_mem_markNbhd w α k, ?_⟩, fun z ⟨hz, hu⟩ ↦ ?_⟩
  · exact x.marking_point_inr_mem_transversePoints α k
  · rw [← x.range_marking_point_inr α] at hu
    obtain ⟨j, rfl⟩ := hu
    by_contra hjk
    exact x.point_inr_notMem_closure_markNbhd w α
      (fun h ↦ hjk (congrArg (fun j ↦ (x.marking α).point (.inr j)) h)) (subset_closure hz)

/-- The followed marks of the map of a thickened map are its extra marks. -/
theorem followedMarks_u : followedMarks (x.followsMarks_u w α) = (x.marking α).point ∘ Sum.inr :=
  funext fun k ↦ (eq_followedMarks _ (x.point_inr_mem_markNbhd w α k)
    (x.marking_point_inr_mem_transversePoints α k)).symm

variable {x w α}

/-- **The arrow along which the moving term pulls back**, for a map `u` that follows the extra
marks of `α`: the isomorphism `x.φ α`, from the curve with the extra marks moved to the followed
marks to the curve over `x.b α` with its auxiliary marks moved to their image, followed by the
arrow `iso` of the unfolding there to a curve of the chart. -/
noncomputable def movingIso (h : x.FollowsMarks w α u) :
    AuxiliaryIso 𝓘(ℂ) ∞ ((x.marking α).withAuxiliary (followedMarks h)
        (followedMarks_mem_auxiliaryPositions h))
      (α.val.chart.fibre ((w α).base ⟨_, mapPosition_followedMarks_mem h⟩)).marking :=
  ((x.φ α).withAuxiliary _ _).trans ((w α).iso ⟨_, mapPosition_followedMarks_mem h⟩)

/-- The arrow along which the moving term pulls back is `x.φ α` followed by the arrow `iso` of
the unfolding at the image of the followed marks. -/
theorem movingIso_apply (h : x.FollowsMarks w α u) (z : Σ i, x.curve.X i) :
    movingIso h z = ((w α).iso ⟨_, mapPosition_followedMarks_mem h⟩).toIso (x.φ α z) := by
  rw [movingIso]
  refine (AuxiliaryIso.trans_apply _ _ z).trans ?_
  rw [AuxiliaryIso.coe_withAuxiliary]
  rfl

/-- **The pullback along the moving arrow through the unfolding**, on a tangent vector: for a map
`u` that follows the extra marks of `α` and any map `u'`, the pullback along `movingIso h` for
`u'` at `z`, on `v`, is the pullback along the arrow `iso` of the unfolding `w α` at the image of
the followed marks of `u`, at `x.φ α z` and for the constant map with value `u' z`, on the image
of `v` under the differential of `x.φ α` at `z`. -/
theorem pullback_movingIso_apply (e : α.val.E) (h : x.FollowsMarks w α u)
    (u' : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    α.val.pullback e (movingIso h) u' z v =
      α.val.pullback e ((w α).iso ⟨_, mapPosition_followedMarks_mem h⟩) (fun _ ↦ u' z)
        (x.φ α z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z v) := by
  rw [movingIso]
  refine (α.val.pullback_trans_apply e _ _ u' z v).trans ?_
  rw [AuxiliaryIso.coe_withAuxiliary]
  -- The two sides differ only in how the arrow of the unfolding, a morphism of marked curves, is
  -- read as an `AuxiliaryIso`.
  rfl

variable (x w α)

/-- For every map `u`, the pullback along the moving arrow of `x.u` is the pullback along
`x.φ α`: the followed marks of `x.u` are the extra marks, where the arrow of the unfolding is an
identity of the total space of the chart. -/
theorem pullback_movingIso_followsMarks_u (e : α.val.E) (u : (Σ i, x.curve.X i) → M) :
    α.val.pullback e (movingIso (x.followsMarks_u w α)) u = α.val.pullback e (x.φ α) u := by
  rw [movingIso]
  refine α.val.pullback_trans_eq_of_fibreHomeomorph e ((x.φ α).withAuxiliary _ _) _ (x.φ α)
    (fun z ↦ by rw [AuxiliaryIso.coe_withAuxiliary]) ?_ u
  have key : ∀ y : (w α).U, y.val = (α.val.chart.fibre (x.b α)).marking.point ∘ Sum.inr →
      ∀ z, (α.val.chart.fibreHomeomorph ((w α).base y)
        (Quotient.mk _ (((w α).iso y).toIso z)) : α.val.chart.X) =
          α.val.chart.fibreHomeomorph (x.b α) (Quotient.mk _ z) := by
    rintro ⟨y, hy⟩ (rfl : y = _)
    exact (w α).fibreHomeomorph_iso_center
  exact key _ ((congrArg (x.φ α).mapPosition (x.followedMarks_u w α)).trans
    (AuxiliaryIso.mapPosition_point_comp_inr _))

/-- **The frozen pullback through the unfolding at its centre**: for every map `u`, the pullback
along `x.φ α` at `z` is the pullback along the arrow `iso` of the unfolding `w α` at the present
position of the auxiliary marks, at `x.φ α z` and for the constant map with value `u z`, composed
with the differential of `x.φ α` at `z`. -/
theorem pullback_eq_comp_iso_center (e : α.val.E) (u : (Σ i, x.curve.X i) → M)
    (z : Σ i, x.curve.X i) :
    α.val.pullback e (x.φ α) u z =
      α.val.pullback e ((w α).iso ⟨_, (w α).center_mem⟩) (fun _ ↦ u z) (x.φ α z) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (x.φ α z)) := by
  have hc : (⟨_, mapPosition_followedMarks_mem (x.followsMarks_u w α)⟩ : (w α).U) =
      ⟨_, (w α).center_mem⟩ :=
    Subtype.ext ((congrArg (x.φ α).mapPosition (x.followedMarks_u w α)).trans
      (AuxiliaryIso.mapPosition_point_comp_inr _))
  ext v
  rw [← x.pullback_movingIso_followsMarks_u w α e u]
  -- The right side is the composite applied to `v` (`LinearMap.comp_apply`); `rw` cannot move
  -- the position `hc` inside the arrow, whose type depends on it, so `congrArg` does.
  exact (pullback_movingIso_apply e (x.followsMarks_u w α) u z v).trans
    (congrArg (fun y : (w α).U ↦ α.val.pullback e ((w α).iso y) (fun _ ↦ u z) (x.φ α z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z v)) hc)

open scoped Classical in
/-- **The moving term** of a datum `α` of a thickened map `x`, for unfoldings `w` of the charts at
the points `x.b α` ([Pardon2016], Definition 9.2.5). For a map `u` that follows the extra marks
of `α` (`ThickenedMap.FollowsMarks`), it is the pullback of the perturbation of `e` along the
arrow from the curve with its extra marks moved to the points of `u⁻¹(D_α)` near them, to a
curve of the chart (`ThickenedMap.movingIso`); for any other map it is the pullback along the
fixed isomorphism `x.φ α`, as in the frozen term. At `u = x.u` it is the pullback along `x.φ α`
(`ThickenedMap.movingPullback_u`). -/
noncomputable def movingPullback (e : α.val.E) (u : (Σ i, x.curve.X i) → M)
    (z : Σ i, x.curve.X i) : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) :=
  if h : x.FollowsMarks w α u then α.val.pullback e (movingIso h) u z
  else α.val.pullback e (x.φ α) u z

/-- For a map that follows the extra marks, the moving term is the pullback along the arrow
`ThickenedMap.movingIso`. -/
theorem movingPullback_of_followsMarks (e : α.val.E) {u : (Σ i, x.curve.X i) → M}
    (h : x.FollowsMarks w α u) : x.movingPullback w α e u = α.val.pullback e (movingIso h) u := by
  funext z
  simp [movingPullback, h]

/-- For a map that does not follow the extra marks, the moving term is the pullback along the
fixed isomorphism `x.φ α`. -/
theorem movingPullback_of_not_followsMarks (e : α.val.E) {u : (Σ i, x.curve.X i) → M}
    (h : ¬x.FollowsMarks w α u) : x.movingPullback w α e u = α.val.pullback e (x.φ α) u := by
  funext z
  simp [movingPullback, h]

/-- The moving term of the zero vector is zero. -/
@[simp]
theorem movingPullback_zero (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i) :
    x.movingPullback w α 0 u z = 0 := by
  unfold movingPullback
  split_ifs <;> simp

/-- The moving term is additive in the vector of the obstruction space. -/
theorem movingPullback_add (e e' : α.val.E) (u : (Σ i, x.curve.X i) → M)
    (z : Σ i, x.curve.X i) :
    x.movingPullback w α (e + e') u z =
      x.movingPullback w α e u z + x.movingPullback w α e' u z := by
  unfold movingPullback
  split_ifs <;> exact Datum.pullback_add ..

/-- The moving term is homogeneous in the vector of the obstruction space. -/
theorem movingPullback_smul (t : ℝ) (e : α.val.E) (u : (Σ i, x.curve.X i) → M)
    (z : Σ i, x.curve.X i) :
    x.movingPullback w α (t • e) u z = t • x.movingPullback w α e u z := by
  unfold movingPullback
  split_ifs <;> exact Datum.pullback_smul ..

/-- **At the map of a thickened map, the moving term is the frozen one**: the followed marks are
the extra marks, which the unfolding leaves where they are, so the moving term is the pullback
along `x.φ α`. -/
theorem movingPullback_u (e : α.val.E) :
    x.movingPullback w α e x.u = α.val.pullback e (x.φ α) x.u := by
  rw [x.movingPullback_of_followsMarks w α e (x.followsMarks_u w α)]
  exact x.pullback_movingIso_followsMarks_u w α e x.u

/-- **The moving term through the unfolding**, on a tangent vector: for a map `u` that follows
the extra marks of `α`, the moving term at `z`, on `v`, is the pullback of the perturbation of `e`
along the arrow `iso` of the unfolding `w α` at the image of the followed marks, at `x.φ α z` and
for the constant map with value `u z`, on the image of `v` under the differential of `x.φ α` at
`z`. -/
theorem movingPullback_apply_of_followsMarks (e : α.val.E) {u : (Σ i, x.curve.X i) → M}
    (h : x.FollowsMarks w α u) (z : Σ i, x.curve.X i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    x.movingPullback w α e u z v =
      α.val.pullback e ((w α).iso ⟨_, mapPosition_followedMarks_mem h⟩) (fun _ ↦ u z)
        (x.φ α z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z v) := by
  rw [x.movingPullback_of_followsMarks w α e h]
  exact pullback_movingIso_apply e h u z v

/-- **The moving term through the unfolding**, as linear maps: for a map `u` that follows the
extra marks of `α`, the moving term at `z` is the pullback of the perturbation of `e` along the
arrow `iso` of the unfolding `w α` at the image of the followed marks, at `x.φ α z` and for the
constant map with value `u z`, composed with the differential of `x.φ α` at `z`. -/
theorem movingPullback_eq_comp_of_followsMarks (e : α.val.E) {u : (Σ i, x.curve.X i) → M}
    (h : x.FollowsMarks w α u) (z : Σ i, x.curve.X i) :
    x.movingPullback w α e u z =
      α.val.pullback e ((w α).iso ⟨_, mapPosition_followedMarks_mem h⟩) (fun _ ↦ u z)
          (x.φ α z) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (x.φ α z)) := by
  ext v
  exact x.movingPullback_apply_of_followsMarks w α e h z v

/-- The image under `x.u` of the `k`-th extra mark of `α` is the image of a point of the
parametrization of the divisor of `α` that `Divisor.exists_parametrization` chooses. -/
theorem u_marking_inr_mem_range (k : Fin α.val.r) :
    ∃ y, α.val.divisor.exists_parametrization.choose.ι y = x.u ((x.marking α).point (.inr k)) := by
  rw [← Set.mem_range, α.val.divisor.exists_parametrization.choose_spec.1]
  exact x.u_marking_inr_mem_carrier α k

/-! ### Following the marks along a smooth family -/

variable [FiniteDimensional ℝ F] [T2Space M] {u : ℝ → (Σ i, x.curve.X i) → M}

/-- Along a smooth family `u` with `u 0 = x.u`, the `k`-th extra mark `x_k` of `α` continues to a
point `ζ t`, smooth near `t = 0`, that is the only point of the `k`-th neighbourhood sent into the
divisor by `u t`, for `t` near `0`. Its derivative at `0`, carried by the differential of `x.u`
at `x_k`, plus the derivative at `0` of `t ↦ u t x_k`, is tangent to the divisor. -/
private theorem exists_contMDiffAt_mem_markNbhd_iff (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    (k : Fin α.val.r) :
    ∃ ζ : ℝ → Σ i, x.curve.X i, ζ 0 = (x.marking α).point (.inr k) ∧
      (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ ζ t) ∧
      (∀ v : ℝ, mfderiv 𝓘(ℝ, ℂ) I (u 0) ((x.marking α).point (.inr k))
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 v) +
          mfderiv 𝓘(ℝ) I (fun t ↦ u t ((x.marking α).point (.inr k))) 0 v ∈
        (mfderiv α.val.divisor.exists_parametrization.choose.J I
          α.val.divisor.exists_parametrization.choose.ι
          (x.u_marking_inr_mem_range α k).choose).range) ∧
      ∀ᶠ t in 𝓝 0, ζ t ∈ x.markNbhd w α k ∧
        ∀ z ∈ x.markNbhd w α k, z ∈ transversePoints (u t) α.val.divisor ↔ z = ζ t := by
  set D := α.val.divisor
  set p := D.exists_parametrization.choose
  have hp : Set.range p.ι = D.carrier := D.exists_parametrization.choose_spec.1
  set m := (x.marking α).point (.inr k)
  set y₀ := (x.u_marking_inr_mem_range α k).choose
  have hy₀ : p.ι y₀ = x.u m := (x.u_marking_inr_mem_range α k).choose_spec
  -- The intersection point `m` of `x.u` with the divisor continues along the family, by the
  -- implicit function theorem on the component of `m`.
  have hy₀i : p.J.IsInteriorPoint y₀ := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    refine fun hb ↦ (x.isTransverse α).notMem_boundary m ?_
    rw [← D.exists_parametrization.choose_spec.2, ← hy₀]
    exact ⟨y₀, hb, rfl⟩
  have htr : LinearMap.range
      (mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ u 0 ⟨m.1, z⟩) m.2 : ℂ →L[ℝ] F).toLinearMap ⊔
      LinearMap.range (mfderiv p.J I p.ι y₀ : p.F →L[ℝ] F).toLinearMap = ⊤ := by
    have h := (x.isTransverse α).range_mfderiv_sup_range_mfderiv ⟨m.1, m.2⟩ p hp y₀ hy₀
    rwa [mfderiv_sigma, ← h0] at h
  obtain ⟨V, hVo, hV0, -, W, hW, ζ, hζ0, hζs, hζ, hζd⟩ :=
    exists_contMDiffOn_mem_range_continuation_mfderiv p.ι.isEmbedding.isInducing
      (.of_forall fun _ ↦ p.ι.contMDiff.contMDiffAt) (by simpa [h0] using hy₀.symm)
      (.of_forall fun _ ↦ (isSmoothFamily_iff.1 hu m.1).contMDiffAt) (by simp)
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint hy₀i htr
      p.finrank_real_complex_add_finrank Set.univ Filter.univ_mem
  set Z : ℝ → Σ i, x.curve.X i := fun t ↦ ⟨m.1, ζ t⟩
  have hZ0 : Z 0 = m := congrArg (Sigma.mk m.1) hζ0
  have hZs : ∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ Z t :=
    Filter.eventually_of_mem (hVo.mem_nhds hV0) fun t ht ↦
      (contMDiff_sigmaMk (n := ∞) m.1).contMDiffAt.comp t (hζs.contMDiffAt (hVo.mem_nhds ht))
  have hZc : ContinuousAt Z 0 := hZs.self_of_nhds.continuousAt
  -- The derivative of `Z` at `0` is that of `ζ`, and the differential of `u 0` at `m` is that
  -- of its restriction to the component of `m`.
  have hZd : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) Z 0 = mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 := by
    have hζ0d := (hζs.contMDiffAt (hVo.mem_nhds hV0)).mdifferentiableAt (by simp)
    -- `Z` is the local definition `t ↦ ⟨m.1, ζ t⟩`, which `mfderiv_comp` needs as a composite
    rw [show Z = Sigma.mk m.1 ∘ ζ from rfl, mfderiv_comp (I' := 𝓘(ℝ, ℂ)) 0
      ((contMDiff_sigmaMk (n := ∞) m.1).mdifferentiableAt (by simp)) hζ0d, mfderiv_sigmaMk]
    exact ContinuousLinearMap.id_comp _
  have hu0 : mfderiv 𝓘(ℝ, ℂ) I (u 0) m = mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ u 0 ⟨m.1, z⟩) m.2 :=
    mfderiv_sigma (u 0) (i := m.1) m.2
  -- Off a neighbourhood of `m`, the closure of the `k`-th neighbourhood is a compact set that
  -- `x.u` sends off the closed divisor; by joint continuity, so does `u t` for `t` near `0`.
  have hW' : Sigma.mk m.1 '' W ∈ 𝓝 m := by
    rw [← Topology.IsOpenEmbedding.sigmaMk.map_nhds_eq]
    exact Filter.image_mem_map hW
  set K := closure (x.markNbhd w α k) \ interior (Sigma.mk m.1 '' W)
  have hKu : ∀ z ∈ K, x.u z ∉ D.carrier := by
    rintro z ⟨hzc, hzW⟩ hz
    rw [← mem_transversePoints, ← x.range_marking_point_inr α] at hz
    obtain ⟨j, rfl⟩ := hz
    by_cases hjk : j = k
    · subst hjk
      exact hzW (mem_interior_iff_mem_nhds.2 hW')
    · exact x.point_inr_notMem_closure_markNbhd w α hjk hzc
  have hcl : IsClosed D.carrier := D.isCompact_carrier.isClosed
  have hK : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K, u t z ∉ D.carrier :=
    (isClosed_closure.sdiff isOpen_interior).isCompact.eventually_forall_of_forall_eventually
      fun z hz ↦ hu.continuous_uncurry.continuousAt.preimage_mem_nhds (x := (0, z))
        (hcl.isOpen_compl.mem_nhds (by rw [Function.uncurry_apply_pair, h0]; exact hKu z hz))
  refine ⟨Z, hZ0, hZs, fun v ↦ ?_, ?_⟩
  · rw [hu0, hZd]
    exact (hζd v).1
  filter_upwards [hVo.mem_nhds hV0, hK, hZc.preimage_mem_nhds
    ((x.isOpen_markNbhd w α k).mem_nhds (hZ0 ▸ x.point_inr_mem_markNbhd w α k))]
    with t htV htK htN
  obtain ⟨-, hζr, hζu⟩ := hζ t htV
  refine ⟨htN, fun z hz ↦ ⟨fun hzt ↦ ?_, fun hzt ↦ ?_⟩⟩
  · have hzW : z ∈ interior (Sigma.mk m.1 '' W) := by
      by_contra h
      exact htK z ⟨subset_closure hz, h⟩ (mem_transversePoints.1 hzt)
    obtain ⟨z', hz'W, rfl⟩ := interior_subset hzW
    rw [mem_transversePoints, ← hp] at hzt
    exact congrArg (Sigma.mk m.1) (hζu z' hz'W hzt)
  · rw [hzt, mem_transversePoints, ← hp]
    exact hζr

variable {x w α}

/-- **The perturbed map follows the extra marks, near their positions.** Let `u` be a smooth
family of maps from the normalization (`StableMap.IsSmoothFamily`) with `u 0 = x.u`. Then there
are positions `ζ t` of the extra marks of `α`, with `ζ 0` the extra marks and continuous at
`t = 0`, such that for `t` near `0` the map `u t` follows the extra marks of `α` and its followed
marks are `ζ t`.

Near each mark, `ζ t` is the transverse intersection point of `u t` with the divisor that
continues the mark (`SymplecticGeometry.exists_contMDiffOn_mem_range_continuation_mfderiv`),
since `u` is jointly smooth on `ℝ × C i` for the component `C i` of the mark. In the rest of the
closure of the neighbourhood of the mark, which is compact since the components are, `x.u` misses
the divisor, and `u t` is close to `x.u` uniformly there by joint continuity, so it misses the
divisor too. -/
theorem exists_continuousAt_followedMarks_eq (hu : IsSmoothFamily I u) (h0 : u 0 = x.u) :
    ∃ ζ : ℝ → Fin α.val.r → Σ i, x.curve.X i, ζ 0 = (x.marking α).point ∘ Sum.inr ∧
      ContinuousAt ζ 0 ∧ ∀ᶠ t in 𝓝 0, ∃ h : x.FollowsMarks w α (u t), followedMarks h = ζ t := by
  choose ζ hζ0 hζs _ hζ using fun k ↦ x.exists_contMDiffAt_mem_markNbhd_iff w α hu h0 k
  refine ⟨fun t k ↦ ζ k t, funext hζ0,
    continuousAt_pi.2 fun k ↦ (hζs k).self_of_nhds.continuousAt, ?_⟩
  filter_upwards [Filter.eventually_all.2 hζ] with t ht
  have h : x.FollowsMarks w α (u t) := fun k ↦
    ⟨ζ k t, ⟨(ht k).1, ((ht k).2 _ (ht k).1).2 rfl⟩, fun z hz ↦ ((ht k).2 z hz.1).1 hz.2⟩
  exact ⟨h, funext fun k ↦ (eq_followedMarks h (ht k).1 (((ht k).2 _ (ht k).1).2 rfl)).symm⟩

/-- **Small perturbations follow the extra marks**: along a smooth family `u` of maps from the
normalization with `u 0 = x.u`, the map `u t` follows the extra marks of `α` for `t` near `0`.
This rests on the joint smoothness of `u` on `ℝ × C i` for each component `C i` and on the
compactness of the components (`ThickenedMap.exists_continuousAt_followedMarks_eq`). -/
theorem eventually_followsMarks (hu : IsSmoothFamily I u) (h0 : u 0 = x.u) :
    ∀ᶠ t in 𝓝 0, x.FollowsMarks w α (u t) := by
  obtain ⟨ζ, -, -, hζ⟩ := exists_continuousAt_followedMarks_eq (w := w) (α := α) hu h0
  exact hζ.mono fun t ⟨h, _⟩ ↦ h

/-- **The followed marks tend to the extra marks**: along a smooth family `u` of maps from the
normalization with `u 0 = x.u`, for each neighbourhood `N` of the tuple of extra marks of `α`,
the followed marks of `u t` lie in `N` for `t` near `0`. As for
`ThickenedMap.eventually_followsMarks`, this comes from the joint smoothness of `u` on `ℝ × C i`
for each component `C i` and from the compactness of the components. -/
theorem eventually_followedMarks_mem (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    {N : Set (Fin α.val.r → Σ i, x.curve.X i)} (hN : N ∈ 𝓝 ((x.marking α).point ∘ Sum.inr)) :
    ∀ᶠ t in 𝓝 0, ∀ h : x.FollowsMarks w α (u t), followedMarks h ∈ N := by
  obtain ⟨ζ, hζ0, hζc, hζ⟩ := exists_continuousAt_followedMarks_eq (w := w) (α := α) hu h0
  filter_upwards [hζ, hζc.preimage_mem_nhds (hζ0 ▸ hN)] with t ⟨h, ht⟩ htN _
  exact (congrArg (· ∈ N) ht).mpr htN

end MovingPullback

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
  obtain ⟨ζ, hζ0, hζs, hζd, hζ⟩ := x.exists_contMDiffAt_mem_markNbhd_iff w α hu h0 k
  refine ⟨ζ, hζ0, hζs, ?_, fun v ↦ ?_⟩
  · filter_upwards [hζ] with t ⟨hN, hiff⟩ h
    exact (eq_followedMarks h hN ((hiff _ hN).2 rfl)).symm
  have hg : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t ((x.marking α).point (.inr k))) 0 :=
    (hu.contMDiff_apply_left _).mdifferentiable (by simp) 0
  have hd : HasMFDerivAt I 𝓘(ℝ, F) (x.markDisplacement α k) (u 0 ((x.marking α).point (.inr k)))
      (ContinuousLinearMap.id ℝ F) := congrFun h0 _ ▸ x.hasMFDerivAt_markDisplacement α k
  have hc : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, F)
      (fun t ↦ x.markDisplacement α k (u t ((x.marking α).point (.inr k)))) 0
      (mfderiv 𝓘(ℝ) I (fun t ↦ u t ((x.marking α).point (.inr k))) 0) :=
    (hd.comp 0 hg.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)
  rw [hc.mfderiv]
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
  have hφ (z : Σ i, x.curve.X i) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (x.φ α) z := by
    simpa using (x.φ α).toIso.contMDiff_real z
  have hZ : (fun t ↦ (x.φ α).mapPosition fun k ↦ ζ k t) =
      fun t j ↦ x.φ α (ζ ((x.φ α).perm.symm j) t) :=
    funext fun t ↦ funext fun j ↦ (x.φ α).mapPosition_apply _ j
  refine ⟨fun t k ↦ ζ k t, funext hζ0, ?_, ?_, ?_⟩ <;> beta_reduce <;> try rw [hZ]
  · filter_upwards [Filter.eventually_all.2 hζf] with t ht h
    exact funext fun k ↦ ht k h
  · filter_upwards [Filter.eventually_all.2 hζs] with t ht
    exact contMDiffAt_pi_iff.2 fun j ↦ (hφ _).comp t (ht ((x.φ α).perm.symm j))
  set σ := (x.φ α).perm.symm
  set D : Fin α.val.r → ℝ → F :=
    fun k t ↦ x.markDisplacement α k (u t ((x.marking α).point (.inr k)))
  have hD (k : Fin α.val.r) : DifferentiableAt ℝ (D k) 0 :=
    mdifferentiableAt_iff_differentiableAt.1 <|
      ((x.contMDiff_markDisplacement α k).comp (hu.contMDiff_apply_left _)).mdifferentiable
        (by simp) 0
  have hG : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin α.val.r → ℂ)
      (fun t ↦ x.markDirection α (fun k ↦ u t ((x.marking α).point (.inr k))) ∘ σ) 0
      (ContinuousLinearMap.pi fun j ↦ x.markDirectionL α (σ j) ∘L fderiv ℝ (D (σ j)) 0) := by
    refine hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_pi.2 fun j ↦
      ((x.markDirectionL α (σ j)).hasFDerivAt.comp (0 : ℝ)
        (hD (σ j)).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall fun t ↦ x.markDirection_apply_eq_markDirectionL α _ (σ j)))
  have hφd (k : Fin α.val.r) : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) (ζ k 0)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr k)) : ℂ →L[ℝ] ℂ) := by
    rw [hζ0]
    exact ((hφ _).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hG.mfderiv]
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
