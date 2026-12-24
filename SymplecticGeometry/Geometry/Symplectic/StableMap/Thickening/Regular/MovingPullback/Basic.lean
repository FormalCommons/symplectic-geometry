/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.MovingPullback
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Manifold.Transversality.IntersectionContinuation

/-!
# The regular locus of the thickened spaces: the moving term

This file has the moving term of a thickened map, in which the extra marks move with the map, and
shows that near the map of a thickened map the extra marks can be followed along a smooth family
of maps. It continues `Thickening/Regular/Basic.lean`, towards the regular locus of the thickened
spaces of stable maps ([Pardon2016], Definition 9.2.5).
The isomorphisms `(x.presentation α).φ` are held fixed in the frozen term. In Pardon's definition
the extra marks, and with them `φ α`, move with the map ([Pardon2016], §9.1 and Definition 9.2.5);
the moving term follows them, for unfoldings `w α` of the charts at the points
`(x.presentation α).b` (`SymplecticGeometry.CurveChart.Unfolding`):

* `SymplecticGeometry.StableMap.ThickenedMap.markNbhd x w α k`: an open neighbourhood of the `k`-th
  extra mark of `α`, with no other extra mark in its closure, such that tuples of points of these
  neighbourhoods are carried by `(x.presentation α).φ` into the open set of `w α`
  (`TauCeti.NodalGluing.AuxiliaryIso.mapPosition`). It is the neighbourhood
  `SymplecticGeometry.CurveChart.Unfolding.markNbhd` of `w α` for `(x.presentation α).φ`, which
  Floer trajectories share.
* `SymplecticGeometry.StableMap.ThickenedMap.FollowsMarks x w α u`: each of these neighbourhoods
  has exactly one point that `u` sends into the divisor of `α`, in the sense of
  `SymplecticGeometry.CurveChart.Unfolding.FollowsMarks`; these points are the followed marks
  (`SymplecticGeometry.CurveChart.Unfolding.followedMarks`). The map `x.u` follows the marks,
  and its followed marks are the extra marks
  (`SymplecticGeometry.StableMap.ThickenedMap.followedMarks_u`), since they are the only points
  that `x.u` sends into the divisor
  (`SymplecticGeometry.CurveChart.Unfolding.followsMarks_of_forall_mem_markNbhd`).
* `SymplecticGeometry.StableMap.ThickenedMap.movingPullback x w α e u`: for a map `u` that follows
  the marks, the pullback of the perturbation of `e` along `(x.presentation α).φ`, read with the
  extra marks moved to the followed marks, followed by the arrow of `w α` to a curve of the chart
  (`SymplecticGeometry.CurveChart.Unfolding.movingIso`); for any other map, the pullback along
  `(x.presentation α).φ`. It is the moving pullback
  `SymplecticGeometry.CurveChart.Unfolding.movingPullback`, which Floer trajectories share, for the
  map `u` and the points that `u` sends into the divisor, so its API applies to it. It is linear in
  the vector `e`: `SymplecticGeometry.StableMap.ThickenedMap.movingPullbackLinearMap` is the bundled
  moving pullback `SymplecticGeometry.CurveChart.Unfolding.movingPullbackₗ` after the perturbation
  of `α`, and for a map that follows the marks it is the pullback along the arrow of the
  unfolding at `(x.presentation α).φ z`, for the constant map with value `u z`, composed with the
  differential of `(x.presentation α).φ`
  (`SymplecticGeometry.CurveChart.Unfolding.movingPullback_eq_comp_of_followsMarks`). At `u = x.u`
  it is the pullback along `(x.presentation α).φ`
  (`SymplecticGeometry.StableMap.ThickenedMap.movingPullback_u`), since the followed marks are the
  extra marks (`SymplecticGeometry.CurveChart.Unfolding.movingPullback_of_followedMarks_eq`). The
  frozen pullback along `(x.presentation α).φ` is, for every map, the pullback along the arrow of
  the unfolding at the present position of the marks, after the differential of
  `(x.presentation α).φ` (`SymplecticGeometry.CurveChart.Unfolding.pullback_eq_comp_iso_center`).

The moving term is a plain function of the map, not a perturbation term: it has the meaning of
Pardon's term only near `x.u`. Near `x.u` the marks can be followed: along a smooth family `u`
(`SymplecticGeometry.StableMap.IsSmoothFamily`) with `u 0 = x.u`, for `t` near `0` the map `u t`
follows the extra marks, and its followed marks are positions `ζ t`, continuous at `t = 0`, that
start at the extra marks
(`SymplecticGeometry.StableMap.ThickenedMap.exists_continuousAt_followedMarks_eq`,
`ThickenedMap.eventually_followsMarks`). Near each
mark this is the continuation of a transverse intersection point,
`SymplecticGeometry.exists_contMDiffOn_mem_range_continuation_mfderiv`, applied on the
component of the mark, where `u` is jointly smooth; on the rest of the closure of the
neighbourhood of the mark, a compact set that `x.u` sends off the divisor, `u t` stays off the
divisor for small `t` by joint continuity
(`SymplecticGeometry.StableMap.IsSmoothFamily.continuous_uncurry`). These continuations
are the followed marks by the shared
`SymplecticGeometry.CurveChart.Unfolding.exists_continuousAt_followedMarks_eq`, which also
shows that the followed marks tend to the extra marks
(`CurveChart.Unfolding.eventually_followedMarks_mem`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1, Definitions 9.2.3 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing
open CurveChart.Unfolding (followedMarks)

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} (x : ThickenedMap Jfam β A)

/-! ### The moving term -/

section MovingPullback

variable (w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b) (α : A)

/-- **The neighbourhoods of the extra marks** of a datum `α` in which the moving term looks for the
points that a map sends into the divisor of `α`: those of the unfolding `w α` for
`(x.presentation α).φ` (`CurveChart.Unfolding.markNbhd`), with no condition on their closures. The
`k`-th is an open set that contains the `k`-th extra mark of `x` and no other extra mark in its
closure, and a tuple with its `k`-th point in the `k`-th set, for each `k`, is carried by
`(x.presentation α).φ` into the open set of `w α`. -/
abbrev markNbhd (k : Fin α.val.r) : Set (Σ i, x.curve.X i) :=
  (w α).markNbhd (x.presentation α).φ (fun _ ↦ Filter.univ_mem) k

/-- **A map follows the extra marks** of a datum `α`: for each `k`, exactly one point of the
`k`-th neighbourhood `x.markNbhd w α k` is sent into the divisor of `α`
(`CurveChart.Unfolding.FollowsMarks`). Its followed marks are
`CurveChart.Unfolding.followedMarks`. -/
abbrev FollowsMarks (u : (Σ i, x.curve.X i) → M) : Prop :=
  (w α).FollowsMarks (x.presentation α).φ (fun _ ↦ Filter.univ_mem)
      (transversePoints u α.val.divisor)

/-- **The only point of the closure of a neighbourhood of an extra mark that the map of `x` sends
into the divisor is the mark**, since the extra marks are all the points that `x.u` sends into
the divisor. -/
theorem eq_marking_point_inr_of_mem_closure_markNbhd {k : Fin α.val.r} {z : Σ i, x.curve.X i}
    (hz : z ∈ closure (x.markNbhd w α k)) (hu : z ∈ transversePoints x.u α.val.divisor) :
    z = (x.presentation α).marking.point (.inr k) :=
  (w α).eq_point_inr_of_mem_closure_markNbhd _ _ hz
    ((x.range_marking_point_inr α).symm ▸ hu).choose_spec.symm

/-- **The map of a thickened map follows its extra marks**, and they are its followed marks
(`ThickenedMap.followedMarks_u`). -/
theorem followsMarks_u : x.FollowsMarks w α x.u :=
  (w α).followsMarks_of_forall_mem_markNbhd _ _
    (x.marking_point_inr_mem_transversePoints α) fun _ _ hz ↦
      x.eq_marking_point_inr_of_mem_closure_markNbhd w α (subset_closure hz)

/-- The followed marks of the map of a thickened map are its extra marks. -/
theorem followedMarks_u : followedMarks (x.followsMarks_u w α) = (x.presentation α).marking.point ∘
    Sum.inr :=
  (w α).followedMarks_of_forall_mem_markNbhd _ _
    (x.marking_point_inr_mem_transversePoints α) fun _ _ hz ↦
      x.eq_marking_point_inr_of_mem_closure_markNbhd w α (subset_closure hz)

/-- **The moving term** of a datum `α` of a thickened map `x`, for unfoldings `w` of the charts at
the points `(x.presentation α).b` ([Pardon2016], Definition 9.2.5): the moving pullback
`CurveChart.Unfolding.movingPullback` of the perturbation of `e`, for the map `u`, along
`(x.presentation α).φ` and with the points that `u` sends into the divisor of `α` as the followed
set. For a map `u` that follows the extra marks of `α` (`ThickenedMap.FollowsMarks`), it is the
pullback along the arrow from the curve with its extra marks moved to the points of `u⁻¹(D_α)` near
them, to a curve of the chart (`CurveChart.Unfolding.movingIso`); for any other map it is the
pullback along the fixed isomorphism `(x.presentation α).φ`, as in the frozen term. At `u = x.u` it
is the pullback along `(x.presentation α).φ` (`ThickenedMap.movingPullback_u`). -/
abbrev movingPullback (e : α.val.E) (u : (Σ i, x.curve.X i) → M) :
    (z : Σ i, x.curve.X i) → TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) :=
  (w α).movingPullback (α.val.perturbation e).val (x.presentation α).φ (fun _ ↦ Filter.univ_mem)
    (transversePoints u α.val.divisor) u

/-- The moving term of the zero vector is zero. -/
@[simp]
theorem movingPullback_zero (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i) :
    x.movingPullback w α 0 u z = 0 := by
  rw [movingPullback, map_zero, ZeroMemClass.coe_zero, CurveChart.Unfolding.movingPullback_zero]

/-- The moving term (`ThickenedMap.movingPullback`) of a datum `α` at a point `z`, for a map `u`,
as a linear map of the vector of the obstruction space: the bundled moving pullback
`CurveChart.Unfolding.movingPullbackₗ` after the perturbation of `α`. -/
def movingPullbackLinearMap (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i) :
    α.val.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) :=
  (w α).movingPullbackₗ (x.presentation α).φ (fun _ ↦ Filter.univ_mem)
      (transversePoints u α.val.divisor) u z ∘ₗ
    (α.val.chart.perturbationForms I M).subtype ∘ₗ α.val.perturbation

theorem movingPullbackLinearMap_def (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i) :
    x.movingPullbackLinearMap w α u z =
      (w α).movingPullbackₗ (x.presentation α).φ (fun _ ↦ Filter.univ_mem)
          (transversePoints u α.val.divisor) u z ∘ₗ
        (α.val.chart.perturbationForms I M).subtype ∘ₗ α.val.perturbation :=
  (rfl)

/-- The bundled moving term at `e` is the moving term of `e`. -/
@[simp]
theorem movingPullbackLinearMap_apply (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i)
    (e : α.val.E) : x.movingPullbackLinearMap w α u z e = x.movingPullback w α e u z := by
  rw [movingPullbackLinearMap_def, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, CurveChart.Unfolding.movingPullbackₗ_apply]

/-- **At the map of a thickened map, the moving term is the frozen one**: the followed marks are
the extra marks, which the unfolding leaves where they are, so the moving term is the pullback
along `(x.presentation α).φ`. -/
theorem movingPullback_u (e : α.val.E) :
    x.movingPullback w α e x.u = α.val.chart.pullback (α.val.perturbation e).val
        (x.presentation α).φ x.u :=
  CurveChart.Unfolding.movingPullback_of_followedMarks_eq _ (x.followsMarks_u w α)
    (x.followedMarks_u w α) x.u

/-- The image under `x.u` of the `k`-th extra mark of `α` is the image of a point of the
parametrization of the divisor of `α` that `Divisor.exists_parametrization` chooses. -/
theorem u_marking_inr_mem_range (k : Fin α.val.r) :
    ∃ y, α.val.divisor.exists_parametrization.choose.ι y = x.u
        ((x.presentation α).marking.point (.inr k)) := by
  rw [← Set.mem_range, α.val.divisor.exists_parametrization.choose_spec.1]
  exact x.u_marking_inr_mem_carrier α k

variable {x α} in
/-- The point of the parametrization of the divisor of `α` that
`ThickenedMap.u_marking_inr_mem_range` chooses over the image of an extra mark depends only on
that image: if the `k`-th extra mark of `x` and the `k'`-th one of `y` have the same image in
`M`, the two chosen points agree, since the parametrization is injective. -/
theorem choose_u_marking_inr_mem_range_eq {y : ThickenedMap Jfam β A} {k k' : Fin α.val.r}
    (h : x.u ((x.presentation α).marking.point (.inr k)) = y.u
        ((y.presentation α).marking.point (.inr k'))) :
    (x.u_marking_inr_mem_range α k).choose = (y.u_marking_inr_mem_range α k').choose :=
  α.val.divisor.exists_parametrization.choose.ι.isEmbedding.injective <| by
    rw [(x.u_marking_inr_mem_range α k).choose_spec, (y.u_marking_inr_mem_range α k').choose_spec,
      h]

/-! ### Following the marks along a smooth family -/

variable [FiniteDimensional ℝ F] [T2Space M] {u : ℝ → (Σ i, x.curve.X i) → M}

/-- Along a smooth family `u` with `u 0 = x.u`, the `k`-th extra mark `x_k` of `α` continues to a
point `ζ t`, smooth near `t = 0`, that is the only point of the `k`-th neighbourhood sent into the
divisor by `u t`, for `t` near `0`. Its derivative at `0`, carried by the differential of `x.u`
at `x_k`, plus the derivative at `0` of `t ↦ u t x_k`, is tangent to the divisor. -/
theorem exists_contMDiffAt_continuation_mem_markNbhd (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    (k : Fin α.val.r) :
    ∃ ζ : ℝ → Σ i, x.curve.X i, ζ 0 = (x.presentation α).marking.point (.inr k) ∧
      (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ ζ t) ∧
      (∀ v : ℝ, mfderiv 𝓘(ℝ, ℂ) I (u 0) ((x.presentation α).marking.point (.inr k))
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ζ 0 v) +
          mfderiv 𝓘(ℝ) I (fun t ↦ u t ((x.presentation α).marking.point (.inr k))) 0 v ∈
        (mfderiv α.val.divisor.exists_parametrization.choose.J I
          α.val.divisor.exists_parametrization.choose.ι
          (x.u_marking_inr_mem_range α k).choose).range) ∧
      ∀ᶠ t in 𝓝 0, x.markNbhd w α k ∩ transversePoints (u t) α.val.divisor = {ζ t} := by
  set D := α.val.divisor
  set p := D.exists_parametrization.choose
  have hp : Set.range p.ι = D.carrier := D.exists_parametrization.choose_spec.1
  set m := (x.presentation α).marking.point (.inr k)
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
      (p.finrank_real_complex_add_finrank ⟨y₀⟩) Set.univ Filter.univ_mem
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
    exact hzW (x.eq_marking_point_inr_of_mem_closure_markNbhd w α hzc
      (mem_transversePoints.2 hz) ▸ mem_interior_iff_mem_nhds.2 hW')
  have hcl : IsClosed D.carrier := D.isCompact_carrier.isClosed
  have hK : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K, u t z ∉ D.carrier :=
    (isClosed_closure.sdiff isOpen_interior).isCompact.eventually_forall_of_forall_eventually
      fun z hz ↦ hu.continuous_uncurry.continuousAt.preimage_mem_nhds (x := (0, z))
        (hcl.isOpen_compl.mem_nhds (by rw [Function.uncurry_apply_pair, h0]; exact hKu z hz))
  refine ⟨Z, hZ0, hZs, fun v ↦ ?_, ?_⟩
  · rw [hu0, hZd]
    exact (hζd v).1
  filter_upwards [hVo.mem_nhds hV0, hK, hZc.preimage_mem_nhds
    (((w α).isOpen_markNbhd _ _ k).mem_nhds
      (hZ0 ▸ (w α).point_inr_mem_markNbhd _ _ k : Z 0 ∈ x.markNbhd w α k))]
    with t htV htK htN
  obtain ⟨-, hζr, hζu⟩ := hζ t htV
  refine (w α).markNbhd_inter_eq_singleton_of_forall_mem_closure_diff _ _ htN ?_ ?_
    fun z hz hzt ↦ htK z hz (mem_transversePoints.1 hzt)
  · rw [mem_transversePoints, ← hp]
    exact hζr
  · rintro _ ⟨z', hz'W, rfl⟩ hzt
    rw [mem_transversePoints, ← hp] at hzt
    exact congrArg (Sigma.mk m.1) (hζu z' hz'W hzt)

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
divisor too. These continuations are then the followed marks, by
`CurveChart.Unfolding.exists_continuousAt_followedMarks_eq`. -/
theorem exists_continuousAt_followedMarks_eq (hu : IsSmoothFamily I u) (h0 : u 0 = x.u) :
    ∃ ζ : ℝ → Fin α.val.r → Σ i, x.curve.X i, ζ 0 = (x.presentation α).marking.point ∘ Sum.inr ∧
      ContinuousAt ζ 0 ∧ ∀ᶠ t in 𝓝 0, ∃ h : x.FollowsMarks w α (u t), followedMarks h = ζ t :=
  (w α).exists_continuousAt_followedMarks_eq _ _ fun k ↦
    let ⟨ζ, hζ0, hζs, _, hζ⟩ := x.exists_contMDiffAt_continuation_mem_markNbhd w α hu h0 k
    ⟨ζ, hζ0, hζs.self_of_nhds.continuousAt, hζ⟩

/-- **Small perturbations follow the extra marks**: along a smooth family `u` of maps from the
normalization with `u 0 = x.u`, the map `u t` follows the extra marks of `α` for `t` near `0`.
This rests on the joint smoothness of `u` on `ℝ × C i` for each component `C i` and on the
compactness of the components (`ThickenedMap.exists_contMDiffAt_continuation_mem_markNbhd`,
`CurveChart.Unfolding.eventually_followsMarks`). -/
theorem eventually_followsMarks (hu : IsSmoothFamily I u) (h0 : u 0 = x.u) :
    ∀ᶠ t in 𝓝 0, x.FollowsMarks w α (u t) :=
  (w α).eventually_followsMarks _ _ fun k ↦
    let ⟨ζ, hζ0, hζs, _, hζ⟩ := x.exists_contMDiffAt_continuation_mem_markNbhd w α hu h0 k
    ⟨ζ, hζ0, hζs.self_of_nhds.continuousAt, hζ⟩

end MovingPullback

end ThickenedMap

end StableMap

end SymplecticGeometry

end
