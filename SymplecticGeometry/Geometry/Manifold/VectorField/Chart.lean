/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Chart.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback

/-!
# The coordinate field of a vector field in a chart of the maximal atlas

Let `V` be a vector field on a manifold modelled on `I`, and let `e` be an extended chart: the
extended chart at a point, or more generally `e.extend I` for a chart `e` of the maximal atlas.
The coordinate field of `V` in it is the pullback `VectorField.mpullback 𝓘(𝕜, E) I e.symm V`, a
vector field on the model space `E`. This file gives its value at each point of the chart's
target, how it changes from one chart to another, and its first-order data at the image of a
point where `V` is differentiable.

For the extended chart `e` at `x`, on a boundaryless model, the first-order data at the chart
image `e x` are:

* `VectorField.mpullback_extChartAt_symm_self`: its value at `e x` is `V x`;
* `ContMDiffAt.contDiffAt_mpullback_extChartAt_symm`: it is `C^n` at `e x` when `V`, as a section
  of the tangent bundle, is `C^n` at `x`;
* `TauCeti.sectionLinearization_eq_fderiv_mpullback_extChartAt_symm`: its derivative at `e x` is
  Tau Ceti's linearization `TauCeti.sectionLinearization I id V x`;
* `MDifferentiableAt.hasFDerivAt_mpullback_extChartAt_symm`: when `V` is differentiable at `x`,
  it has that derivative at `e x`.

So at a zero `x` of a `C¹` field, the coordinate field is a field on `E` vanishing at `e x` whose
linear part there is the linearization of `V`: the setting of the local theory of a rest point
in a normed space. These statements are Tau Ceti's
`VectorField.mpullbackWithin_extChartAt_symm_self`,
`ContMDiffWithinAt.contDiffWithinAt_mpullbackWithin_extChartAt_symm` and
`MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm` on a boundaryless model,
where the pullback within the model range is the pullback, together with
`TauCeti.sectionLinearization_eq_vectorFieldChartDerivative`. At any point of the chart's
source, Tau Ceti's `VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv` gives the value of
the coordinate field through the derivative of `e`;
`VectorField.mpullback_extChartAt_symm_apply_eq_mvfderiv` is its form at a point of the chart's
target, with `mvfderiv`, and `VectorField.sum_smul_mpullbackWithin_extChartAt_symm_apply` is its
form for a linear combination of fields. On a manifold modelled on `E` itself,
`MDifferentiableAt.hasFDerivAt_mpullback_chartAt_symm` is
`MDifferentiableAt.hasFDerivAt_mpullback_extChartAt_symm` for the chart at `x`, which is there its
own extended chart, and `VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas` gives
the value of the coordinate field for any chart of the `C¹` maximal atlas, such as a Darboux
chart, which need not be the chart at a point; it is the case of the model `E` of
`VectorField.mpullback_extend_symm_apply_eq_mfderiv` below. By
`ContMDiffAt.contDiffAt_mpullback_symm_of_mem_maximalAtlas`, the coordinate field in a chart of
the `C^n` maximal atlas is `C^m` at each point of its target where `V` is `C^m`, for
`m + 1 ≤ n`: `e.symm` is a local diffeomorphism there;
`ContMDiffAt.contDiffAt_mvfderiv_symm_of_mem_maximalAtlas` says the same of the reading
`w ↦ de_{e.symm w} (V (e.symm w))`. For a chart `e` of the `C^n` maximal atlas of `E` itself
and a map `Y : E → E` that is `C^m` on the source of `e`,
`OpenPartialHomeomorph.contDiffOn_fderiv_symm_apply` says that the reading of `Y` in `e` is `C^m`
on the whole target. For a chart `e` of the maximal atlas of a manifold modelled on `E`,
`VectorField.mpullback_symm_eventuallyEq_of_forall_eq_mpullback` says that
a field which agrees on an open `U ⊆ e.source` with the pullback of a field `Z` on `E` along
`e|U` has coordinate field equal to `Z` near the image of each point of `U`; extending that
pullback by `0` (`TauCeti.extendSectionByZero`) gives such a field on the whole manifold
(`VectorField.exists_forall_eq_mpullback_and_mpullback_symm_eventuallyEq`).

Over any model, `TauCeti.vectorFieldChartDerivative_neg` says that Tau Ceti's chart derivative
`TauCeti.vectorFieldChartDerivative` of `-V` at a point is the negative of that of `V`.

For a chart `e` of the maximal atlas over any model with corners, at a point whose image has the
model range as a neighbourhood, `VectorField.mpullback_extend_symm_apply_eq_mfderiv` is Tau Ceti's
`VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv` for `e.extend I` in place of an
extended chart `extChartAt`, with the same proof from Mathlib's
`isInvertible_mfderivWithin_extend_symm` and `mfderivWithin_extend_symm_comp_mfderiv_extend'`.
From it, `VectorField.mpullback_extend_symm_apply_eq_fderiv` relates the coordinate field of `V`
in `e.extend I` to the one in the extended chart at `x`, through the derivative of the transition
map between them. It extends Tau Ceti's
`TauCeti.mpullback_extChartAt_symm_apply_eq_tangentCoordChange`, which relates the coordinate
fields in two extended charts `extChartAt`, to charts of the maximal atlas. When `e` is `C²` and
its source contains `x`, this gives `MDifferentiableAt.differentiableAt_mpullback_extend_symm`
and `MDifferentiableAt.hasFDerivAt_mpullback_extend_symm`: if `V` is differentiable at `x`, so
is its coordinate field in `e.extend I` at `e.extend I x`. A second derivative of the transition
map enters there, since that derivative is applied to the coordinate field at `x`. The proof
adapts that of Tau Ceti's `TauCeti.hasFDerivAt_mpullback_extChartAt_symm_of_eq_zero` from two
extended charts `extChartAt` to a chart of the maximal atlas. For the model `E` itself,
`e.extend 𝓘(𝕜, E)` is `e` (Tau Ceti's `OpenPartialHomeomorph.extend_modelWithCornersSelf`), and
`MDifferentiableAt.hasFDerivAt_mpullback_symm_of_mem_maximalAtlas` is the derivative of the
coordinate field in `e` itself.

At a zero `c` of `V`, a `C¹` chart `q` of the maximal atlas of a manifold modelled on `E` needs no
second derivative if its derivative at `c`, read in the extended chart `e` at `c`, is the
identity. By `OpenPartialHomeomorph.hasFDerivAt_extChartAt_comp_symm`, from Mathlib's
`OpenPartialHomeomorph.hasFDerivAt_symm`, the change of charts `e ∘ q.symm` is then tangent to
the identity at `q c`, and `MDifferentiableAt.hasFDerivAt_mpullback_symm_of_eq_zero` says that
the coordinate field of `V` in `q` has at `q c` the chart derivative
`TauCeti.vectorFieldChartDerivative` of `V` at `c`. Its proof adapts that of Tau Ceti's
`TauCeti.hasFDerivAt_mpullback_extChartAt_symm_of_eq_zero` from two extended charts `extChartAt`
to such a chart: as the coordinate field in `e` vanishes at `e c`, only the continuity of the
derivative of `q ∘ e.symm` enters (Tau Ceti's `HasFDerivWithinAt.clm_apply_of_eq_zero`).
For any chart `q` of the `C¹` maximal atlas,
`HasMFDerivAt.hasDerivAt_comp_mpullback_symm_of_mem_maximalAtlas` says that a curve moving with
the velocity of `V` moves, read in `q`, with the coordinate field of `V` in `q`, at each time
at which it lies in the source of `q`.

Away from the centre, and over any model with corners,
`HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp_mpullbackWithin` says that a curve moving
with the velocity of `V` within a set of times moves, read in the extended chart, with the
coordinate field of `V`. It is Tau Ceti's `HasMFDerivAt.hasDerivAt_extChartAt_comp_mpullbackWithin`
for derivatives within a set, with the same proof, from Tau Ceti's
`HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp`.

For a family `V b` of vector fields indexed by a normed space, jointly `C^m` as a map into the
tangent bundle, `ContMDiffAt.contDiffAt_uncurry_mpullback_extChartAt_symm_of_mem_target` says
that the coordinate fields form a jointly `C^m` map of the parameter and the point, at every point
of the chart's target.
Its proof adapts that of Tau Ceti's
`ContMDiffAt.contDiffAt_uncurry_mpullbackWithin_extChartAt_symm`, which is the case of a
time-dependent field, from the parameter space `𝕜` to any normed space.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218 (2013),
  Chapter 8 (vector fields in coordinates).
-/

public section

open Bundle Set VectorField
open scoped Manifold ContDiff Topology

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {V : (x : M) → TangentSpace I x} {x : M}

/-- On a boundaryless model, the coordinate field of `V` in the extended chart at `x` takes the
value `V x` at the chart image of `x`. -/
theorem VectorField.mpullback_extChartAt_symm_self (V : (x : M) → TangentSpace I x) (x : M) :
    mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V (extChartAt I x x) = V x := by
  simpa [I.range_eq_univ, mpullbackWithin_univ] using mpullbackWithin_extChartAt_symm_self V x

omit [I.Boundaryless] in
/-- The chart derivative of `-V` is the negative of the chart derivative of `V`. -/
@[simp]
theorem TauCeti.vectorFieldChartDerivative_neg (V : (x : M) → TangentSpace I x) (x : M) :
    TauCeti.vectorFieldChartDerivative I (-V) x = -TauCeti.vectorFieldChartDerivative I V x := by
  rw [TauCeti.vectorFieldChartDerivative_def, TauCeti.vectorFieldChartDerivative_def,
    mpullback_neg, ← ContinuousLinearMap.toLinearMap_neg]
  exact congrArg _ (fderiv_neg (f := (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V : E → E)))

variable [IsManifold I 1 M]

/-- On a boundaryless model, at a point `u` of the target of the extended chart `e` at `x`, the
coordinate field of `V` in `e` is the image of `V (e.symm u)` under the differential of `e` at
`e.symm u`, written with `mvfderiv`. -/
theorem VectorField.mpullback_extChartAt_symm_apply_eq_mvfderiv (V : (x : M) → TangentSpace I x)
    {u : E} (hu : u ∈ (extChartAt I x).target) :
    mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V u =
      mvfderiv I (extChartAt I x) ((extChartAt I x).symm u) (V ((extChartAt I x).symm u)) := by
  have h := mpullback_extChartAt_symm_apply_eq_mfderiv V ((extChartAt I x).map_target hu)
    (by simp [I.range_eq_univ])
  rw [(extChartAt I x).right_inv hu] at h
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  -- The two sides are stated in `E` and in the tangent space at `u`, which is `E`.
  exact h

/-- On a boundaryless model, let `e` be the extended chart at `x` and `y` a point of its source.
The coordinate fields in `e` of vector fields `Y i`, combined at `e y` with coefficients `w i`,
give the image of `∑ i, w i • Y i y` under the differential of `e` at `y`. -/
theorem VectorField.sum_smul_mpullbackWithin_extChartAt_symm_apply {ι : Type*} [Fintype ι]
    (w : ι → 𝕜) (Y : ι → (x : M) → TangentSpace I x) {y : M} (hy : y ∈ (extChartAt I x).source) :
    ∑ i, w i • (show E from mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (Y i) (range I)
        (extChartAt I x y)) =
      mfderiv I 𝓘(𝕜, E) (extChartAt I x) y (∑ i, w i • Y i y) := by
  simp only [map_sum, map_smul, I.range_eq_univ, mpullbackWithin_univ]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (w i • ·)
    (mpullback_extChartAt_symm_apply_eq_mfderiv _ hy (by simp [I.range_eq_univ]))

/-- On a boundaryless model, if the vector field `V` is `C^n` at `x` as a section of the tangent
bundle, its coordinate field in the extended chart at `x` is `C^n` at the chart image of `x`. -/
theorem ContMDiffAt.contDiffAt_mpullback_extChartAt_symm {n : WithTop ℕ∞}
    (hV : ContMDiffAt I I.tangent n (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) x) :
    ContDiffAt 𝕜 n (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V) (extChartAt I x x) := by
  have h := hV.contMDiffWithinAt (s := univ).contDiffWithinAt_mpullbackWithin_extChartAt_symm
  rw [I.range_eq_univ, mpullbackWithin_univ, inter_univ, preimage_univ] at h
  exact contDiffWithinAt_univ.1 h

/-- **Joint regularity of the coordinate fields of a family.** On a `C^n` manifold with a
boundaryless model, let `V a` be a family of vector fields indexed by a normed space `Λ` that is
jointly `C^m` at `(a, e.symm q)`, as a map into the tangent bundle, where `e` is the extended
chart at `x`, `q` lies in its target and `m + 1 ≤ n`. Then the coordinate fields
`(b, w) ↦ (V b)^e(w)` form a map that is jointly `C^m` at `(a, q)`. -/
theorem ContMDiffAt.contDiffAt_uncurry_mpullback_extChartAt_symm_of_mem_target
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] {m n : WithTop ℕ∞} [IsManifold I n M]
    {V : Λ → (x : M) → TangentSpace I x} {a : Λ} {q : E}
    (hV : ContMDiffAt (𝓘(𝕜, Λ).prod I) I.tangent m
      (fun p : Λ × M ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)) (a, (extChartAt I x).symm q))
    (hmn : m + 1 ≤ n) (hq : q ∈ (extChartAt I x).target) :
    ContDiffAt 𝕜 m (fun p : Λ × E ↦ mpullback 𝓘(𝕜, E) I (extChartAt I x).symm (V p.1) p.2)
      (a, q) := by
  have : IsManifold I (m + 1) M := IsManifold.of_le hmn
  have := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := m)
  have htarget : (extChartAt I x).target ∈ 𝓝 q := (isOpen_extChartAt_target x).mem_nhds hq
  have hsymm : ContMDiffAt 𝓘(𝕜, E) I m (extChartAt I x).symm q :=
    ((contMDiffOn_extChartAt_symm (n := n) x).contMDiffAt htarget).of_le (le_self_add.trans hmn)
  -- The values of `V` along the inverse chart, as a jointly `C^m` map into the tangent bundle.
  have hF : ContMDiffAt (𝓘(𝕜, Λ).prod 𝓘(𝕜, E)) I.tangent m
      (fun p : Λ × E ↦ (⟨(extChartAt I x).symm p.2, V p.1 ((extChartAt I x).symm p.2)⟩ :
        TangentBundle I M)) (a, q) :=
    hV.comp (a, q) (contMDiffAt_fst.prodMk (hsymm.comp (a, q) contMDiffAt_snd))
  have hmem : (⟨(extChartAt I x).symm q, V a ((extChartAt I x).symm q)⟩ : TangentBundle I M) ∈
      (trivializationAt E (TangentSpace I) x).source := by
    have h := (extChartAt I x).map_target hq
    rw [extChartAt_source] at h
    simpa using h
  -- Its fibre coordinates in the trivialization at `x` are `C^m`, and they are the coordinate
  -- fields.
  have hcoord := (((trivializationAt E (TangentSpace I) x).contMDiffAt_iff
    (f := fun p : Λ × E ↦ (⟨(extChartAt I x).symm p.2, V p.1 ((extChartAt I x).symm p.2)⟩ :
      TangentBundle I M)) hmem).1 hF).2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hcoord
  refine hcoord.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds htarget] with p hp
  have h := mpullbackWithin_extChartAt_symm_apply (V p.1) ((extChartAt I x).map_target hp)
  rw [(extChartAt I x).right_inv hp, I.range_eq_univ, mpullbackWithin_univ] at h
  exact h

/-- On a boundaryless model, the linearization `TauCeti.sectionLinearization I id V x` of a vector
field `V` at `x` is the derivative, at the chart image of `x`, of the coordinate field of `V` in
the extended chart at `x`. -/
theorem TauCeti.sectionLinearization_eq_fderiv_mpullback_extChartAt_symm
    (V : (x : M) → TangentSpace I x) (x : M) :
    TauCeti.sectionLinearization (F := E) I id V x =
      fderiv 𝕜 (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V) (extChartAt I x x) :=
  ContinuousLinearMap.coe_injective (by
    rw [TauCeti.sectionLinearization_eq_vectorFieldChartDerivative,
      TauCeti.vectorFieldChartDerivative_def])

/-- On a boundaryless model, if the vector field `V` is differentiable at `x` as a section of the
tangent bundle, its coordinate field in the extended chart at `x` has, at the chart image of `x`,
the derivative `TauCeti.sectionLinearization I id V x`, the linearization of `V` at `x`. -/
theorem MDifferentiableAt.hasFDerivAt_mpullback_extChartAt_symm
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) x) :
    HasFDerivAt (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V)
      (TauCeti.sectionLinearization (F := E) I id V x) (extChartAt I x x) := by
  have hU := hV.differentiableAt_mpullbackWithin_extChartAt_symm
  rw [I.range_eq_univ, mpullbackWithin_univ] at hU
  rw [TauCeti.sectionLinearization_eq_fderiv_mpullback_extChartAt_symm]
  exact hU.hasFDerivAt

omit [I.Boundaryless] [IsManifold I 1 M] in
/-- For a chart `e` of the `C¹` maximal atlas and a point `y` of its source such that the model
range is a neighbourhood of `e.extend I y`, the coordinate field of `V` in `e.extend I` takes at
`e.extend I y` the value `d(e.extend I)_y (V y)`. -/
theorem VectorField.mpullback_extend_symm_apply_eq_mfderiv (V : (x : M) → TangentSpace I x)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) {y : M}
    (hy : y ∈ e.source) (hr : range I ∈ 𝓝 (e.extend I y)) :
    mpullback 𝓘(𝕜, E) I (e.extend I).symm V (e.extend I y) =
      mfderiv I 𝓘(𝕜, E) (e.extend I) y (V y) := by
  have hy' : y ∈ (e.extend I).source := by rwa [e.extend_source]
  have hinv := isInvertible_mfderivWithin_extend_symm he ((e.extend I).map_source hy')
  have hcomp := mfderivWithin_extend_symm_comp_mfderiv_extend' he hy
  rw [mfderivWithin_of_mem_nhds hr] at hinv hcomp
  rw [mpullback_apply, hinv.inverse_apply_eq, (e.extend I).left_inv hy']
  exact (DFunLike.congr_fun hcomp (V y)).symm

/-- **Coordinate fields under a change of chart.** On a boundaryless model, let `e` be a chart of
the `C¹` maximal atlas, and `y` a point of its source that lies in the source of the extended chart
`φ` at `x`. Then the coordinate field of `V` in `e.extend I` takes at `e.extend I y` the value at
`φ y` of the coordinate field of `V` in `φ`, mapped by the derivative at `φ y` of the transition
map `e.extend I ∘ φ.symm`. -/
theorem VectorField.mpullback_extend_symm_apply_eq_fderiv (V : (x : M) → TangentSpace I x)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) {y : M}
    (hye : y ∈ e.source) (hyx : y ∈ (extChartAt I x).source) :
    mpullback 𝓘(𝕜, E) I (e.extend I).symm V (e.extend I y) =
      fderiv 𝕜 (e.extend I ∘ (extChartAt I x).symm) (extChartAt I x y)
        (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V (extChartAt I x y)) := by
  set φ := extChartAt I x
  have hyx' : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
  have hχ : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) (e.extend I ∘ φ.symm) (φ y) :=
    (((TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm
      (IsManifold.chart_mem_maximalAtlas x) hyx').1
        (e.contMDiffAt_extend he hye)).differentiableAt one_ne_zero).mdifferentiableAt
  -- Near `y`, `e.extend I` is the transition map `e.extend I ∘ φ.symm` after `φ`.
  have heq : e.extend I =ᶠ[𝓝 y] (e.extend I ∘ φ.symm) ∘ φ := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hyx] with y' h
    simp only [Function.comp_apply, φ.left_inv h]
  have hφ := (mdifferentiableAt_extChartAt (I := I) hyx').hasMFDerivAt
  have hc : mfderiv I 𝓘(𝕜, E) (e.extend I) y (V y) =
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (e.extend I ∘ φ.symm) (φ y) (mfderiv I 𝓘(𝕜, E) φ y (V y)) := by
    rw [((hχ.hasMFDerivAt.comp y hφ).congr_of_eventuallyEq_abuse heq).mfderiv]
    -- `ContinuousLinearMap.comp_apply`, which `rw` cannot use: the codomain of the composite is
    -- the tangent space at `(e.extend I ∘ φ.symm) (φ y)`, and that of the derivative of
    -- `e.extend I` the one at `e.extend I y`.
    rfl
  rw [mpullback_extend_symm_apply_eq_mfderiv V he hye (by simp [I.range_eq_univ]), hc,
    ← mpullback_extChartAt_symm_apply_eq_mfderiv V hyx (by simp [I.range_eq_univ]),
    mfderiv_eq_fderiv]
  -- The two sides differ only in typing the derivative with tangent spaces or with `E`.
  rfl

/-- On a boundaryless model, let `e` be a chart of the `C^n` maximal atlas, with `2 ≤ n`, whose
source contains `x`. If the vector field `V` is differentiable at `x` as a section of the tangent
bundle, its coordinate field `VectorField.mpullback 𝓘(𝕜, E) I (e.extend I).symm V` in the
extended chart `e.extend I` is differentiable at `e.extend I x`. -/
theorem MDifferentiableAt.differentiableAt_mpullback_extend_symm {n : WithTop ℕ∞}
    [IsManifold I n M] (hn : 2 ≤ n) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) x) :
    DifferentiableAt 𝕜 (mpullback 𝓘(𝕜, E) I (e.extend I).symm V) (e.extend I x) := by
  set φ := extChartAt I x
  set ψ : E → E := φ ∘ (e.extend I).symm
  set χ : E → E := e.extend I ∘ φ.symm
  have he₁ := IsManifold.maximalAtlas_subset_of_le (one_le_two.trans hn) he
  have hxe : x ∈ (e.extend I).source := by rwa [e.extend_source]
  have hψx : ψ (e.extend I x) = φ x := by
    simp only [ψ, Function.comp_apply, (e.extend I).left_inv hxe]
  -- The coordinate field in the chart at `x`, and the derivative of the transition map from it
  -- to `e`, are differentiable at `φ x`.
  have hY : DifferentiableAt 𝕜 (mpullback 𝓘(𝕜, E) I φ.symm V) (ψ (e.extend I x)) :=
    hψx ▸ hV.hasFDerivAt_mpullback_extChartAt_symm.differentiableAt
  have hχ : DifferentiableAt 𝕜 (fderiv 𝕜 χ) (ψ (e.extend I x)) := by
    rw [hψx]
    refine (((TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm
      (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source H x)).1
        (e.contMDiffAt_extend he hx)).fderiv_right (m := 1) ?_).differentiableAt one_ne_zero
    simpa [one_add_one_eq_two] using hn
  have hψ : DifferentiableAt 𝕜 ψ (e.extend I x) :=
    ((TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm he hx).1
      contMDiffAt_extChartAt).differentiableAt (zero_lt_one.trans_le (one_le_two.trans hn)).ne'
  -- Near `e.extend I x`, the coordinate field in `e` is `z ↦ dχ_{ψ z} (Y (ψ z))`, where `Y` is the
  -- coordinate field in the chart at `x`.
  refine ((hχ.comp _ hψ).clm_apply (hY.comp _ hψ)).congr_of_eventuallyEq ?_
  filter_upwards [e.isOpen_extend_target.mem_nhds ((e.extend I).map_source hxe),
    (e.continuousAt_extend_symm hx).preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds
      (by rw [(e.extend I).left_inv hxe]; exact mem_extChartAt_source (I := I) x))] with z hz hz'
  have hze : (e.extend I).symm z ∈ e.source := by
    rw [← e.extend_source (I := I)]
    exact (e.extend I).map_target hz
  have h := VectorField.mpullback_extend_symm_apply_eq_fderiv V he₁ hze hz'
  rwa [(e.extend I).right_inv hz] at h

/-- On a boundaryless model, let `e` be a chart of the `C^n` maximal atlas, with `2 ≤ n`, whose
source contains `x`. If the vector field `V` is differentiable at `x` as a section of the tangent
bundle, its coordinate field in the extended chart `e.extend I` has at `e.extend I x` the
derivative `fderiv 𝕜 (VectorField.mpullback 𝓘(𝕜, E) I (e.extend I).symm V) (e.extend I x)`. -/
theorem MDifferentiableAt.hasFDerivAt_mpullback_extend_symm {n : WithTop ℕ∞}
    [IsManifold I n M] (hn : 2 ≤ n) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) x) :
    HasFDerivAt (mpullback 𝓘(𝕜, E) I (e.extend I).symm V)
      (fderiv 𝕜 (mpullback 𝓘(𝕜, E) I (e.extend I).symm V) (e.extend I x)) (e.extend I x) :=
  (hV.differentiableAt_mpullback_extend_symm hn he hx).hasFDerivAt

omit [I.Boundaryless] in
/-- Let `e` be the extended chart at `x`. If a curve `γ` has velocity `V (γ t)` within a set `s`
of times at a time `t` with `γ t` in the chart source, then `e ∘ γ` has, within `s` at `t`, the
derivative `mpullbackWithin 𝓘(𝕜, E) I e.symm V (range I) (e (γ t))`, the coordinate field of
`V` at `e (γ t)`. -/
theorem HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp_mpullbackWithin {γ : 𝕜 → M}
    {s : Set 𝕜} {t : 𝕜}
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (V (γ t))))
    (hsrc : γ t ∈ (extChartAt I x).source) :
    HasDerivWithinAt (extChartAt I x ∘ γ)
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I) (extChartAt I x (γ t)))
      s t := by
  refine (hγ.hasDerivWithinAt_extChartAt_comp hsrc).congr_deriv ?_
  rw [mpullbackWithin_extChartAt_symm_apply V hsrc]
  -- `tangentCoordChange` is by definition this fibre coordinate of the trivialization
  -- (`TangentBundle.trivializationAt_apply`, `tangentCoordChange_def`).
  rfl

section MaximalAtlas

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M']

/-- For a chart `e` of the `C¹` maximal atlas of a manifold modelled on `E`, and a point `z` of
its target, the coordinate field of `V` in `e` takes at `z` the value
`de_{e.symm z} (V (e.symm z))`. -/
theorem VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas
    (V : (x : M') → TangentSpace 𝓘(𝕜, E) x) {e : OpenPartialHomeomorph M' E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M') {z : E} (hz : z ∈ e.target) :
    mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V z = mvfderiv 𝓘(𝕜, E) e (e.symm z) (V (e.symm z)) := by
  -- For the model `E` itself, `e.extend 𝓘(𝕜, E)` is `e`.
  have h := mpullback_extend_symm_apply_eq_mfderiv V he (e.map_target hz)
    (by simp)
  rw [e.extend_modelWithCornersSelf, OpenPartialHomeomorph.coe_toPartialEquiv, e.right_inv hz] at h
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  -- The two sides differ only in typing `de` with tangent spaces or with `E`, which agree.
  exact h

/-- On a manifold modelled on `E`, let `e` be a chart of the `C^n` maximal atlas and `z` a point of
its target. If the vector field `V` is `C^m` at `e.symm z` as a section of the tangent bundle, with
`m + 1 ≤ n`, then its coordinate field `VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V` in `e` is
`C^m` at `z`. -/
theorem ContMDiffAt.contDiffAt_mpullback_symm_of_mem_maximalAtlas [CompleteSpace E]
    {m n : WithTop ℕ∞} [IsManifold 𝓘(𝕜, E) 1 M'] [IsManifold 𝓘(𝕜, E) n M']
    {V : (x : M') → TangentSpace 𝓘(𝕜, E) x} {e : OpenPartialHomeomorph M' E} {z : E}
    (hV : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E).tangent m (T% V) (e.symm z)) (hmn : m + 1 ≤ n)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M') (hz : z ∈ e.target) :
    ContDiffAt 𝕜 m (mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V) z :=
  contMDiffAt_vectorSpace_iff_contDiffAt.1
    ((e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he hz).contMDiffAt_mpullback hV hmn)

/-- On a manifold modelled on `E`, let `e` be a chart of the `C^n` maximal atlas and `z` a point of
its target. If the vector field `V` is `C^m` at `e.symm z` as a section of the tangent bundle, with
`m + 1 ≤ n`, then its reading `w ↦ de_{e.symm w} (V (e.symm w))` in `e` is `C^m` at `z`. -/
theorem ContMDiffAt.contDiffAt_mvfderiv_symm_of_mem_maximalAtlas [CompleteSpace E]
    {m n : WithTop ℕ∞} [IsManifold 𝓘(𝕜, E) 1 M'] [IsManifold 𝓘(𝕜, E) n M']
    {V : (x : M') → TangentSpace 𝓘(𝕜, E) x} {e : OpenPartialHomeomorph M' E} {z : E}
    (hV : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E).tangent m (T% V) (e.symm z)) (hmn : m + 1 ≤ n)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M') (hz : z ∈ e.target) :
    ContDiffAt 𝕜 m (fun w ↦ mvfderiv 𝓘(𝕜, E) e (e.symm w) (V (e.symm w))) z :=
  (hV.contDiffAt_mpullback_symm_of_mem_maximalAtlas hmn he hz).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun _ hw ↦
      (VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas V
        (IsManifold.maximalAtlas_subset_of_le (le_trans le_add_self hmn) he) hw).symm

/-- Let `e` be a chart of the `C^n` maximal atlas of the normed space `E`, and `Y : E → E` a map
that is `C^m` on the source of `e`, with `m + 1 ≤ n`. Then its reading
`s ↦ de_{e.symm s} (Y (e.symm s))` in `e` is `C^m` on the target of `e`. -/
theorem OpenPartialHomeomorph.contDiffOn_fderiv_symm_apply {m n : WithTop ℕ∞}
    {e : OpenPartialHomeomorph E E} (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E)
    (hm : m + 1 ≤ n) {Y : E → E} (hY : ContDiffOn 𝕜 m Y e.source) :
    ContDiffOn 𝕜 m (fun s ↦ fderiv 𝕜 e (e.symm s) (Y (e.symm s))) e.target := by
  have hmaps : MapsTo e.symm e.target e.source := fun _ hs ↦ e.map_target hs
  have he' : ContDiffOn 𝕜 n e e.source := by
    simpa using contMDiffOn_iff_contDiffOn.1 (e.contMDiffOn_extend he)
  have hes : ContDiffOn 𝕜 m e.symm e.target := by
    simpa using (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extend_symm he)).of_le
      (le_self_add.trans hm)
  exact ((he'.fderiv_of_isOpen e.open_source hm).comp hes hmaps).clm_apply (hY.comp hes hmaps)

/-- On a manifold modelled on `E`, if the vector field `V` is differentiable at `x` as a section of
the tangent bundle, its coordinate field in the chart at `x` has, at the image of `x`, the
derivative `TauCeti.sectionLinearization 𝓘(𝕜, E) id V x`, the linearization of `V` at `x`. -/
theorem MDifferentiableAt.hasFDerivAt_mpullback_chartAt_symm [IsManifold 𝓘(𝕜, E) 1 M']
    {V : (x : M') → TangentSpace 𝓘(𝕜, E) x} {x : M'}
    (hV : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E).tangent
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) M')) x) :
    HasFDerivAt (mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (chartAt E x).symm V)
      (TauCeti.sectionLinearization (F := E) 𝓘(𝕜, E) id V x) (chartAt E x x) := by
  rw [← TauCeti.extChartAt_model_symm_eq_chartAt_symm (𝕜 := 𝕜),
    ← TauCeti.extChartAt_model_apply_eq_chartAt_apply (𝕜 := 𝕜)]
  exact hV.hasFDerivAt_mpullback_extChartAt_symm

/-- On a manifold modelled on `E`, let `e` be a chart of the `C^n` maximal atlas, with `2 ≤ n`,
whose source contains `x`. If the vector field `V` is differentiable at `x` as a section of the
tangent bundle, its coordinate field `VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V` in `e` has
at `e x` the derivative `fderiv 𝕜 (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V) (e x)`. -/
theorem MDifferentiableAt.hasFDerivAt_mpullback_symm_of_mem_maximalAtlas {n : WithTop ℕ∞}
    [IsManifold 𝓘(𝕜, E) 1 M'] [IsManifold 𝓘(𝕜, E) n M'] (hn : 2 ≤ n)
    {V : (x : M') → TangentSpace 𝓘(𝕜, E) x} {x : M'}
    {e : OpenPartialHomeomorph M' E} (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M')
    (hx : x ∈ e.source)
    (hV : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E).tangent
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) M')) x) :
    HasFDerivAt (mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V)
      (fderiv 𝕜 (mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V) (e x)) (e x) := by
  have h := hV.hasFDerivAt_mpullback_extend_symm hn he hx
  -- For the model `E` itself, `e.extend 𝓘(𝕜, E)` is `e`.
  rwa [e.extend_modelWithCornersSelf, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialEquiv] at h

/-- **The change of charts to the extended chart is tangent to the identity.** On a manifold
modelled on `E`, let `q` be a partial homeomorphism with `c` in its source whose derivative at `c`,
read in the extended chart `e` at `c`, is the identity. Then the change of charts `e ∘ q.symm` has
derivative the identity at `q c`: near `q c` it is a local inverse of `q ∘ e.symm`. -/
theorem OpenPartialHomeomorph.hasFDerivAt_extChartAt_comp_symm {q : OpenPartialHomeomorph M' E}
    {c : M'} (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(𝕜, E) c).symm) (ContinuousLinearMap.id 𝕜 E)
      (extChartAt 𝓘(𝕜, E) c c)) :
    HasFDerivAt (extChartAt 𝓘(𝕜, E) c ∘ q.symm) (ContinuousLinearMap.id 𝕜 E) (q c) := by
  have h := ((chartAt E c).symm.trans q).hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl 𝕜 E)
    (a := q c) (by simp [q.map_source hcq, q.left_inv hcq])
    (by simpa [q.left_inv hcq, Function.comp_def] using hqd)
  simpa [Function.comp_def] using h

/-- **The coordinate field at a zero, in a chart tangent to the extended chart.** On a manifold
modelled on `E`, let `X` be a vector field vanishing at `c` and differentiable there, with chart
derivative `A` at `c`, and let `q` be a chart of the `C¹` maximal atlas with `c` in its source
whose derivative at `c`, read in the extended chart at `c`, is the identity. Then the coordinate
field `VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) q.symm X` of `X` in `q` has derivative `A` at
`q c`. -/
theorem MDifferentiableAt.hasFDerivAt_mpullback_symm_of_eq_zero [IsManifold 𝓘(𝕜, E) 1 M']
    {X : (x : M') → TangentSpace 𝓘(𝕜, E) x} {c : M'}
    (hX : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E).tangent
      (fun y ↦ (X y : TangentBundle 𝓘(𝕜, E) M')) c)
    (hXc : X c = 0) {A : E →L[𝕜] E}
    (hA : (A : E →ₗ[𝕜] E) = TauCeti.vectorFieldChartDerivative 𝓘(𝕜, E) X c)
    {q : OpenPartialHomeomorph M' E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M')
    (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(𝕜, E) c).symm) (ContinuousLinearMap.id 𝕜 E)
      (extChartAt 𝓘(𝕜, E) c c)) :
    HasFDerivAt (mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) q.symm X) A (q c) := by
  set e := extChartAt 𝓘(𝕜, E) c
  set W : E → E := mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm X
  set T : E → E →L[𝕜] E := fderiv 𝕜 (q ∘ e.symm)
  have hcs : q.symm (q c) = c := q.left_inv hcq
  -- The coordinate field `W` of `X` in `e` vanishes at `e c`, with derivative `A` there.
  have hW : HasFDerivAt W A (e c) := by
    have h := hX.differentiableAt_mpullbackWithin_extChartAt_symm
    rw [modelWithCornersSelf_coe, range_id, mpullbackWithin_univ] at h
    convert h.hasFDerivAt
    exact ContinuousLinearMap.coe_injective
      (by rw [hA, TauCeti.vectorFieldChartDerivative_def])
  have hW₀ : W (e c) = 0 := (mpullback_extChartAt_symm_self X c).trans hXc
  -- The change of charts `q ∘ e.symm` is `C¹` at `e c`, with derivative the identity there.
  have hT : ContDiffAt 𝕜 1 (q ∘ e.symm) (e c) := by
    have h := TauCeti.contDiffAt_symm_trans_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas c) hq (z := e c)
      (by simp [e, hcq])
    rwa [OpenPartialHomeomorph.coe_trans,
      ← TauCeti.extChartAt_model_symm_eq_chartAt_symm (𝕜 := 𝕜)] at h
  have hTc : ContinuousAt T (e c) := (hT.fderiv_right (m := 0) (by norm_num)).continuousAt
  -- As `W (e c) = 0`, only the continuity of `T` at `e c` enters the derivative of
  -- `w ↦ T w (W w)` there.
  have h₁ := (HasFDerivWithinAt.clm_apply_of_eq_zero hTc.continuousWithinAt
    hW.hasFDerivWithinAt hW₀).hasFDerivAt Filter.univ_mem
  have hTc₀ : T (e c) = ContinuousLinearMap.id 𝕜 E := hqd.fderiv
  rw [hTc₀, ContinuousLinearMap.id_comp] at h₁
  have h₁' : HasFDerivAt (fun w ↦ T w (W w)) A ((e ∘ q.symm) (q c)) := by
    rwa [Function.comp_apply, hcs]
  refine (h₁'.comp (q c) (q.hasFDerivAt_extChartAt_comp_symm hcq hqd)).congr_of_eventuallyEq ?_
  -- Near `q c`, the coordinate field in `q` is `z ↦ T w (W w)` with `w = e (q.symm z)`.
  filter_upwards [q.open_target.mem_nhds (q.map_source hcq),
    (q.continuousAt_symm (q.map_source hcq)).preimage_mem_nhds
      (by rw [hcs]; exact extChartAt_source_mem_nhds (I := 𝓘(𝕜, E)) c)]
    with z hz (hze : q.symm z ∈ e.source)
  have h := mpullback_extend_symm_apply_eq_fderiv X hq (q.map_target hz) hze
  rw [q.extend_modelWithCornersSelf, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialEquiv, q.right_inv hz] at h
  simp only [Function.comp_apply]
  exact h

/-- **A curve moving with a vector field, read in a chart of the maximal atlas.** On a manifold
modelled on `E`, let `q` be a chart of the `C¹` maximal atlas. If a curve `γ` has velocity
`X (γ t)` at a time `t` with `γ t ∈ q.source`, then `q ∘ γ` has derivative at `t` the value at
`q (γ t)` of the coordinate field `VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) q.symm X` of `X`
in `q`. -/
theorem HasMFDerivAt.hasDerivAt_comp_mpullback_symm_of_mem_maximalAtlas
    [IsManifold 𝓘(𝕜, E) 1 M'] {X : (x : M') → TangentSpace 𝓘(𝕜, E) x}
    {q : OpenPartialHomeomorph M' E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M')
    {γ : 𝕜 → M'} {t : 𝕜}
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (X (γ t))))
    (ht : γ t ∈ q.source) :
    HasDerivAt (q ∘ γ) (mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) q.symm X (q (γ t))) t := by
  have hqd := (((contMDiffOn_of_mem_maximalAtlas hq).contMDiffAt
    (q.open_source.mem_nhds ht)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h : HasFDerivAt (q ∘ γ) ((1 : 𝕜 →L[𝕜] 𝕜).smulRight
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q (γ t) (X (γ t)) : E)) t := by
    refine (hasMFDerivAt_iff_hasFDerivAt.1 (hqd.comp t hγ)).congr_fderiv ?_
    ext
    -- `L (1 • v) = 1 • L v` for `L` the derivative of `q`, typed with tangent spaces.
    exact ContinuousLinearMap.map_smul _ _ _
  refine (hasDerivAt_iff_hasFDerivAt.2 h).congr_deriv ?_
  rw [mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas X hq (q.map_source ht), q.left_inv ht,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]

/-- Let `e` be a chart of the `C¹` maximal atlas of a manifold modelled on `E`, `U ⊆ e.source`
open, and `Z` a vector field on `E`. If the vector field `V` agrees on `U` with the pullback of
`Z` along the restriction of `e` to `U`, then the coordinate field of `V` in `e` equals `Z` near
`e x`, for every `x ∈ U`. -/
theorem VectorField.mpullback_symm_eventuallyEq_of_forall_eq_mpullback [IsManifold 𝓘(𝕜, E) 1 M']
    {V : (x : M') → TangentSpace 𝓘(𝕜, E) x} {e : OpenPartialHomeomorph M' E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M') {U : TopologicalSpace.Opens M'}
    (hU : (U : Set M') ⊆ e.source) (Z : (z : E) → TangentSpace 𝓘(𝕜, E) z)
    (hV : ∀ x (hx : x ∈ U), V x = mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (fun y : U ↦ e y) Z ⟨x, hx⟩)
    {x : M'} (hx : x ∈ U) :
    mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V =ᶠ[𝓝 (e x)] Z := by
  have hΦ : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) 1 (fun y : U ↦ e y) :=
    e.isLocalDiffeomorph_restrict_of_mem_maximalAtlas he hU
  filter_upwards [e.tendsto_symm (hU hx) (U.isOpen.mem_nhds hx),
    e.open_target.mem_nhds (e.map_source (hU hx))] with z hz hzt
  have h := (hΦ ⟨_, hz⟩).mfderiv_apply_mpullback one_ne_zero Z
  rw [e.right_inv hzt] at h
  rw [mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas V he hzt,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply, hV _ hz]
  exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := U) (f := e) _).symm.trans h

/-- On a manifold modelled on `E`, let `e` be a chart of the `C¹` maximal atlas, `U` an open subset
of its source, and `Z` a vector field on `E`. Then some vector field `V` on the manifold, such as
the extension by `0` of the pullback of `Z` along `e|U`, agrees on `U` with that pullback, and its
coordinate field in `e` equals `Z` near the image of each point of `U`. -/
theorem VectorField.exists_forall_eq_mpullback_and_mpullback_symm_eventuallyEq
    [IsManifold 𝓘(𝕜, E) 1 M'] {e : OpenPartialHomeomorph M' E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M') {U : TopologicalSpace.Opens M'}
    (hU : (U : Set M') ⊆ e.source) (Z : (z : E) → TangentSpace 𝓘(𝕜, E) z) :
    ∃ V : (x : M') → TangentSpace 𝓘(𝕜, E) x,
      (∀ x (hx : x ∈ U), V x = mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (fun y : U ↦ e y) Z ⟨x, hx⟩) ∧
      ∀ x ∈ U, mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V =ᶠ[𝓝 (e x)] Z := by
  -- The extension by `0` of the pullback of `Z` along `e|U`.
  set V := TauCeti.extendSectionByZero (V := TangentSpace 𝓘(𝕜, E))
    (mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (fun y : U ↦ e y) Z)
  have hV (x : M') (hx : x ∈ U) :
      V x = mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (fun y : U ↦ e y) Z ⟨x, hx⟩ :=
    extendSectionByZero_tangentSpace_of_mem _ hx
  exact ⟨V, hV, fun x hx ↦ mpullback_symm_eventuallyEq_of_forall_eq_mpullback he hU Z hV hx⟩

end MaximalAtlas


end
