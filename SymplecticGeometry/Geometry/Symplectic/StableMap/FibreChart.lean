/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
import SymplecticGeometry.Analysis.Complex.Beltrami.Parametric
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.Submersion.FiberChart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Complex.Beltrami.Isothermal

/-!
# Fibre charts of a family of nodal curves

Off the nodes, the projection of a family of nodal curves `F : NodalCurveFamily I B X Y` is a
submersion from the smooth locus `Y`, of dimension `dim B + 2`, to the base `B`
(`NodalCurveFamily.isSubmersion_proj_comp_incl`). Near any point `y₀` of `Y` the local normal
form of a submersion therefore gives a fibre chart
(`SymplecticGeometry.NodalCurveFamily.exists_fibreChart`): a partial diffeomorphism `σ` from a
box `V ×ˢ D` of `B × ℂ` onto an open neighbourhood of `y₀` in `Y`, over the base. It can be
taken with image inside any given neighbourhood of `y₀`
(`SymplecticGeometry.NodalCurveFamily.exists_fibreChart_subset`), such as the complement of the
nodes and the marks of a chart of stable curves. It is a
diffeomorphism onto its image, with smooth inverse, which a smooth open embedding over the base
need not be. With such a `σ`, `PartialDiffeomorph.fiberTransport σ b` moves the part of a fibre
in the image of `σ` to the fibre over `b`, smoothly in `b`; its lemmas are in
`SymplecticGeometry/Geometry/Manifold/Submersion/FiberChart.lean`, for the map
`F.proj ∘ F.incl`.

The complement of `E` in `E × ℂ` that a submersion comes with is isomorphic to `ℂ`, by Tau Ceti's
`TauCeti.nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv`, so the fibre coordinate
of the chart can be taken in `ℂ`.

Along the slices `{b} × ℂ`, the differential of such a chart takes values in the vertical spaces
(`NodalCurveFamily.mfderiv_mem_verticalSpace`); as a linear map from `ℂ` to the vertical space,
it is `NodalCurveFamily.verticalDerivInChart`. The structures read in a chart below are pulled
back along it.

Read in such a chart, the fibre structures `NodalCurveFamily.verticalStructure` become a field
of complex structures of the plane (`NodalCurveFamily.verticalStructureInChart`): at `(b, w)`,
the endomorphism `j` of `ℂ` such that `dσ (0, j v)` is the vertical structure at `σ (b, w)`
applied to `dσ (0, v)` (`NodalCurveFamily.mfderiv_verticalStructureInChart`). It squares to
`-1` (`NodalCurveFamily.verticalStructureInChart_apply_apply`) and is smooth jointly in
`(b, w)` (`NodalCurveFamily.contMDiffAt_verticalStructureInChart`,
`NodalCurveFamily.contMDiffOn_verticalStructureInChart`); hence smooth in `w` for fixed `b`
(`NodalCurveFamily.contDiffOn_verticalStructureInChart`) and, read through a chart of the base,
smooth in the chart coordinate and `w`
(`NodalCurveFamily.contDiffOn_verticalStructureInChart_extChartAt_symm`). Near each point it is
`snd ∘ dσ⁻¹ ∘ J ∘ dσ ∘ inr` for a smooth endomorphism field `J` that restricts to the fibre
structures, which the family provides. Read in tangent coordinates, the differential
`dσ_(b, w) ∘ inr` of `w ↦ σ (b, w)` is smooth in `(b, w)` by Tau Ceti's
`ContMDiffAt.mfderiv_right`, applied to this family of maps on `ℂ` with `(b, w)` as parameter,
so that only the tangent coordinates of `Y` enter; its composite with `J`
is smooth by `ContMDiffAt.inTangentCoordinates_comp`, and the composite with the differential of
`snd ∘ σ⁻¹` is then a smooth map into `ℂ →L[ℝ] ℂ` by
`SymplecticGeometry.contMDiffAt_mvfderiv_comp_of_inTangentCoordinates`. That slice vectors go
to vertical ones, and vertical vectors come from slice vectors, are lemmas about partial
diffeomorphisms over the base (`PartialDiffeomorph.mfderiv_mfderiv_apply_eq_fst`,
`PartialDiffeomorph.mfderiv_mk_zero_snd_mfderiv_symm`). This is the planar almost complex
structure of a fibre in a chart, as in McDuff–Salamon [McDuffSalamon2012], and the same pullback
as Tau Ceti's `TauCeti.ContMDiffAlmostComplexStructure.chartPushforward`, here along a partial
diffeomorphism from `B × ℂ` and for the vertical tangent spaces only.

On vertical vectors, the differential of the fibre coordinate `Prod.snd ∘ σ.symm` is injective
(`NodalCurveFamily.injective_snd_mfderiv_symm`) and carries the fibre structures to the field read
in the chart (`NodalCurveFamily.isComplexLinear_snd_mfderiv_symm`). Composing it with an
isothermal chart of the plane for that field over one point of the base, smooth with smooth
inverse, from Tau Ceti's `TauCeti.Beltrami.exists_centered_smooth_isothermal_chart`, gives
holomorphic coordinates along that fibre (`NodalCurveFamily.exists_fibreCoordinate`): a map to
`ℂ`, differentiable near the point, injective on the fibre there, whose differential on the
vertical spaces of the fibre is injective and complex linear for multiplication by `i`, and which
has a smooth inverse along the fibre. The construction is adapted from Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.exists_isothermal_chart`, which composes a chart of a
surface with an isothermal chart for the structure read in it and gets complex linearity by the
chain rule. Here the chart is a fibre chart from `B × ℂ` instead, the isothermal chart is taken
for the field over a single point of the base, and only vertical vectors are considered.

A map on the total space that agrees with the fibre coordinate `Prod.snd ∘ σ.symm` on the target
of `σ` is continuous on the image of that target, since the inclusion of the smooth locus is an
open embedding (`NodalCurveFamily.continuousOn_image_target_of_forall_eq_snd_symm`).

Over base points `bs m` that tend to `b₀`, the fields read in `σ` have isothermal charts on one
neighbourhood of a point `w₀`, converging in `C¹` to one for the field over `b₀`, with inverses
that converge in `C¹` on one neighbourhood of the image of `w₀`
(`NodalCurveFamily.exists_isothermal_charts_verticalStructureInChart_tendstoUniformlyOn`). This
applies `TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn_of_mul_self_eq_neg_one`
(`SymplecticGeometry/Analysis/Complex/Beltrami/Parametric.lean`) to the fields read in `σ`, with
the base point read in a chart of `B`. These are the charts of a standard domain in the proof of
[Pardon2016], Theorem 9.2.10, where the fibres move.

A relative form `η` with values in `TM` is read in such a chart in the same way
(`NodalCurveFamily.relativeFormInChart`): at `(q, y)`, the map `v ↦ η (σ q, y) (dσ (0, v))` from
`ℂ` to `T_y M`, linear in `η`. Followed by the trivialization of `TM` at a point `y₀`, the reading
of a smooth relative form is smooth jointly in `(q, y)`
(`NodalCurveFamily.contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart`), also with `y`
given by its coordinate in the chart at `y₀`
(`NodalCurveFamily.contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart_extChartAt_symm`),
and for a linear family `L` of smooth relative forms on a finite-dimensional space, jointly in
the vector too
(`NodalCurveFamily.contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart_linearMap`).
Near each point the form is the restriction of a smooth section of `Hom(TY, TM)`, which Tau Ceti's
`TauCeti.DomainDependentHomSection.contMDiffOn_inCoordinates` reads smoothly in coordinates, and
the differential of `σ` along the slices is smooth in tangent coordinates, as above.
The proof follows that of `CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback`, with the
point of the curve moving. Such readings serve to write the structure `J̃` of the proof of
[Pardon2016], Theorem 9.2.10, in fibre charts.

Conversely, a family `S q x : ℂ →L[ℝ] E'` on `B × M` gives a relative form
(`NodalCurveFamily.relativeFormOfChart`): on the target of `σ` times the base set of the
trivialization of `TM` at `m₀`, it sends a vertical vector `v` at `y` to the inverse of that
trivialization applied to `S (σ⁻¹ y) x` of the `ℂ` component of `dσ⁻¹ v`, and it is `0`
elsewhere. Read in `σ` and followed by the trivialization it gives `S` back
(`NodalCurveFamily.continuousLinearMapAt_comp_relativeFormInChart_relativeFormOfChart`). It is
smooth when `S` is smooth and vanishes off a closed subset `K` of `Y × M` that lies in the target
of `σ` times that base set
(`NodalCurveFamily.relativeFormOfChart_mem_smoothRelativeForms`): the same formula on all
tangent vectors is then one smooth section of `Hom(TY, TM)` over all of `Y × M`, since near
points of `K` it is, in tangent coordinates, a coordinate change of `TM` composed with `S` along
`σ⁻¹` and with the differential of the fibre coordinate `Prod.snd ∘ σ⁻¹`
(`MDifferentiableAt.mvfderiv_snd_comp`), and off `K` it is `0`. A closed `K` stands in
for the usual bump function, which would need `Y` and `M` to be Hausdorff. The section is read in
tangent coordinates through `Bundle.Pullback.contMDiffAt_hom_section_iff_inCoordinates`, as Tau
Ceti's `TauCeti.DomainDependentHomSection.ofContDiff` does through `contMDiffAt_hom_bundle` and
`ContinuousLinearMap.inCoordinates_pullback_of_mem`. When the total space is Hausdorff and
`S (σ⁻¹ y) x` vanishes for `y` off a compact set `K` of `Y`, the form vanishes near every set of
the total space that misses the image of `K`
(`NodalCurveFamily.relativeFormOfChart_mem_relativeFormsVanishingNear`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016]
-/

public section

open Manifold Set Topology Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace NodalCurveFamily

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd H ℂ) Y] [IsManifold (I.prod 𝓘(ℝ, ℂ)) ∞ Y]

/-- **Fibre charts of a family of nodal curves inside a neighbourhood.** For a base modelled
without boundary on a finite-dimensional space, around each point `y₀` of the smooth locus and
inside each neighbourhood `O` of `y₀` there are open sets `V ∋ proj (incl y₀)` of the base and
`D` of `ℂ` and a smooth partial diffeomorphism `σ` from `V ×ˢ D` onto an open neighbourhood of
`y₀` contained in `O`, over the base: `proj (incl (σ q)) = q.1` for `q ∈ V ×ˢ D`. -/
theorem exists_fibreChart_subset [I.Boundaryless] [FiniteDimensional ℝ E]
    (F : NodalCurveFamily I B X Y) (y₀ : Y) {O : Set Y} (hO : O ∈ 𝓝 y₀) :
    ∃ (V : Set B) (D : Set ℂ)
      (σ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (B × ℂ) Y ∞),
      IsOpen V ∧ F.proj (F.incl y₀) ∈ V ∧ IsOpen D ∧ σ.source = V ×ˢ D ∧ y₀ ∈ σ.target ∧
      σ.target ⊆ O ∧ ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1 := by
  have h := (F.isSubmersion_proj_comp_incl.isSubmersionAt y₀).isSubmersionAtOfComplement_complement
  obtain ⟨e⟩ := TauCeti.nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv h.equiv.symm
    (ContinuousLinearEquiv.refl ℝ (E × ℂ))
  exact (h.trans_F e).exists_fiberChart_subset hO

/-- **Fibre charts of a family of nodal curves.** For a base modelled without boundary on a
finite-dimensional space, around each point `y₀` of the smooth locus there are open sets
`V ∋ proj (incl y₀)` of the base and `D` of `ℂ` and a smooth partial diffeomorphism `σ` from
`V ×ˢ D` onto an open neighbourhood of `y₀` in the smooth locus, over the base:
`proj (incl (σ q)) = q.1` for `q ∈ V ×ˢ D`. -/
theorem exists_fibreChart [I.Boundaryless] [FiniteDimensional ℝ E]
    (F : NodalCurveFamily I B X Y) (y₀ : Y) :
    ∃ (V : Set B) (D : Set ℂ)
      (σ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (B × ℂ) Y ∞),
      IsOpen V ∧ F.proj (F.incl y₀) ∈ V ∧ IsOpen D ∧ σ.source = V ×ˢ D ∧ y₀ ∈ σ.target ∧
      ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1 := by
  obtain ⟨V, D, σ, hV, hb, hD, hs, hy, -, hσ⟩ := F.exists_fibreChart_subset y₀ Filter.univ_mem
  exact ⟨V, D, σ, hV, hb, hD, hs, hy, hσ⟩

section InChart

variable (F : NodalCurveFamily I B X Y)
  (σ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (B × ℂ) Y ∞)

/-- **The vertical differential of a chart.** For a map `σ` from `B × ℂ` to the smooth locus and
a point `q`, the real linear map `v ↦ dσ (0, v)` from `ℂ` to the vertical space at `σ q`: the
differential of `σ` along the slice `{q.1} × ℂ`. It is `0` when `dσ (0, v)` is not vertical for
some `v`, which does not happen on the source of a partial diffeomorphism over the base
(`NodalCurveFamily.verticalDerivInChart_apply`). -/
noncomputable def verticalDerivInChart (q : B × ℂ) : ℂ →ₗ[ℝ] F.verticalSpace (σ q) :=
  haveI := Classical.dec
  if h : ∀ v : ℂ, mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q (0, v) ∈
      F.verticalSpace (σ q) then
    LinearMap.codRestrict _
      ((mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q).toLinearMap ∘ₗ LinearMap.inr ℝ E ℂ) h
  else 0

theorem verticalDerivInChart_def (q : B × ℂ) :
    F.verticalDerivInChart σ q =
      haveI := Classical.dec
      if h : ∀ v : ℂ, mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q (0, v) ∈
          F.verticalSpace (σ q) then
        LinearMap.codRestrict _
          ((mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q).toLinearMap ∘ₗ
            LinearMap.inr ℝ E ℂ) h
      else 0 :=
  (rfl)

/-- **The fibre structures read in a chart.** For a map `σ` from `B × ℂ` to the smooth locus and
a point `(b, w)`, the endomorphism of `ℂ` obtained by pulling `F.verticalStructure (σ (b, w))`
back along the vertical differential `v ↦ dσ (0, v)` (`NodalCurveFamily.verticalDerivInChart`)
and reading the result in the `ℂ` factor through `dσ⁻¹`. It is meaningful when `σ` is a partial
diffeomorphism over the base and `(b, w)` is in its source
(`NodalCurveFamily.mfderiv_verticalStructureInChart`); it is `0` when `dσ (0, v)` is not
vertical for some `v`. -/
noncomputable def verticalStructureInChart (b : B) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((ContinuousLinearMap.snd ℝ E ℂ ∘L
        mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w))).toLinearMap ∘ₗ
      (F.verticalSpace (σ (b, w))).subtype ∘ₗ (F.verticalStructure (σ (b, w))).toLinearMap ∘ₗ
      F.verticalDerivInChart σ (b, w))

theorem verticalStructureInChart_def (b : B) (w : ℂ) :
    F.verticalStructureInChart σ b w =
      LinearMap.toContinuousLinearMap
        ((ContinuousLinearMap.snd ℝ E ℂ ∘L
            mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w))).toLinearMap ∘ₗ
          (F.verticalSpace (σ (b, w))).subtype ∘ₗ
            (F.verticalStructure (σ (b, w))).toLinearMap ∘ₗ
          F.verticalDerivInChart σ (b, w)) :=
  (rfl)

variable {F σ}

/-- Along a map `σ` over the base, the differential of `σ` sends the vectors tangent to the
slices `{b} × ℂ` to vertical vectors. -/
theorem mfderiv_mem_verticalSpace (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {q : B × ℂ} (hq : q ∈ σ.source) (v : ℂ) :
    mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q (0, v) ∈ F.verticalSpace (σ q) := by
  rw [mem_verticalSpace_iff]
  exact σ.mfderiv_mfderiv_apply_eq_fst hσ (by simp) hq
    (F.isSubmersion_proj_comp_incl.contMDiff.mdifferentiableAt (by simp)) (0, v)

/-- At a point `q` of the source of a partial diffeomorphism `σ` over the base, the vertical
differential of `σ` sends `v` to the vertical vector `dσ (0, v)`. -/
theorem verticalDerivInChart_apply (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {q : B × ℂ} (hq : q ∈ σ.source) (v : ℂ) :
    F.verticalDerivInChart σ q v = ⟨_, mfderiv_mem_verticalSpace hσ hq v⟩ := by
  rw [verticalDerivInChart_def, dite_eq_left fun v ↦ mfderiv_mem_verticalSpace hσ hq v]
  -- What is left unfolds the composite of linear maps applied to `v`.
  rfl

/-- At a point of the source of a partial diffeomorphism `σ` over the base, the fibre structure
read in `σ` is the vertical structure at `σ (b, w)`, applied to `dσ (0, v)` and read back
through `dσ⁻¹` in the `ℂ` factor. -/
theorem verticalStructureInChart_apply (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {b : B} {w : ℂ} (hq : (b, w) ∈ σ.source) (v : ℂ) :
    F.verticalStructureInChart σ b w v =
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w))
        (F.verticalStructure (σ (b, w)) ⟨_, mfderiv_mem_verticalSpace hσ hq v⟩)).2 := by
  simp only [verticalStructureInChart_def, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    Function.comp_apply, verticalDerivInChart_apply hσ hq]
  -- What is left unfolds the composite of linear maps applied to `v`.
  rfl

/-- **The fibre structures read in a chart intertwine the differential.** Along a partial
diffeomorphism `σ` over the base, `dσ (0, j v)` is the vertical structure applied to
`dσ (0, v)`, where `j` is the fibre structure read in `σ`. -/
theorem mfderiv_verticalStructureInChart (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {b : B} {w : ℂ} (hq : (b, w) ∈ σ.source) (v : ℂ) :
    mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ (b, w) (0, F.verticalStructureInChart σ b w v) =
      F.verticalStructure (σ (b, w)) ⟨_, mfderiv_mem_verticalSpace hσ hq v⟩ := by
  rw [verticalStructureInChart_apply hσ hq]
  exact σ.mfderiv_mk_zero_snd_mfderiv_symm hσ (by simp) hq
    (F.isSubmersion_proj_comp_incl.contMDiff.mdifferentiableAt (by simp))
    ((mem_verticalSpace_iff F).1 (Submodule.coe_mem _))

/-- **The fibre structures read in a chart are complex structures** of the plane: along a
partial diffeomorphism `σ` over the base, `j (j v) = -v` at each point of the source. -/
theorem verticalStructureInChart_apply_apply
    (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1) {b : B} {w : ℂ}
    (hq : (b, w) ∈ σ.source) (v : ℂ) :
    F.verticalStructureInChart σ b w (F.verticalStructureInChart σ b w v) = -v := by
  set j := F.verticalStructureInChart σ b w
  set A := mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ (b, w)
  have hA : A (0, j (j v)) = A (0, -v) := by
    have h1 : (⟨A (0, j v), mfderiv_mem_verticalSpace hσ hq (j v)⟩ : F.verticalSpace (σ (b, w))) =
        F.verticalStructure (σ (b, w)) ⟨_, mfderiv_mem_verticalSpace hσ hq v⟩ :=
      Subtype.ext (mfderiv_verticalStructureInChart hσ hq v)
    rw [mfderiv_verticalStructureInChart hσ hq, h1, TauCeti.AlmostComplexStructure.apply_apply]
    exact (congrArg A (show ((0 : E), -v) = -((0 : E), v) by simp)).trans (map_neg A _) |>.symm
  have h := (σ.mfderiv_symm_apply_mfderiv_apply (by simp) hq (0, j (j v))).symm.trans
    ((congrArg (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w))) hA).trans
      (σ.mfderiv_symm_apply_mfderiv_apply (by simp) hq (0, -v)))
  exact congrArg Prod.snd h

/-- At a point `(b, w)` of the source of a partial diffeomorphism `σ` over the base, the fibre
structure read in `σ` is `snd ∘ dσ⁻¹ ∘ J ∘ dσ ∘ inr` for any endomorphism `J` of the tangent
space at `σ (b, w)` that restricts to the vertical structure. -/
theorem verticalStructureInChart_eq (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {b : B} {w : ℂ} (hq : (b, w) ∈ σ.source)
    (J : TangentSpace (I.prod 𝓘(ℝ, ℂ)) (σ (b, w)) →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℂ)) (σ (b, w)))
    (hJ : ∀ u : F.verticalSpace (σ (b, w)), J u = F.verticalStructure (σ (b, w)) u) :
    F.verticalStructureInChart σ b w =
      ContinuousLinearMap.snd ℝ E ℂ ∘L
        mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w)) ∘L J ∘L
          mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ (b, w) ∘L ContinuousLinearMap.inr ℝ E ℂ := by
  ext v
  rw [verticalStructureInChart_apply hσ hq, ← hJ]
  -- Both sides are the same composite of linear maps applied to `v`.
  rfl

/-- **The fibre structures read in a chart are smooth jointly in the base point.** Along a
partial diffeomorphism `σ` over the base, the fibre structure read in `σ` is smooth, as a function
of `(b, w)`, at each point of the source. -/
theorem contMDiffAt_verticalStructureInChart [IsManifold I ∞ B]
    (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1) {q₀ : B × ℂ} (hq₀ : q₀ ∈ σ.source) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (fun q : B × ℂ ↦ F.verticalStructureInChart σ q.1 q.2) q₀ := by
  obtain ⟨U, hU, J, hJ, hJV⟩ := F.exists_contMDiffOn_restrict (σ q₀)
  have hσ₀ : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞ σ q₀ := σ.contMDiffAt hq₀
  -- The differential of `σ` along the slices `{q.1} × ℂ`, then `J` along it, read in tangent
  -- coordinates. Its source is the model space `ℂ`, so only the coordinates of `Y` enter.
  have hA := ContMDiffAt.mfderiv_right (f := fun b w ↦ σ (b, w)) (m := ∞)
    (σ.contMDiffAt hq₀) (by simp)
  -- Stated through `inTangentCoordinates`, the form that `inTangentCoordinates_comp` expects;
  -- elaborating `contMDiffAt_hom_bundle` against this type directly does not finish.
  have hK0 := ((contMDiffAt_hom_bundle _).1 ((hJ.contMDiffAt hU).comp q₀ hσ₀)).2
  have hK : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E × ℂ →L[ℝ] E × ℂ) ∞
      (inTangentCoordinates (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ σ (fun q ↦ J (σ q)) q₀) q₀ :=
    hK0
  have hJA := ContMDiffAt.inTangentCoordinates_comp 𝓘(ℝ, ℂ) hσ₀.continuousAt hK hA
  -- Composing with the differential of `snd ∘ σ⁻¹` lands in `ℂ →L[ℝ] ℂ`.
  have hφ : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (Prod.snd ∘ σ.symm) (σ q₀) :=
    contMDiffAt_snd.comp _ (σ.symm.contMDiffAt (σ.map_source hq₀))
  have hM := contMDiffAt_mvfderiv_comp_of_inTangentCoordinates (I.prod 𝓘(ℝ, ℂ)) hφ hσ₀ hJA
    (m := ∞) (n := ∞) (by simp)
  refine hM.congr_of_eventuallyEq ?_
  filter_upwards [σ.open_source.mem_nhds hq₀, hσ₀.continuousAt.preimage_mem_nhds hU]
    with ⟨b, w⟩ h1 h2
  rw [verticalStructureInChart_eq hσ h1 (J (σ (b, w))) (hJV _ h2)]
  have hy : σ (b, w) ∈ σ.target := σ.map_source h1
  have e1 : mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) (fun w ↦ σ (b, w)) w =
      mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ (b, w) ∘L ContinuousLinearMap.inr ℝ E ℂ :=
    (σ.mdifferentiableAt (by simp) h1).mfderiv_comp_prodMk_right
  dsimp only
  rw [e1, (σ.symm.mdifferentiableAt (by simp) hy).mvfderiv_snd_comp]
  exact (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- **The fibre structures read in a chart are smooth jointly in the base point**, on the whole
source of a partial diffeomorphism `σ` over the base. -/
theorem contMDiffOn_verticalStructureInChart [IsManifold I ∞ B]
    (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (fun q : B × ℂ ↦ F.verticalStructureInChart σ q.1 q.2) σ.source := fun _ hq ↦
  (contMDiffAt_verticalStructureInChart hσ hq).contMDiffWithinAt

/-- **The fibre structures read in a chart are smooth.** Along a partial diffeomorphism `σ` over
the base, the fibre structure read in `σ` is smooth on the slice `{w | (b, w) ∈ σ.source}` of the
source; for a fibre chart with source `V ×ˢ D` and `b ∈ V`, this slice is `D`. -/
theorem contDiffOn_verticalStructureInChart [IsManifold I ∞ B]
    (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1) (b : B) :
    ContDiffOn ℝ ∞ (F.verticalStructureInChart σ b) ((b, ·) ⁻¹' σ.source) := by
  have hg : ContMDiff 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) ∞ fun w : ℂ ↦ (b, w) :=
    contMDiff_const.prodMk contMDiff_id
  have h := (contMDiffOn_verticalStructureInChart hσ).comp hg.contMDiffOn
    (s := (b, ·) ⁻¹' σ.source) fun _ h ↦ h
  simp only [Function.comp_def] at h
  exact contMDiffOn_iff_contDiffOn.1 h

/-- **The fibre structures read in a chart, in a chart of the base, are smooth jointly.** Along a
partial diffeomorphism `σ` over the base, the fibre structure read in `σ` at
`((extChartAt I b₀).symm x, w)` is smooth in `(x, w)` on the set of the `(x, w)` with `x` in the
target of the extended chart of `B` at `b₀` and `((extChartAt I b₀).symm x, w)` in the source of
`σ`. -/
theorem contDiffOn_verticalStructureInChart_extChartAt_symm [IsManifold I ∞ B]
    (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1) (b₀ : B) :
    ContDiffOn ℝ ∞
      (fun p : E × ℂ ↦ F.verticalStructureInChart σ ((extChartAt I b₀).symm p.1) p.2)
      {p | p.1 ∈ (extChartAt I b₀).target ∧ ((extChartAt I b₀).symm p.1, p.2) ∈ σ.source} :=
  (contMDiffOn_verticalStructureInChart hσ).contDiffOn_comp_extChartAt_symm_prodMap b₀

/-- **The vertical differential of a chart inverts its fibre coordinate on vertical vectors.**
Along a partial diffeomorphism `σ` over the base, at a point `q` of its source, the vertical
differential of `σ` at `q`, applied to the fibre part of `dσ⁻¹ u`, gives back each vertical
vector `u` at `σ q`. -/
theorem verticalDerivInChart_snd_mfderiv_symm (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {q : B × ℂ} (hq : q ∈ σ.source) (u : F.verticalSpace (σ q)) :
    F.verticalDerivInChart σ q
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ q) u).2 = u := by
  rw [verticalDerivInChart_apply hσ hq]
  exact Subtype.ext <| σ.mfderiv_mk_zero_snd_mfderiv_symm hσ (by simp) hq
    (F.isSubmersion_proj_comp_incl.contMDiff.mdifferentiableAt (by simp))
    ((mem_verticalSpace_iff F).1 u.property)

/-- **The fibre coordinate of a chart is complex linear on vertical vectors.** Along a partial
diffeomorphism `σ` over the base, at a point `(b, w)` of its source, the differential of the
fibre coordinate `Prod.snd ∘ σ.symm` at `σ (b, w)`, restricted to the vertical space, carries
the vertical structure to the fibre structure read in `σ` at `(b, w)`. -/
theorem isComplexLinear_snd_mfderiv_symm (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {b : B} {w : ℂ} (hq : (b, w) ∈ σ.source) :
    TauCeti.IsComplexLinear (F.verticalStructure (σ (b, w))).toLinearMap
      (F.verticalStructureInChart σ b w).toLinearMap
      ((ContinuousLinearMap.snd ℝ E ℂ ∘L
          mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w))).toLinearMap ∘ₗ
        (F.verticalSpace (σ (b, w))).subtype) := by
  refine TauCeti.isComplexLinear_of_apply fun u ↦ ?_
  set v := (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w)) u).2
  have hu : (⟨_, mfderiv_mem_verticalSpace hσ hq v⟩ : F.verticalSpace (σ (b, w))) = u :=
    (verticalDerivInChart_apply hσ hq v).symm.trans (verticalDerivInChart_snd_mfderiv_symm hσ hq u)
  have h := verticalStructureInChart_apply hσ hq v
  rw [hu] at h
  exact h.symm

/-- **The fibre coordinate of a chart is injective on vertical vectors.** Along a partial
diffeomorphism `σ` over the base, at a point `(b, w)` of its source, the differential of the
fibre coordinate `Prod.snd ∘ σ.symm` at `σ (b, w)` is injective on the vertical space. -/
theorem injective_snd_mfderiv_symm (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {b : B} {w : ℂ} (hq : (b, w) ∈ σ.source) :
    Function.Injective
      ((ContinuousLinearMap.snd ℝ E ℂ ∘L
          mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w))).toLinearMap ∘ₗ
        (F.verticalSpace (σ (b, w))).subtype) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ Subtype.ext ?_
  -- `ContinuousLinearMap.snd` is composed with a map into the tangent space of `B × ℂ`, which is
  -- `E × ℂ` only by definition, so `ContinuousLinearMap.comp_apply` does not rewrite it.
  change (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w)) u).2 = 0 at hu
  exact σ.eq_zero_of_snd_mfderiv_symm_eq_zero hσ (by simp) hq
    (F.isSubmersion_proj_comp_incl.contMDiff.mdifferentiableAt (by simp))
    ((mem_verticalSpace_iff F).1 u.property) hu

variable (F) in
/-- **A reading of the fibre coordinate is continuous on the target**: a map `R` on the total
space that agrees with `y ↦ (σ.symm y).2` on the target of `σ` is continuous on the image of that
target, since the inclusion of the smooth locus is an open embedding. -/
theorem continuousOn_image_target_of_forall_eq_snd_symm {R : X → ℂ}
    (hR : ∀ y ∈ σ.target, R (F.incl y) = (σ.symm y).2) :
    ContinuousOn R (F.incl '' σ.target) :=
  F.isOpenEmbedding_incl.isInducing.continuousOn_image_iff.2 <|
    (continuous_snd.comp_continuousOn σ.symm.contMDiffOn.continuousOn).congr hR

/-- **Isothermal charts of the fibre structures read in a chart, over converging base points.**
Let `σ` be a partial diffeomorphism from `B × ℂ` to the smooth locus over the base, `(b₀, w₀)` a
point of its source, `s` a neighbourhood of `w₀`, and `bs m → b₀` along a nontrivial filter.
Then there are an open neighbourhood `V ⊆ s` of `w₀` and partial homeomorphisms `e`, `es m` of
`ℂ` such that `e`, and eventually each `es m`, has source `V`, is `C¹` there with invertible
derivatives, and has derivatives that carry the fibre structure read in `σ` over `b₀` (resp. over
`bs m`) to multiplication by `i`; `es m → e` and `d(es m) → de` uniformly on `V`; and there
is an open neighbourhood `T` of `e w₀` inside the target of `e`, and eventually inside that of
each `es m`, on which `e⁻¹`, and eventually each `(es m)⁻¹`, is `C¹`, and on which
`(es m)⁻¹ → e⁻¹` and `d(es m)⁻¹ → de⁻¹` uniformly.

This is `TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn_of_mul_self_eq_neg_one`
applied to the fibre structures read in `σ`, with the base point read in the extended chart of
`B` at `b₀` (`NodalCurveFamily.contDiffOn_verticalStructureInChart_extChartAt_symm`). -/
theorem exists_isothermal_charts_verticalStructureInChart_tendstoUniformlyOn [I.Boundaryless]
    [IsManifold I ∞ B] (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1) {b₀ : B} {w₀ : ℂ}
    (hq₀ : (b₀, w₀) ∈ σ.source) {s : Set ℂ} (hs : s ∈ 𝓝 w₀) {ι : Type*} {l : Filter ι}
    [l.NeBot] {bs : ι → B} (hbs : Filter.Tendsto bs l (𝓝 b₀)) :
    ∃ V : Set ℂ, IsOpen V ∧ w₀ ∈ V ∧ V ⊆ s ∧
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (es : ι → OpenPartialHomeomorph ℂ ℂ),
        e.source = V ∧ ContDiffOn ℝ 1 e V ∧ (∀ z ∈ V, (fderiv ℝ e z).IsInvertible) ∧
        (∀ z ∈ V, ∀ v, fderiv ℝ e z (F.verticalStructureInChart σ b₀ z v) =
          Complex.I * fderiv ℝ e z v) ∧
        (∀ᶠ m in l, (es m).source = V ∧ ContDiffOn ℝ 1 (es m) V ∧
          (∀ z ∈ V, (fderiv ℝ (es m) z).IsInvertible) ∧
          ∀ z ∈ V, ∀ v, fderiv ℝ (es m) z (F.verticalStructureInChart σ (bs m) z v) =
            Complex.I * fderiv ℝ (es m) z v) ∧
        TendstoUniformlyOn (fun m ↦ ⇑(es m)) e l V ∧
        TendstoUniformlyOn (fun m ↦ fderiv ℝ (es m)) (fderiv ℝ e) l V ∧
        ∃ T : Set ℂ, IsOpen T ∧ e w₀ ∈ T ∧ T ⊆ e.target ∧ ContDiffOn ℝ 1 e.symm T ∧
          (∀ᶠ m in l, T ⊆ (es m).target ∧ ContDiffOn ℝ 1 (es m).symm T) ∧
          TendstoUniformlyOn (fun m ↦ ⇑(es m).symm) e.symm l T ∧
          TendstoUniformlyOn (fun m ↦ fderiv ℝ (es m).symm) (fderiv ℝ e.symm) l T := by
  set φ := extChartAt I b₀
  -- The set on which the field read through the chart of the base is smooth and squares to `-1`
  -- is a neighbourhood of `(φ b₀, w₀)`.
  set U := {p : E × ℂ | p.1 ∈ φ.target ∧ (φ.symm p.1, p.2) ∈ σ.source}
  have hU : U ∈ 𝓝 (φ b₀, w₀) :=
    (isOpen_setOf_extChartAt_symm_prodMk_mem σ.open_source b₀).mem_nhds
      ⟨mem_extChartAt_target b₀, by rwa [extChartAt_to_inv]⟩
  have hj := (contDiffOn_verticalStructureInChart_extChartAt_symm hσ b₀).contDiffAt hU
  have hj2 : ∀ᶠ p in 𝓝 (φ b₀, w₀), F.verticalStructureInChart σ (φ.symm p.1) p.2 *
      F.verticalStructureInChart σ (φ.symm p.1) p.2 = -1 := by
    filter_upwards [hU] with p hp
    ext1 v
    exact verticalStructureInChart_apply_apply hσ hp.2 v
  have hφbs : Filter.Tendsto (φ ∘ bs) l (𝓝 (φ b₀)) := (continuousAt_extChartAt b₀).tendsto.comp hbs
  obtain ⟨V, hVo, hw₀V, hVs, e, es, heV, he1, heinv, heiso, hes, hrest⟩ :=
    TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn_of_mul_self_eq_neg_one
      (j := fun x w ↦ F.verticalStructureInChart σ (φ.symm x) w)
      (hj.of_le (by simp)) hj2 hs hφbs
  rw [extChartAt_to_inv] at heiso
  refine ⟨V, hVo, hw₀V, hVs, e, es, heV, he1, heinv, heiso, ?_, hrest⟩
  filter_upwards [hes, hbs.eventually (extChartAt_source_mem_nhds (I := I) b₀)] with m hm hmφ
  rw [Function.comp_apply, φ.left_inv hmφ] at hm
  exact hm

end InChart

/-- **Holomorphic coordinates along the fibres of a family of nodal curves.** For a base modelled
without boundary on a finite-dimensional space, around each point `y₀` of the smooth locus there
are an open set `U ∋ y₀` and a map `ψ` to `ℂ`, differentiable on `U`, which is injective on the
points of `U` in the fibre of `y₀`, and whose differential at each such point is, on the vertical
space, injective and complex linear from the vertical structure to multiplication by `i`. Along
that fibre `ψ` has a smooth inverse: a map `ρ` from `ℂ` to the smooth locus, smooth at `ψ y` with
`ρ (ψ y) = y` for each point `y` of `U` in the fibre of `y₀`.

The map is `e ∘ Prod.snd ∘ σ.symm` for a fibre chart `σ` (`exists_fibreChart`) and a smooth
isothermal chart `e` of the plane, with smooth inverse (Tau Ceti's
`TauCeti.Beltrami.exists_centered_smooth_isothermal_chart`), for the fibre structure read in `σ`
over the base point `b₀` of `y₀`, as in Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.exists_isothermal_chart` for a chart of a surface; and
`ρ w = σ (b₀, e.symm w)`. -/
theorem exists_fibreCoordinate [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ B]
    (F : NodalCurveFamily I B X Y) (y₀ : Y) :
    ∃ (U : Set Y) (ψ : Y → ℂ) (ρ : ℂ → Y), IsOpen U ∧ y₀ ∈ U ∧
      (∀ y ∈ U, MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ψ y) ∧
      InjOn ψ (U ∩ {y | F.proj (F.incl y) = F.proj (F.incl y₀)}) ∧
      ∀ y ∈ U, F.proj (F.incl y) = F.proj (F.incl y₀) →
        TauCeti.IsComplexLinear (F.verticalStructure y).toLinearMap
          (DistribSMul.toLinearMap ℝ ℂ Complex.I)
          ((mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ψ y).toLinearMap ∘ₗ (F.verticalSpace y).subtype) ∧
        Function.Injective
          ((mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ψ y).toLinearMap ∘ₗ (F.verticalSpace y).subtype) ∧
        ContMDiffAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) ∞ ρ (ψ y) ∧ ρ (ψ y) = y := by
  obtain ⟨V, D, σ, -, hb₀, hD, hs, hy₀, hσ⟩ := F.exists_fibreChart y₀
  set b₀ := F.proj (F.incl y₀)
  have hmem {w : ℂ} (hw : w ∈ D) : (b₀, w) ∈ σ.source := hs ▸ ⟨hb₀, hw⟩
  have hpre : (b₀, ·) ⁻¹' σ.source = D := by ext w; simp [hs, hb₀]
  set w₀ := (σ.symm y₀).2
  have hw₀ : w₀ ∈ D := (hs ▸ σ.map_target hy₀ : σ.symm y₀ ∈ V ×ˢ D).2
  have hJ := contDiffOn_verticalStructureInChart hσ b₀
  rw [hpre] at hJ
  obtain ⟨e, hwe, -, heD, he, hes, hlin⟩ := TauCeti.Beltrami.exists_centered_smooth_isothermal_chart
    hJ hD hw₀ fun w hw v ↦ verticalStructureInChart_apply_apply hσ (hmem hw) v
  set U := σ.target ∩ σ.symm ⁻¹' (univ ×ˢ e.source)
  -- The points of `U` in the fibre of `y₀` are the `σ (b₀, w)` with `w ∈ e.source`.
  have hU {y : Y} (hy : y ∈ U) (hyb : F.proj (F.incl y) = b₀) :
      ∃ w ∈ e.source, σ (b₀, w) = y := by
    have h1 : (σ.symm y).1 = b₀ := (σ.fst_symm_apply (f := F.proj ∘ F.incl) hσ hy.1).trans hyb
    refine ⟨(σ.symm y).2, hy.2.2, ?_⟩
    rw [← h1]
    exact σ.apply_symm_apply hy.1
  have hdiff {y : Y} (hy : y ∈ U) :
      MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Prod.snd ∘ σ.symm) y :=
    mdifferentiableAt_snd.comp y (σ.symm.mdifferentiableAt (by simp) hy.1)
  have he' {w : ℂ} (hw : w ∈ e.source) : DifferentiableAt ℝ e w :=
    (he.contDiffAt (e.open_source.mem_nhds hw)).differentiableAt (by simp)
  -- The differential of `e` is invertible, as `e` is a partial diffeomorphism of the plane.
  have hinv {w : ℂ} (hw : w ∈ e.source) : Function.Injective (fderiv ℝ e w) :=
    (e.isInvertible_fderiv_of_contDiffOn he hes (by simp) hw).injective
  -- The differential of `e ∘ Prod.snd ∘ σ.symm` at a point `σ (b₀, w)`.
  have hd {w : ℂ} (hw : w ∈ e.source) :
      mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (e ∘ Prod.snd ∘ σ.symm) (σ (b₀, w)) =
        fderiv ℝ e w ∘L ContinuousLinearMap.snd ℝ E ℂ ∘L
          mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b₀, w)) := by
    have hl : (Prod.snd ∘ σ.symm) (σ (b₀, w)) = w := by
      rw [Function.comp_apply, σ.symm_apply_apply (hmem (heD hw))]
    have hy : σ (b₀, w) ∈ σ.target := σ.map_source (hmem (heD hw))
    rw [mfderiv_comp_of_eq (he' hw).mdifferentiableAt
      (mdifferentiableAt_snd.comp _ (σ.symm.mdifferentiableAt (by simp) hy)) hl,
      mfderiv_comp _ mdifferentiableAt_snd (σ.symm.mdifferentiableAt (by simp) hy),
      mfderiv_snd, mfderiv_eq_fderiv', hl]
    -- `mfderiv_snd` gives the projection onto the second factor of the product of the tangent
    -- spaces of `B` and `ℂ`, which are `E` and `ℂ` by the definition of `TangentSpace`.
    rfl
  refine ⟨U, e ∘ Prod.snd ∘ σ.symm, fun w ↦ σ (b₀, e.symm w),
    σ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm (isOpen_univ.prod e.open_source),
    ⟨hy₀, mem_univ _, hwe⟩, fun y hy ↦ ?_, ?_, ?_⟩
  · exact (he' hy.2.2).mdifferentiableAt.comp y (hdiff hy)
  · rintro y ⟨hy, hyb⟩ y' ⟨hy', hyb'⟩ h
    obtain ⟨w, hw, rfl⟩ := hU hy hyb
    obtain ⟨w', hw', rfl⟩ := hU hy' hyb'
    simp only [Function.comp_apply, σ.symm_apply_apply (hmem (heD hw)),
      σ.symm_apply_apply (hmem (heD hw'))] at h
    rw [e.injOn hw hw' h]
  · intro y hy hyb
    obtain ⟨w, hw, rfl⟩ := hU hy hyb
    have hψ : (e ∘ Prod.snd ∘ σ.symm) (σ (b₀, w)) = e w := by
      simp only [Function.comp_apply, σ.symm_apply_apply (hmem (heD hw))]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hd hw, ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc]
      refine TauCeti.IsComplexLinear.comp (TauCeti.isComplexLinear_of_apply fun v ↦ ?_)
        (isComplexLinear_snd_mfderiv_symm hσ (hmem (heD hw)))
      simpa using hlin w hw v
    · rw [hd hw, ContinuousLinearMap.toLinearMap_comp]
      exact (hinv hw).comp (injective_snd_mfderiv_symm hσ (hmem (heD hw)))
    · -- `ρ` is `σ` after `w ↦ (b₀, e.symm w)`, smooth near `e w`.
      rw [hψ]
      have hes' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm (e w) :=
        (hes.contDiffAt (e.open_target.mem_nhds (e.map_source hw))).contMDiffAt
      have hσs : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞ σ (b₀, e.symm (e w)) := by
        rw [e.left_inv hw]
        exact σ.contMDiffOn.contMDiffAt (σ.open_source.mem_nhds (hmem (heD hw)))
      exact hσs.comp (e w) (contMDiffAt_const.prodMk hes')
    · rw [hψ]
      exact congrArg (fun w ↦ σ (b₀, w)) (e.left_inv hw)

section RelativeFormInChart

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') (M : Type*) [TopologicalSpace M] [ChartedSpace H' M]
  (F : NodalCurveFamily I B X Y)
  (σ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (B × ℂ) Y ∞)

/-- **A relative form read in a chart.** For a map `σ` from `B × ℂ` to the smooth locus, a point
`q` of `B × ℂ` and a point `y` of `M`, the real linear map `v ↦ η (σ q, y) (dσ (0, v))` from `ℂ`
to `T_y M`, for a relative form `η`; it is linear in `η`. It is meaningful when `σ` is a partial
diffeomorphism over the base and `q` is in its source
(`NodalCurveFamily.relativeFormInChart_apply`); it is `0` when `dσ (0, v)` is not vertical for
some `v`. -/
noncomputable def relativeFormInChart (q : B × ℂ) (y : M) :
    F.RelativeForms I' M →ₗ[ℝ] ℂ →ₗ[ℝ] TangentSpace I' y :=
  LinearMap.lcomp ℝ (TangentSpace I' y) (F.verticalDerivInChart σ q) ∘ₗ LinearMap.proj (σ q, y)

theorem relativeFormInChart_def (q : B × ℂ) (y : M) :
    F.relativeFormInChart I' M σ q y =
      LinearMap.lcomp ℝ (TangentSpace I' y) (F.verticalDerivInChart σ q) ∘ₗ
        LinearMap.proj (σ q, y) :=
  (rfl)

variable {I' M F σ}

/-- At a point `q` of the source of a partial diffeomorphism `σ` over the base, a relative form
read in `σ` sends `v` to the value of the form at `(σ q, y)` on the vertical vector `dσ (0, v)`. -/
theorem relativeFormInChart_apply (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {q : B × ℂ} (hq : q ∈ σ.source) (y : M) (η : F.RelativeForms I' M) (v : ℂ) :
    F.relativeFormInChart I' M σ q y η v = η (σ q, y) ⟨_, mfderiv_mem_verticalSpace hσ hq v⟩ := by
  simp only [relativeFormInChart_def, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.proj_apply, LinearMap.lcomp_apply, verticalDerivInChart_apply hσ hq]

/-- **A smooth relative form read in a chart is jointly smooth.** Along a partial diffeomorphism
`σ` over the base, a smooth relative form read in `σ` at `(q, y)` and followed by the
trivialization of `TM` at `y₀` is a smooth map into `ℂ →L[ℝ] E'`, jointly in `(q, y)`, on the
product of the source of `σ` and the chart source at `y₀`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart [IsManifold I ∞ B]
    [IsManifold I' ∞ M] (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {η : F.RelativeForms I' M} (hη : η ∈ F.smoothRelativeForms I' M) (y₀ : M) :
    ContMDiffOn ((I.prod 𝓘(ℝ, ℂ)).prod I') 𝓘(ℝ, ℂ →L[ℝ] E') ∞
      (fun p : (B × ℂ) × M ↦
        (trivializationAt E' (TangentSpace I') y₀).continuousLinearMapAt ℝ p.2 ∘L
          LinearMap.toContinuousLinearMap (F.relativeFormInChart I' M σ p.1 p.2 η))
      (σ.source ×ˢ (chartAt H' y₀).source) := by
  rintro ⟨q₁, y₁⟩ ⟨hq₁, hy₁⟩
  obtain ⟨A, hA⟩ := mem_smoothRelativeForms_iff.mp hη (σ q₁, y₁)
  have hσq : ContMDiffAt ((I.prod 𝓘(ℝ, ℂ)).prod I') (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun p : (B × ℂ) × M ↦ σ p.1) (q₁, y₁) :=
    (σ.contMDiffAt hq₁).comp _ contMDiffAt_fst
  -- The differential of `σ` along the slices, in the tangent coordinates at `σ q₁`.
  have hD := ContMDiffAt.mfderiv_right (f := fun b w ↦ σ (b, w)) (m := ∞)
    (σ.contMDiffAt hq₁) (by simp)
  -- `A` in the trivializations at `σ q₁` and at `y₀`.
  have hAc := (A.contMDiffOn_inCoordinates (σ q₁) y₀).contMDiffAt
    (prod_mem_nhds (chart_source_mem_nhds _ _) ((chartAt H' y₀).open_source.mem_nhds hy₁))
  refine (((hAc.comp (q₁, y₁) (hσq.prodMk contMDiffAt_snd)).clm_comp
    (hD.comp (q₁, y₁) contMDiffAt_fst)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hc : ContinuousAt (fun p : (B × ℂ) × M ↦ (σ p.1, p.2)) (q₁, y₁) :=
    hσq.continuousAt.prodMk continuousAt_snd
  filter_upwards [continuousAt_fst.preimage_mem_nhds (σ.open_source.mem_nhds hq₁),
    hσq.continuousAt.preimage_mem_nhds (chart_source_mem_nhds (ModelProd H ℂ) (σ q₁)),
    hc.preimage_mem_nhds hA] with ⟨q, y⟩ hq hqc hqA
  have hslice (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) (fun w ↦ σ (q.1, w)) q.2 v =
      mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q (0, v) :=
    ((σ.mdifferentiableAt (by simp) hq).mfderiv_apply_inr_eq_of_eventuallyEq .rfl v).symm
  ext v
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
    LinearMap.coe_toContinuousLinearMap']
  rw [relativeFormInChart_apply hσ hq, hqA,
    TauCeti.DomainDependentHomSection.tangentHom_apply]
  refine congrArg _ (congrArg (A (σ q, y)) ?_)
  -- The right side applies `1` and composites of linear maps between tangent spaces, which are
  -- `E × ℂ` and `ℂ` only by definition, so it is unfolded by `exact` rather than rewritten.
  exact ((Trivialization.symmL_continuousLinearMapAt _ (by simpa using hqc) _).trans
    (hslice v)).symm

/-- **A smooth relative form read in a chart and in a chart of the target.** The map of
`NodalCurveFamily.contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart` with the point of
`M` given by its coordinate `x` in the extended chart at `y₀`, `y = (extChartAt I' y₀).symm x`:
it is smooth jointly in `q` and in `x`, on the product of the source of `σ` and the target of the
extended chart. These are the tangent coordinates of `TauCeti.Floer.almostComplexInChartAt`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart_extChartAt_symm
    [IsManifold I ∞ B] [IsManifold I' ∞ M] (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {η : F.RelativeForms I' M} (hη : η ∈ F.smoothRelativeForms I' M) (y₀ : M) :
    ContMDiffOn ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, E')) 𝓘(ℝ, ℂ →L[ℝ] E') ∞
      (fun p : (B × ℂ) × E' ↦
        (trivializationAt E' (TangentSpace I') y₀).continuousLinearMapAt ℝ
            ((extChartAt I' y₀).symm p.2) ∘L
          LinearMap.toContinuousLinearMap
            (F.relativeFormInChart I' M σ p.1 ((extChartAt I' y₀).symm p.2) η))
      (σ.source ×ˢ (extChartAt I' y₀).target) :=
  (contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart hσ hη y₀).comp
    (contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm y₀).comp contMDiffOn_snd
      fun _ (hp : _ ∈ σ.source ×ˢ (extChartAt I' y₀).target) ↦ hp.2))
    fun _ hp ↦ ⟨hp.1, by simpa using (extChartAt I' y₀).map_target hp.2⟩

/-- **A linear family of smooth relative forms read in a chart is jointly smooth.** For a linear
map `L` from a finite-dimensional space `V` to the relative forms whose values are smooth, such as
the perturbation of a thickening datum, the reading in a partial diffeomorphism `σ` over the base
of `L e` at `(q, y)`, followed by the trivialization of `TM` at `y₀`, is smooth jointly in
`(q, e, y)`, on the source of `σ` times `V` times the chart source at `y₀`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart_linearMap
    [IsManifold I ∞ B] [IsManifold I' ∞ M] (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : V →ₗ[ℝ] F.RelativeForms I' M} (hL : ∀ e, L e ∈ F.smoothRelativeForms I' M) (y₀ : M) :
    ContMDiffOn ((I.prod 𝓘(ℝ, ℂ)).prod (𝓘(ℝ, V).prod I')) 𝓘(ℝ, ℂ →L[ℝ] E') ∞
      (fun p : (B × ℂ) × V × M ↦
        (trivializationAt E' (TangentSpace I') y₀).continuousLinearMapAt ℝ p.2.2 ∘L
          LinearMap.toContinuousLinearMap (F.relativeFormInChart I' M σ p.1 p.2.2 (L p.2.1)))
      (σ.source ×ˢ univ ×ˢ (chartAt H' y₀).source) := by
  let b := Module.finBasis ℝ V
  -- In a basis of `V`, the reading is a sum of smooth readings with smooth coefficients.
  have key : ∀ p : (B × ℂ) × V × M,
      (trivializationAt E' (TangentSpace I') y₀).continuousLinearMapAt ℝ p.2.2 ∘L
          LinearMap.toContinuousLinearMap (F.relativeFormInChart I' M σ p.1 p.2.2 (L p.2.1)) =
        ∑ i, b.repr p.2.1 i •
          ((trivializationAt E' (TangentSpace I') y₀).continuousLinearMapAt ℝ p.2.2 ∘L
            LinearMap.toContinuousLinearMap
              (F.relativeFormInChart I' M σ p.1 p.2.2 (L (b i)))) := by
    intro p
    conv_lhs => rw [← b.sum_repr p.2.1]
    simp only [map_sum, map_smul, ContinuousLinearMap.comp_finsetSum,
      ContinuousLinearMap.comp_smul]
  refine (contMDiffOn_finsetSum fun i _ ↦ ?_).congr fun p _ ↦ key p
  have h1 : ContMDiffOn ((I.prod 𝓘(ℝ, ℂ)).prod (𝓘(ℝ, V).prod I')) 𝓘(ℝ, ℝ) ∞
      (fun p : (B × ℂ) × V × M ↦ b.repr p.2.1 i)
      (σ.source ×ˢ univ ×ˢ (chartAt H' y₀).source) :=
    ((LinearMap.toContinuousLinearMap (b.coord i)).contMDiff.comp
      contMDiff_snd.fst).contMDiffOn.congr fun p _ ↦ by simp
  have h2 := (contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart hσ (hL (b i)) y₀).comp
      (contMDiff_fst.prodMk contMDiff_snd.snd :
        ContMDiff ((I.prod 𝓘(ℝ, ℂ)).prod (𝓘(ℝ, V).prod I')) ((I.prod 𝓘(ℝ, ℂ)).prod I') ∞
          fun p : (B × ℂ) × V × M ↦ (p.1, p.2.2)).contMDiffOn
      fun (p : (B × ℂ) × V × M) (hp : p ∈ σ.source ×ˢ univ ×ˢ (chartAt H' y₀).source) ↦
        (⟨hp.1, hp.2.2⟩ : (p.1, p.2.2) ∈ σ.source ×ˢ (chartAt H' y₀).source)
  exact h1.smul h2

end RelativeFormInChart

section RelativeFormOfChart

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') (M : Type*) [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] (F : NodalCurveFamily I B X Y)
  (σ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (B × ℂ) Y ∞)

/-- **A relative form given in a chart.** For a map `σ` from `B × ℂ` to the smooth locus, a point
`m₀` of `M` and a family `S q x : ℂ →L[ℝ] E'`, the relative form which at `(y, x)`, with `y` in
the target of `σ` and `x` in the base set of the trivialization of `TM` at `m₀`, sends a vertical
vector `v` to the inverse of that trivialization at `x` applied to `S (σ⁻¹ y) x` of the `ℂ`
component of `dσ⁻¹ v`, and which is `0` at the other points. Along a partial diffeomorphism over
the base, its reading in `σ` is `S` (after the trivialization:
`NodalCurveFamily.continuousLinearMapAt_comp_relativeFormInChart_relativeFormOfChart`). -/
noncomputable def relativeFormOfChart (m₀ : M) (S : B × ℂ → M → ℂ →L[ℝ] E') :
    F.RelativeForms I' M := fun q : Y × M ↦
  haveI := Classical.dec
  if q ∈ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet then
    ((trivializationAt E' (TangentSpace I') m₀).symmL ℝ q.2 ∘L S (σ.symm q.1) q.2 ∘L
        ContinuousLinearMap.snd ℝ E ℂ ∘L
          mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm q.1).toLinearMap ∘ₗ
      (F.verticalSpace q.1).subtype
  else 0

theorem relativeFormOfChart_def (m₀ : M) (S : B × ℂ → M → ℂ →L[ℝ] E') :
    F.relativeFormOfChart I' M σ m₀ S = fun q : Y × M ↦
      haveI := Classical.dec
      if q ∈ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet then
        ((trivializationAt E' (TangentSpace I') m₀).symmL ℝ q.2 ∘L S (σ.symm q.1) q.2 ∘L
            ContinuousLinearMap.snd ℝ E ℂ ∘L
              mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm q.1).toLinearMap ∘ₗ
          (F.verticalSpace q.1).subtype
      else 0 :=
  (rfl)

variable {I' M F σ}

/-- At a point `(y, x)` with `y` in the target of `σ` and `x` in the base set of the
trivialization of `TM` at `m₀`, the relative form given in `σ` by `S` sends a vertical vector `v`
to the inverse of that trivialization applied to `S (σ⁻¹ y) x` of the `ℂ` component of
`dσ⁻¹ v`. -/
theorem relativeFormOfChart_apply {m₀ : M} {S : B × ℂ → M → ℂ →L[ℝ] E'} {q : Y × M}
    (hq : q ∈ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet)
    (v : F.verticalSpace q.1) :
    F.relativeFormOfChart I' M σ m₀ S q v =
      (trivializationAt E' (TangentSpace I') m₀).symmL ℝ q.2
        (S (σ.symm q.1) q.2 (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm q.1 v).2) := by
  simp only [relativeFormOfChart_def, hq, ↓reduceIte]
  -- Both sides are the same composite of linear maps applied to `v`.
  rfl

/-- Off the target of `σ` times the base set of the trivialization of `TM` at `m₀`, the relative
form given in `σ` by `S` is `0`. -/
theorem relativeFormOfChart_of_notMem {m₀ : M} {S : B × ℂ → M → ℂ →L[ℝ] E'} {q : Y × M}
    (hq : q ∉ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet) :
    F.relativeFormOfChart I' M σ m₀ S q = 0 := by
  simp only [relativeFormOfChart_def, hq, ↓reduceIte]

/-- **A relative form given in a chart reads back as its formula.** Along a partial
diffeomorphism `σ` over the base, at `q` in the source of `σ` and `x` in the base set of the
trivialization of `TM` at `m₀`, the reading in `σ` of the relative form given by `S`, followed
by that trivialization, is `S q x`. -/
theorem continuousLinearMapAt_comp_relativeFormInChart_relativeFormOfChart
    (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1) {m₀ : M}
    {S : B × ℂ → M → ℂ →L[ℝ] E'} {q : B × ℂ} (hq : q ∈ σ.source) {x : M}
    (hx : x ∈ (trivializationAt E' (TangentSpace I') m₀).baseSet) :
    (trivializationAt E' (TangentSpace I') m₀).continuousLinearMapAt ℝ x ∘L
        LinearMap.toContinuousLinearMap
          (F.relativeFormInChart I' M σ q x (F.relativeFormOfChart I' M σ m₀ S)) = S q x := by
  ext v
  rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    relativeFormInChart_apply hσ hq,
    relativeFormOfChart_apply (show (σ q, x) ∈ _ from ⟨σ.map_source hq, hx⟩)]
  -- The `ℂ` component of `dσ⁻¹ (dσ (0, v))` is `v`.
  have h1 := congrArg Prod.snd (σ.mfderiv_symm_apply_mfderiv_apply (by simp) hq (0, v))
  dsimp only at h1 ⊢
  rw [h1, ← PartialDiffeomorph.coe_toPartialEquiv_symm, σ.left_inv hq,
    Trivialization.continuousLinearMapAt_symmL _ hx]

variable (σ) in
/-- The family of linear maps `T_y Y → T_x M` on `Y × M` given by the formula of
`NodalCurveFamily.relativeFormOfChart` on all tangent vectors, with the `ℂ` component of
`dσ⁻¹` written as the differential of the fibre coordinate `Prod.snd ∘ σ⁻¹`. -/
private noncomputable def homOfChart (m₀ : M) (S : B × ℂ → M → ℂ →L[ℝ] E') (q : Y × M) :
    TangentSpace (I.prod 𝓘(ℝ, ℂ)) q.1 →L[ℝ] TangentSpace I' q.2 :=
  haveI := Classical.dec
  if q ∈ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet then
    (trivializationAt E' (TangentSpace I') m₀).symmL ℝ q.2 ∘L S (σ.symm q.1) q.2 ∘L
      mvfderiv (I.prod 𝓘(ℝ, ℂ)) (Prod.snd ∘ σ.symm) q.1
  else 0

omit [IsManifold (I.prod 𝓘(ℝ, ℂ)) ∞ Y] in
private theorem homOfChart_of_mem {m₀ : M} {S : B × ℂ → M → ℂ →L[ℝ] E'} {q : Y × M}
    (hq : q ∈ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet) :
    homOfChart σ m₀ S q = (trivializationAt E' (TangentSpace I') m₀).symmL ℝ q.2 ∘L
      S (σ.symm q.1) q.2 ∘L mvfderiv (I.prod 𝓘(ℝ, ℂ)) (Prod.snd ∘ σ.symm) q.1 :=
  ite_eq_left_of_eq_true _ _ (eq_true hq)

/-- On the target of `σ` times the base set of the trivialization of `TM` at `m₀`, where `S` is
smooth, the family `homOfChart` is a smooth section of `Hom(TY, TM)` near each point: in
tangent coordinates it is a coordinate change of `TM`, `S` along `σ⁻¹`, and the differential of
the fibre coordinate. -/
private theorem contMDiffAt_homOfChart {m₀ : M} {S : B × ℂ → M → ℂ →L[ℝ] E'}
    (hS : ContMDiffOn ((I.prod 𝓘(ℝ, ℂ)).prod I') 𝓘(ℝ, ℂ →L[ℝ] E') ∞ (Function.uncurry S)
      (σ.source ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet))
    {q₁ : Y × M} (hq₁ : q₁ ∈ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet) :
    ContMDiffAt ((I.prod 𝓘(ℝ, ℂ)).prod I')
      ((I.prod 𝓘(ℝ, ℂ)).prod I' |>.prod 𝓘(ℝ, E × ℂ →L[ℝ] E')) ∞
      (fun q : Y × M ↦ TotalSpace.mk' (E × ℂ →L[ℝ] E')
        (E := fun q : Y × M ↦ TauCeti.horizontalTangentBundle I' M (I.prod 𝓘(ℝ, ℂ)) Y q →L[ℝ]
          TauCeti.verticalTangentBundle I' M (I.prod 𝓘(ℝ, ℂ)) Y q) q (homOfChart σ m₀ S q))
      q₁ := by
  obtain ⟨y₁, x₁⟩ := q₁
  set e := trivializationAt E' (TangentSpace I') m₀
  set e₁ := trivializationAt E' (TangentSpace I') x₁
  refine (Bundle.Pullback.contMDiffAt_hom_section_iff_inCoordinates (n := ∞)
    (ContMDiffMap.fst : C^∞⟮(I.prod 𝓘(ℝ, ℂ)).prod I', Y × M; I.prod 𝓘(ℝ, ℂ), Y⟯)
    (ContMDiffMap.snd : C^∞⟮(I.prod 𝓘(ℝ, ℂ)).prod I', Y × M; I', M⟯)
    (fun q ↦ homOfChart σ m₀ S q)).2 ?_
  -- The coordinate change of `TM` from `e` to `e₁`, `S` along `σ⁻¹`, and the differential of the
  -- fibre coordinate in the tangent coordinates at `y₁` are smooth.
  have h1 : ContMDiffAt ((I.prod 𝓘(ℝ, ℂ)).prod I') 𝓘(ℝ, E' →L[ℝ] E') ∞
      (fun q : Y × M ↦ (e.coordChangeL ℝ e₁ q.2 : E' →L[ℝ] E')) (y₁, x₁) :=
    ((contMDiffOn_coordChangeL (IB := I') (n := ∞) e e₁).contMDiffAt
      ((e.open_baseSet.inter e₁.open_baseSet).mem_nhds
        ⟨hq₁.2, mem_baseSet_trivializationAt _ _ _⟩)).comp _ contMDiffAt_snd
  have hσs : ContMDiffAt ((I.prod 𝓘(ℝ, ℂ)).prod I') (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun q : Y × M ↦ σ.symm q.1) (y₁, x₁) :=
    (σ.symm.contMDiffAt (by simpa using hq₁.1)).comp _ contMDiffAt_fst
  have h2 : ContMDiffAt ((I.prod 𝓘(ℝ, ℂ)).prod I') 𝓘(ℝ, ℂ →L[ℝ] E') ∞
      (fun q : Y × M ↦ S (σ.symm q.1) q.2) (y₁, x₁) :=
    (hS.contMDiffAt ((σ.open_source.prod e.open_baseSet).mem_nhds
      ⟨σ.map_target hq₁.1, hq₁.2⟩)).comp (y₁, x₁) (hσs.prodMk contMDiffAt_snd)
  have hφ : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (Prod.snd ∘ σ.symm) y₁ :=
    contMDiffAt_snd.comp _ (σ.symm.contMDiffAt (by simpa using hq₁.1))
  have h3 := (hφ.mfderiv_const (m := ∞) (by simp)).comp (y₁, x₁)
    (contMDiffAt_fst (I := I.prod 𝓘(ℝ, ℂ)) (J := I') (p := (y₁, x₁)))
  refine ((h1.clm_comp h2).clm_comp h3).congr_of_eventuallyEq ?_
  filter_upwards [(σ.open_target.prod e.open_baseSet).mem_nhds hq₁,
    continuousAt_snd.preimage_mem_nhds (chart_source_mem_nhds H' x₁)]
    with q hq hqc
  have hq₂ : q.2 ∈ e₁.baseSet := by rw [TangentBundle.trivializationAt_baseSet]; exact hqc
  have hcc (w : E') :
      e.coordChangeL ℝ e₁ q.2 w = e₁.continuousLinearMapAt ℝ q.2 (e.symmL ℝ q.2 w) := by
    rw [← Trivialization.symmL_coordChangeL ℝ e₁ e ⟨hq.2, hq₂⟩ w,
      Trivialization.continuousLinearMapAt_symmL _ hq₂]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.inCoordinates, inTangentCoordinates, Function.comp_apply,
    ContinuousLinearMap.comp_apply, homOfChart_of_mem hq, ContinuousLinearEquiv.coe_coe, hcc,
    TangentBundle.continuousLinearMapAt_model_space, ContinuousLinearMap.one_def, id]
  rw [mvfderiv_eq_mfderiv]
  -- The two sides now differ only by the identity of `ℂ` composed on the left and by the
  -- coercions of `ContMDiffMap.fst` and `ContMDiffMap.snd`. The maps go into tangent spaces of
  -- `ℂ`, a synonym of `ℂ`, so `ContinuousLinearMap.id_comp` and `comp_apply` do not rewrite them.
  rfl

/-- **A relative form given in a chart is smooth.** Let `σ` be a partial diffeomorphism from
`B × ℂ` to the smooth locus, `m₀` a point of `M`, and `S` a family of maps `ℂ →L[ℝ] E'` that is
smooth on the source of `σ` times the base set of the trivialization of `TM` at `m₀`. If, on the
target of `σ` times that base set, `S (σ⁻¹ y) x` vanishes off a closed set `K` of `Y × M`
contained in that product, then the relative form given in `σ` by `S` is smooth. It is the
restriction of a single smooth section of `Hom(TY, TM)` over all of `Y × M`, given by the same
formula on all tangent vectors: near a point of `K` the formula is smooth, and off `K` it is
`0`. -/
theorem relativeFormOfChart_mem_smoothRelativeForms {m₀ : M} {S : B × ℂ → M → ℂ →L[ℝ] E'}
    (hS : ContMDiffOn ((I.prod 𝓘(ℝ, ℂ)).prod I') 𝓘(ℝ, ℂ →L[ℝ] E') ∞ (Function.uncurry S)
      (σ.source ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet))
    {K : Set (Y × M)} (hK : IsClosed K)
    (hKs : K ⊆ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet)
    (hS0 : ∀ y ∈ σ.target, ∀ x ∈ (trivializationAt E' (TangentSpace I') m₀).baseSet,
      (y, x) ∉ K → S (σ.symm y) x = 0) :
    F.relativeFormOfChart I' M σ m₀ S ∈ F.smoothRelativeForms I' M := by
  have hT : ContMDiff ((I.prod 𝓘(ℝ, ℂ)).prod I')
      ((I.prod 𝓘(ℝ, ℂ)).prod I' |>.prod 𝓘(ℝ, E × ℂ →L[ℝ] E')) ∞
      (fun q : Y × M ↦ TotalSpace.mk' (E × ℂ →L[ℝ] E')
        (E := fun q : Y × M ↦ TauCeti.horizontalTangentBundle I' M (I.prod 𝓘(ℝ, ℂ)) Y q →L[ℝ]
          TauCeti.verticalTangentBundle I' M (I.prod 𝓘(ℝ, ℂ)) Y q) q
        (homOfChart σ m₀ S q)) := by
    intro q₁
    by_cases hq₁ : q₁ ∈ K
    · exact contMDiffAt_homOfChart hS (hKs hq₁)
    -- Off `K` the family is `0`, the value of the zero section.
    refine ((0 : TauCeti.DomainDependentHomSection I' M (I.prod 𝓘(ℝ, ℂ)) Y ⊤).contMDiff
      q₁).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hq₁] with q hq
    have h0 : homOfChart (I' := I') σ m₀ S q = 0 := by
      by_cases hqU : q ∈ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet
      · rw [homOfChart_of_mem hqU, hS0 _ hqU.1 _ hqU.2 hq, ContinuousLinearMap.zero_comp,
          ContinuousLinearMap.comp_zero]
      · rw [homOfChart, ite_eq_right_of_eq_false _ _ (eq_false hqU)]
    rw [ContMDiffSection.coe_zero, Pi.zero_apply, h0]
    -- The zero maps of the tangent spaces and of the fibres of the pulled-back bundles, which
    -- are the tangent spaces by definition, are the same.
    rfl
  convert F.restrict_mem_smoothRelativeForms I' M ⟨fun q ↦ homOfChart σ m₀ S q, hT⟩ using 1
  funext q
  ext v
  rw [LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
    TauCeti.DomainDependentHomSection.tangentHom_apply]
  -- The fibre maps of the section built from `homOfChart` are those of `homOfChart`.
  change F.relativeFormOfChart I' M σ m₀ S q v =
    homOfChart σ m₀ S q (v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) q.1)
  by_cases hq : q ∈ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet
  · rw [relativeFormOfChart_apply hq, homOfChart_of_mem hq,
      (σ.symm.mdifferentiableAt (by simp) hq.1).mvfderiv_snd_comp]
    -- Both sides are the same composite of linear maps applied to `v`.
    rfl
  · rw [relativeFormOfChart_of_notMem hq, homOfChart, ite_eq_right_of_eq_false _ _ (eq_false hq)]
    rfl

/-- **A relative form given in a chart vanishes near the sets that its support misses.** Let the
total space be Hausdorff. If, on the target of `σ` times the base set of the trivialization of
`TM` at `m₀`, `S (σ⁻¹ y) x` vanishes for `y` off a compact set `K` of the smooth locus, then the
relative form given in `σ` by `S` vanishes near every set `T` of the total space that misses the
image of `K`. -/
theorem relativeFormOfChart_mem_relativeFormsVanishingNear [T2Space X] {m₀ : M}
    {S : B × ℂ → M → ℂ →L[ℝ] E'} {K : Set Y} (hK : IsCompact K)
    (hS0 : ∀ y ∈ σ.target, ∀ x ∈ (trivializationAt E' (TangentSpace I') m₀).baseSet, y ∉ K →
      S (σ.symm y) x = 0)
    {T : Set X} (hT : Disjoint (F.incl '' K) T) :
    F.relativeFormOfChart I' M σ m₀ S ∈ F.relativeFormsVanishingNear I' M T := by
  rw [mem_relativeFormsVanishingNear_iff]
  refine Filter.mem_of_superset ((hK.image F.isOpenEmbedding_incl.continuous).isClosed
    |>.isOpen_compl.mem_nhdsSet.2 fun x hxT hxK ↦ disjoint_left.1 hT hxK hxT) ?_
  rintro x hx q rfl
  by_cases hq : q ∈ σ.target ×ˢ (trivializationAt E' (TangentSpace I') m₀).baseSet
  · ext v
    rw [relativeFormOfChart_apply hq, hS0 _ hq.1 _ hq.2 fun hK ↦ hx ⟨q.1, hK, rfl⟩]
    simp
  · exact relativeFormOfChart_of_notMem hq

end RelativeFormOfChart

end NodalCurveFamily

end SymplecticGeometry

end
