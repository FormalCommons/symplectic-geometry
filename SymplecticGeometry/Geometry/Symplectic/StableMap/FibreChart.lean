/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.Submersion.FiberChart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Complex.Beltrami.Isothermal

/-!
# Fibre charts of a family of nodal curves

Off the nodes, the projection of a family of nodal curves `F : NodalCurveFamily I B X Y` is a
submersion from the smooth locus `Y`, of dimension `dim B + 2`, to the base `B`
(`NodalCurveFamily.isSubmersion_proj_comp_incl`). Near any point `y₀` of `Y` the local normal
form of a submersion therefore gives a fibre chart
(`SymplecticGeometry.NodalCurveFamily.exists_fibreChart`): a partial diffeomorphism `σ` from a
box `V ×ˢ D` of `B × ℂ` onto an open neighbourhood of `y₀` in `Y`, over the base. It is a
diffeomorphism onto its image, with smooth inverse, which a smooth open embedding over the base
need not be. With such a `σ`, `PartialDiffeomorph.fiberTransport σ b` moves the part of a fibre
in the image of `σ` to the fibre over `b`, smoothly in `b`; its lemmas are in
`SymplecticGeometry/Geometry/Manifold/Submersion/FiberChart.lean`, for the map
`F.proj ∘ F.incl`.

The complement of `E` in `E × ℂ` that a submersion comes with is isomorphic to `ℂ`, by Tau Ceti's
`TauCeti.nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv`, so the fibre coordinate
of the chart can be taken in `ℂ`.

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
`dσ_(b, w) ∘ inr` of `w ↦ σ (b, w)` is smooth in `(b, w)` by Mathlib's
`ContMDiffAt.mfderiv`, applied to this family of maps on `ℂ` with `(b, w)` as parameter, so
that only the tangent coordinates of `Y` enter; its composite with `J` is smooth by
`ContMDiffAt.inTangentCoordinates_comp`, and the composite with the differential of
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
isothermal chart of the plane for that field over one point of the base, from Tau Ceti's
`TauCeti.Beltrami.exists_isothermal_chart_finite_order`, gives holomorphic coordinates along that
fibre (`NodalCurveFamily.exists_fibreCoordinate`): a map to `ℂ`, differentiable near the point,
injective on the fibre there, whose differential on the vertical spaces of the fibre is injective
and complex linear for multiplication by `i`. The construction is adapted from Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.exists_isothermal_chart`, which composes a chart of a
surface with an isothermal chart for the structure read in it and gets complex linearity by the
chain rule. Here the chart is a fibre chart from `B × ℂ` instead, the isothermal chart is taken
for the field over a single point of the base, and only vertical vectors are considered.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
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
  have h := (F.isSubmersion_proj_comp_incl.isSubmersionAt y₀).isSubmersionAtOfComplement_complement
  obtain ⟨e⟩ := TauCeti.nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv h.equiv.symm
    (ContinuousLinearEquiv.refl ℝ (E × ℂ))
  exact (h.trans_F e).exists_fiberChart

section InChart

variable (F : NodalCurveFamily I B X Y)
  (σ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (B × ℂ) Y ∞)

/-- **The fibre structures read in a chart.** For a map `σ` from `B × ℂ` to the smooth locus and
a point `(b, w)`, the endomorphism of `ℂ` obtained by pulling `F.verticalStructure (σ (b, w))`
back along `v ↦ dσ (0, v)` and reading the result in the `ℂ` factor through `dσ⁻¹`. It is
meaningful when `σ` is a partial diffeomorphism over the base and `(b, w)` is in its source
(`NodalCurveFamily.mfderiv_verticalStructureInChart`); it is `0` when `dσ (0, v)` is not
vertical for some `v`. -/
noncomputable def verticalStructureInChart (b : B) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  haveI := Classical.dec
  if h : ∀ v : ℂ, mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ (b, w) (0, v) ∈
      F.verticalSpace (σ (b, w)) then
    LinearMap.toContinuousLinearMap
      ((ContinuousLinearMap.snd ℝ E ℂ ∘L
          mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w))).toLinearMap ∘ₗ
        (F.verticalSpace (σ (b, w))).subtype ∘ₗ (F.verticalStructure (σ (b, w))).toLinearMap ∘ₗ
        LinearMap.codRestrict _
          ((mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ (b, w)).toLinearMap ∘ₗ
            LinearMap.inr ℝ E ℂ) h)
  else 0

theorem verticalStructureInChart_def (b : B) (w : ℂ) :
    F.verticalStructureInChart σ b w =
      haveI := Classical.dec
      if h : ∀ v : ℂ, mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ (b, w) (0, v) ∈
          F.verticalSpace (σ (b, w)) then
        LinearMap.toContinuousLinearMap
          ((ContinuousLinearMap.snd ℝ E ℂ ∘L
              mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w))).toLinearMap ∘ₗ
            (F.verticalSpace (σ (b, w))).subtype ∘ₗ
              (F.verticalStructure (σ (b, w))).toLinearMap ∘ₗ
            LinearMap.codRestrict _
              ((mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ (b, w)).toLinearMap ∘ₗ
                LinearMap.inr ℝ E ℂ) h)
      else 0 :=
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

/-- At a point of the source of a partial diffeomorphism `σ` over the base, the fibre structure
read in `σ` is the vertical structure at `σ (b, w)`, applied to `dσ (0, v)` and read back
through `dσ⁻¹` in the `ℂ` factor. -/
theorem verticalStructureInChart_apply (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {b : B} {w : ℂ} (hq : (b, w) ∈ σ.source) (v : ℂ) :
    F.verticalStructureInChart σ b w v =
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w))
        (F.verticalStructure (σ (b, w)) ⟨_, mfderiv_mem_verticalSpace hσ hq v⟩)).2 := by
  rw [verticalStructureInChart_def, dite_eq_left fun v ↦ mfderiv_mem_verticalSpace hσ hq v]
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
  have hA := ContMDiffAt.mfderiv (fun (q : B × ℂ) (w : ℂ) ↦ σ (q.1, w)) Prod.snd
    (hσ₀.comp (q₀, q₀.2) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)) contMDiffAt_snd
    (m := ∞) (n := ∞) (by simp)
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
      mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ (b, w) ∘L ContinuousLinearMap.inr ℝ E ℂ := by
    have hg : ContMDiff 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) ∞ fun w : ℂ ↦ (b, w) :=
      contMDiff_const.prodMk contMDiff_id
    refine (mfderiv_comp w (σ.mdifferentiableAt (by simp) h1)
      (hg.mdifferentiableAt (by simp))).trans ?_
    rw [mfderiv_prod_right]
    -- The tangent spaces of `B` and `ℂ` are `E` and `ℂ` by definition.
    rfl
  have e2 : mvfderiv (I.prod 𝓘(ℝ, ℂ)) (Prod.snd ∘ σ.symm) (σ (b, w)) =
      ContinuousLinearMap.snd ℝ E ℂ ∘L
        mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b, w)) := by
    rw [mvfderiv_comp _ mdifferentiableAt_snd (σ.symm.mdifferentiableAt (by simp) hy)]
    ext u
    rw [ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply, TauCeti.mfderiv_snd_apply]
    -- The right side is `ContinuousLinearMap.snd` composed with the same map, whose domain is the
    -- tangent space of `B × ℂ` only by definition, so `ContinuousLinearMap.comp_apply` does not
    -- rewrite it.
    rfl
  dsimp only
  rw [e1, e2]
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
    Subtype.ext <| σ.mfderiv_mk_zero_snd_mfderiv_symm hσ (by simp) hq
      (F.isSubmersion_proj_comp_incl.contMDiff.mdifferentiableAt (by simp))
      ((mem_verticalSpace_iff F).1 u.property)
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

end InChart

/-- **Holomorphic coordinates along the fibres of a family of nodal curves.** For a base modelled
without boundary on a finite-dimensional space, around each point `y₀` of the smooth locus there
are an open set `U ∋ y₀` and a map `ψ` to `ℂ`, differentiable on `U`, which is injective on the
points of `U` in the fibre of `y₀`, and whose differential at each such point is, on the vertical
space, injective and complex linear from the vertical structure to multiplication by `i`.

The map is `e ∘ Prod.snd ∘ σ.symm` for a fibre chart `σ` (`exists_fibreChart`) and an isothermal
chart `e` of the plane (Tau Ceti's `TauCeti.Beltrami.exists_isothermal_chart_finite_order`) for
the fibre structure read in `σ` over the base point of `y₀`, as in Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.exists_isothermal_chart` for a chart of a surface. -/
theorem exists_fibreCoordinate [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ B]
    (F : NodalCurveFamily I B X Y) (y₀ : Y) :
    ∃ (U : Set Y) (ψ : Y → ℂ), IsOpen U ∧ y₀ ∈ U ∧
      (∀ y ∈ U, MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ψ y) ∧
      InjOn ψ (U ∩ {y | F.proj (F.incl y) = F.proj (F.incl y₀)}) ∧
      ∀ y ∈ U, F.proj (F.incl y) = F.proj (F.incl y₀) →
        TauCeti.IsComplexLinear (F.verticalStructure y).toLinearMap
          (DistribSMul.toLinearMap ℝ ℂ Complex.I)
          ((mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ψ y).toLinearMap ∘ₗ (F.verticalSpace y).subtype) ∧
        Function.Injective
          ((mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ψ y).toLinearMap ∘ₗ (F.verticalSpace y).subtype) := by
  obtain ⟨V, D, σ, -, hb₀, hD, hs, hy₀, hσ⟩ := F.exists_fibreChart y₀
  set b₀ := F.proj (F.incl y₀)
  have hmem {w : ℂ} (hw : w ∈ D) : (b₀, w) ∈ σ.source := hs ▸ ⟨hb₀, hw⟩
  have hpre : (b₀, ·) ⁻¹' σ.source = D := by ext w; simp [hs, hb₀]
  set w₀ := (σ.symm y₀).2
  have hw₀ : w₀ ∈ D := (hs ▸ σ.map_target hy₀ : σ.symm y₀ ∈ V ×ˢ D).2
  have hJ := contDiffOn_verticalStructureInChart hσ b₀
  rw [hpre] at hJ
  obtain ⟨e, hwe, -, he, hinv, hlin⟩ := TauCeti.Beltrami.exists_isothermal_chart_finite_order 0
    ((hJ.contDiffAt (hD.mem_nhds hw₀)).of_le (by simp))
    (Filter.eventually_of_mem (hD.mem_nhds hw₀) fun w hw v ↦
      verticalStructureInChart_apply_apply hσ (hmem hw) v)
  set U := σ.target ∩ σ.symm ⁻¹' (univ ×ˢ e.source)
  -- The points of `U` in the fibre of `y₀` are the `σ (b₀, w)` with `w ∈ D ∩ e.source`.
  have hU {y : Y} (hy : y ∈ U) (hyb : F.proj (F.incl y) = b₀) :
      ∃ w ∈ D ∩ e.source, σ (b₀, w) = y := by
    have h1 : (σ.symm y).1 = b₀ := (σ.fst_symm_apply (f := F.proj ∘ F.incl) hσ hy.1).trans hyb
    refine ⟨(σ.symm y).2, ⟨(hs ▸ σ.map_target hy.1 : σ.symm y ∈ V ×ˢ D).2, hy.2.2⟩, ?_⟩
    rw [← h1]
    exact σ.apply_symm_apply hy.1
  have hdiff {y : Y} (hy : y ∈ U) :
      MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Prod.snd ∘ σ.symm) y :=
    mdifferentiableAt_snd.comp y (σ.symm.mdifferentiableAt (by simp) hy.1)
  have he' {w : ℂ} (hw : w ∈ e.source) : DifferentiableAt ℝ e w :=
    (he.contDiffAt (e.open_source.mem_nhds hw)).differentiableAt (by simp)
  -- The differential of `e ∘ Prod.snd ∘ σ.symm` at a point `σ (b₀, w)`.
  have hd {w : ℂ} (hw : w ∈ D ∩ e.source) :
      mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (e ∘ Prod.snd ∘ σ.symm) (σ (b₀, w)) =
        fderiv ℝ e w ∘L ContinuousLinearMap.snd ℝ E ℂ ∘L
          mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ (b₀, w)) := by
    have hl : (Prod.snd ∘ σ.symm) (σ (b₀, w)) = w := by
      rw [Function.comp_apply, σ.symm_apply_apply (hmem hw.1)]
    have hy : σ (b₀, w) ∈ σ.target := σ.map_source (hmem hw.1)
    rw [mfderiv_comp_of_eq (he' hw.2).mdifferentiableAt
      (mdifferentiableAt_snd.comp _ (σ.symm.mdifferentiableAt (by simp) hy)) hl,
      mfderiv_comp _ mdifferentiableAt_snd (σ.symm.mdifferentiableAt (by simp) hy),
      mfderiv_snd, mfderiv_eq_fderiv, hl]
    -- The tangent spaces of `ℂ` are `ℂ`, and `fromTangentSpace` is the identity.
    rfl
  refine ⟨U, e ∘ Prod.snd ∘ σ.symm,
    σ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm (isOpen_univ.prod e.open_source),
    ⟨hy₀, mem_univ _, hwe⟩, fun y hy ↦ ?_, ?_, ?_⟩
  · exact (he' hy.2.2).mdifferentiableAt.comp y (hdiff hy)
  · rintro y ⟨hy, hyb⟩ y' ⟨hy', hyb'⟩ h
    obtain ⟨w, hw, rfl⟩ := hU hy hyb
    obtain ⟨w', hw', rfl⟩ := hU hy' hyb'
    simp only [Function.comp_apply, σ.symm_apply_apply (hmem hw.1),
      σ.symm_apply_apply (hmem hw'.1)] at h
    rw [e.injOn hw.2 hw'.2 h]
  · intro y hy hyb
    obtain ⟨w, hw, rfl⟩ := hU hy hyb
    rw [hd hw, ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc]
    refine ⟨TauCeti.IsComplexLinear.comp (TauCeti.isComplexLinear_of_apply fun v ↦ ?_)
      (isComplexLinear_snd_mfderiv_symm hσ (hmem hw.1)), ?_⟩
    · simpa using hlin w hw.2 v
    · exact (hinv w hw.2).injective.comp (injective_snd_mfderiv_symm hσ (hmem hw.1))

end NodalCurveFamily

end SymplecticGeometry

end
