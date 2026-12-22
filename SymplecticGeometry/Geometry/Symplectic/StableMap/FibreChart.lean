/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.Submersion.FiberChart
import TauCeti.Analysis.Normed.Module.FiniteDimension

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
`-1` (`NodalCurveFamily.verticalStructureInChart_apply_apply`) and is smooth in `w`
(`NodalCurveFamily.contDiffOn_verticalStructureInChart`): near each point it is
`snd ∘ dσ⁻¹ ∘ J ∘ dσ ∘ inr` for a smooth endomorphism field `J` that restricts to the fibre
structures, which the family provides, and Mathlib's `ContMDiffAt.mfderiv` makes the
differentials smooth in charts. This is the planar almost complex structure of a fibre in a
chart, as in McDuff–Salamon [McDuffSalamon2012], and the same pullback as Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.chartPushforward`, here along a partial diffeomorphism
from `B × ℂ` and for the vertical tangent spaces only.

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

/-- Along a map `σ` over the base, the differential of the projection undoes the differential
of `σ` in the base direction. -/
theorem mfderiv_proj_comp_incl_mfderiv_apply
    (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1) {q : B × ℂ} (hq : q ∈ σ.source)
    (v : E × ℂ) :
    mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) (σ q)
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q v) = v.1 := by
  have hev : (F.proj ∘ F.incl) ∘ σ =ᶠ[𝓝 q] Prod.fst :=
    Filter.eventually_of_mem (σ.open_source.mem_nhds hq) fun q' hq' ↦ hσ q' hq'
  have hcomp := mfderiv_comp q
    (F.isSubmersion_proj_comp_incl.contMDiff.mdifferentiableAt (by simp))
    (σ.mdifferentiableAt (by simp) hq)
  rw [hev.mfderiv_eq, mfderiv_fst] at hcomp
  exact (congrArg (fun L ↦ L v) hcomp).symm

/-- Along a map `σ` over the base, the differential of `σ` sends the vectors tangent to the
slices `{b} × ℂ` to vertical vectors. -/
theorem mfderiv_mem_verticalSpace (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {q : B × ℂ} (hq : q ∈ σ.source) (v : ℂ) :
    mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q (0, v) ∈ F.verticalSpace (σ q) := by
  rw [mem_verticalSpace_iff]
  exact mfderiv_proj_comp_incl_mfderiv_apply hσ hq (0, v)

/-- Along a partial diffeomorphism `σ` over the base, a vertical vector `u` at `σ q` is the
image under `dσ` of the slice vector `(0, (dσ⁻¹ u).2)`. -/
theorem mfderiv_mk_zero_snd_mfderiv_symm (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1)
    {q : B × ℂ} (hq : q ∈ σ.source) {u : TangentSpace (I.prod 𝓘(ℝ, ℂ)) (σ q)}
    (hu : u ∈ F.verticalSpace (σ q)) :
    mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q
      (0, (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ q) u).2) = u := by
  have hinv : mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ q) u) = u :=
    σ.symm.mfderiv_symm_apply_mfderiv_apply_of_mem_target (by simp) hq u
  have hfst : (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ q) u).1 = 0 := by
    have h := mfderiv_proj_comp_incl_mfderiv_apply hσ hq
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ q) u)
    rw [hinv] at h
    exact h.symm.trans ((mem_verticalSpace_iff F).1 hu)
  have he : ((0 : E), (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ q) u).2) =
      mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ.symm (σ q) u :=
    Prod.ext hfst.symm rfl
  exact (congrArg (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) σ q) he).trans hinv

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
  exact mfderiv_mk_zero_snd_mfderiv_symm hσ hq (Submodule.coe_mem _)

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


/-- Near a point of the source of a partial diffeomorphism `σ` over the base, the fibre structure
read in `σ` is `snd ∘ dσ⁻¹ ∘ J ∘ dσ ∘ inr` for any endomorphism `J` of the tangent space at
`σ (b, w)` that restricts to the vertical structure. -/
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

/-- **The fibre structures read in a chart are smooth.** Along a partial diffeomorphism `σ` over
the base, the fibre structure read in `σ` is smooth on the slice `{w | (b, w) ∈ σ.source}` of the
source; for a fibre chart with source `V ×ˢ D` and `b ∈ V`, this slice is `D`. -/
theorem contDiffOn_verticalStructureInChart [IsManifold I ∞ B]
    (hσ : ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1) (b : B) :
    ContDiffOn ℝ ∞ (F.verticalStructureInChart σ b) ((b, ·) ⁻¹' σ.source) := by
  intro w₀ hw₀
  refine ContDiffAt.contDiffWithinAt ?_
  set g : ℂ → B × ℂ := fun w ↦ (b, w)
  have hg : ContMDiff 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) ∞ g := contMDiff_const.prodMk contMDiff_id
  set y₀ := σ (g w₀)
  obtain ⟨U, hU, J, hJ, hJV⟩ := F.exists_contMDiffOn_restrict y₀
  have hσg : ContMDiffAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) ∞ (fun w ↦ σ (g w)) w₀ :=
    (σ.contMDiffAt hw₀).comp w₀ hg.contMDiffAt
  have hA := ContMDiffAt.mfderiv (fun _ : ℂ ↦ (σ : B × ℂ → Y)) g
    ((σ.contMDiffAt hw₀).comp (w₀, g w₀) contMDiffAt_snd) hg.contMDiffAt
    (m := ∞) (n := ∞) (by simp)
  have hP := ContMDiffAt.mfderiv (fun _ : ℂ ↦ (σ.symm : Y → B × ℂ)) (fun w ↦ σ (g w))
    ((σ.symm.contMDiffAt (σ.map_source hw₀)).comp (w₀, σ (g w₀)) contMDiffAt_snd) hσg
    (m := ∞) (n := ∞) (by simp)
  have hK := ((contMDiffAt_hom_bundle _).1 ((hJ.contMDiffAt hU).comp w₀ hσg)).2
  have hM := (contMDiffAt_const (c := ContinuousLinearMap.snd ℝ E ℂ)).clm_comp
    ((hP.clm_comp (hK.clm_comp hA)).clm_comp
      (contMDiffAt_const (c := ContinuousLinearMap.inr ℝ E ℂ)))
  refine (contMDiffAt_iff_contDiffAt.1 hM).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds (σ.open_source.mem_nhds hw₀),
    hσg.continuousAt.preimage_mem_nhds hU,
    hσg.continuousAt.preimage_mem_nhds (chart_source_mem_nhds (ModelProd H ℂ) y₀)]
    with w h1 h2 h3
  rw [verticalStructureInChart_eq hσ h1 (J (σ (g w))) (hJV _ h2)]
  ext v
  simp only [ContinuousLinearMap.comp_apply, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates, Function.comp_apply]
  have hb3 : σ (g w) ∈ (trivializationAt (E × ℂ) (TangentSpace (I.prod 𝓘(ℝ, ℂ))) y₀).baseSet := by
    simpa using h3
  rw [Trivialization.symmL_continuousLinearMapAt _ hb3,
    Trivialization.symmL_continuousLinearMapAt _ hb3]
  have e1 : σ.symm.toPartialEquiv (σ.toPartialEquiv (g w)) = g w := σ.left_inv h1
  have e0 : σ.symm.toPartialEquiv (σ.toPartialEquiv (g w₀)) = g w₀ := σ.left_inv hw₀
  have hw : g w ∈ (chartAt (ModelProd H ℂ) (g w₀)).source := by simp [g]
  -- The charts of `B × ℂ` at `(b, w)` and `(b, w₀)` agree, so the coordinate changes between
  -- them are identities.
  have hL : ∀ x : E × ℂ, (trivializationAt (E × ℂ) (TangentSpace (I.prod 𝓘(ℝ, ℂ)))
      (σ.symm.toPartialEquiv (σ.toPartialEquiv (g w₀)))).continuousLinearMapAt ℝ (g w) x = x := by
    rw [e0, TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hw]
    exact (tangentBundleCore (I.prod 𝓘(ℝ, ℂ)) (B × ℂ)).coordChange_self _ _ hw
  have hS : ∀ x : E × ℂ, (trivializationAt (E × ℂ) (TangentSpace (I.prod 𝓘(ℝ, ℂ)))
      (g w₀)).symmL ℝ (g w) x = x := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hw]
    exact (tangentBundleCore (I.prod 𝓘(ℝ, ℂ)) (B × ℂ)).coordChange_self _ _ hw
  rw [e1, hS]
  -- `(b, w)` is `g w`, and the remaining composites agree pointwise.
  exact congrArg (ContinuousLinearMap.snd ℝ E ℂ) (hL _).symm

end InChart

end NodalCurveFamily

end SymplecticGeometry

end
