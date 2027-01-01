/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.NeckReadBack

/-!
# Reading sections and one-forms of the glued domain on the ends at an unsmoothed node

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter with radii `hr` that fit
the necks, `ρ₀` a radius and `e` a branch of `x.domain`, over the node `e.1`, with source `v`.
When the gluing parameter of the node vanishes, `g.nodeParam e.1 = 0`, the node is not smoothed:
each of its two sides is an end `s ∈ [0, ∞)` in the coordinates `(s, t)` of
`Gluing/NeckCoord.lean`, where the centred coordinate at the moved flag point of `e` is
`w = ρ₀ e^{-s - 2π i t}`. This file reads sections and one-forms of the glued domain
`g.glueDomain hr` on these ends, as `Gluing/NeckReadBack.lean` does on the necks of the smoothed
nodes, and reuses its side map `GluingParam.neckSide`, its Möbius transformation
`GluingParam.sideMoebius` and its read-back `GluingParam.sideForm` in the centred coordinate:

* the end map `GluingParam.endMap` is the side map on `s ≥ 0`;
* the node point `GluingParam.endNode` is the image in the glued domain of the moved flag point of
  `e`, the point of centred coordinate `0`. The side map tends to it as `s → ∞`, uniformly in `t`
  (`GluingParam.tendsto_neckSide_atTop`), and for a node that is not a break, with
  `g.nodeParam e.1 = 0`, both sides give the same point, the node of the glued domain
  (`GluingParam.endNode_rev`);
* a section `ξ` is read back as `ξ ∘ g.endMap hr ρ₀ e` (`GluingParam.endSection`), linearly in
  `ξ`, with the value of `ξ` at the node as its anchor (`GluingParam.endAnchor`); the read-back of
  a section continuous at the node tends to the anchor (`GluingParam.tendsto_endSection`);
* a one-form is read back as `sideForm` at `w`, composed with the derivative
  `OnePoint.neckExpDeriv` of `(s, t) ↦ w` (`GluingParam.endForm`), so that its value on `(1, 0)`
  is its value on `∂_s`; for a `(0,1)`-form it takes `(0, 1)` to `-2π i` times its value on
  `(1, 0)` (`GluingParam.endForm_apply_zero_one`).

The maps are defined for every `(s, t)` and every gluing parameter; only the later estimates need
the discs of radius `ρ₀` about the special points to be pairwise disjoint.

Following [Pardon2016], §C.4 and §C.6, the later steps measure these read-backs on the ends, with
the weight `e^{δ_b s}` and the value at the node as the anchor.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.endMap`: the end map of a side of a
  node.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.endNode`: the point of the node in the
  glued domain, seen from the side of a branch.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.endSection`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.endAnchor`: the read-back of a section
  to an end, and its value at the node.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.endForm`: the read-back of a one-form
  to an end, in the coordinates `(s, t)`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.tendsto_neckSide_atTop`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.tendsto_endMap`: the side map tends to
  the node point as `s → ∞`, uniformly in `t`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.endNode_rev`: at an unsmoothed node
  that is not a break, the two sides give the same node point.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.endForm_apply_zero_one`: on an end, the
  read-back of a `(0,1)`-form takes `(0, 1)` to `-2π i` times its value on `(1, 0)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing Real
open scoped Matrix Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

variable (g : x.GluingParam)
  (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
    g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)

/-! ### The end maps and the node point -/

/-- **The end map of a side of a node**: the side map `g.neckSide hr ρ₀ e` on the end `s ≥ 0`,
sending `(s, t)` to the point of the glued domain whose coordinate centred at the moved flag point
of `e` is `ρ₀ e^{-s - 2π i t}`. It is meant for a node `e.1` with `g.nodeParam e.1 = 0`. -/
def endMap (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (st : Ici (0 : ℝ) × ℝ) :
    GluedCurve (g.glueDomain hr).data :=
  g.neckSide hr ρ₀ e st.1 st.2

@[simp]
theorem endMap_apply (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (st : Ici (0 : ℝ) × ℝ) :
    g.endMap hr ρ₀ e st = g.neckSide hr ρ₀ e st.1 st.2 :=
  (rfl)

/-- **The node point of a side of a node**: the image in the glued domain `g.glueDomain hr`, under
`TrajectoryDomain.glueIncl`, of the flag point of the branch `e` in the moved domain. -/
def endNode (e : x.domain.Flag × Bool) : GluedCurve (g.glueDomain hr).data :=
  TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg (flagPoint g.deformDomain.data e)

theorem endNode_def (e : x.domain.Flag × Bool) :
    g.endNode hr e =
      TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg (flagPoint g.deformDomain.data e) :=
  (rfl)

/-- **The node point in the centred coordinate**: the node point of the side of `e` is the point
`g.sideMoebius e • 0` of the class `g.coreClass hr v` of the source `v` of `e`, the point of
centred coordinate `0`, as in `GluingParam.neckSide_eq_mk`. -/
theorem endNode_eq_mk (e : x.domain.Flag × Bool) :
    g.endNode hr e = Quotient.mk _
      (⟨g.coreClass hr ((serreGraph g.deformDomain.data).src e),
        g.sideMoebius e • ((0 : ℂ) : OnePoint ℂ)⟩ :
        Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
  -- The flag point is the point of centred coordinate `0`, on the source of `e`.
  have h0 : flagPoint g.deformDomain.data e = ⟨(serreGraph g.deformDomain.data).src e,
      g.deformDomain.centeredMoebius e • ((0 : ℂ) : OnePoint ℂ)⟩ := by
    rw [← g.deformDomain.centeredPoint_zero e]
    exact Sigma.ext ((g.deformDomain.fst_centeredPoint e 0).trans (serreGraph_src e).symm)
      (heq_of_eq (g.deformDomain.snd_centeredPoint e 0))
  have key (v : x.domain.V) (z : OnePoint ℂ) :
      TrajectoryDomain.glueIncl hr g.glueBreakParam_nonneg ⟨v, z⟩ = Quotient.mk _
        (⟨g.coreClass hr v, g.coreMoebius v • z⟩ : Σ _ : (g.glueDomain hr).V, OnePoint ℂ) := by
    rw [coreClass_def, coreMoebius_def]
    exact TrajectoryDomain.glueIncl_mk hr g.glueBreakParam_nonneg v z
  rw [endNode_def, h0, sideMoebius_def, mul_smul]
  exact key _ _

/-- **At an unsmoothed node, both sides give the node of the glued domain.** For a branch `e` over
a node that is not a break, with `g.nodeParam e.1 = 0`, the node point of the side of `e` is the
node of the glued domain that `e.1` gives (`TrajectoryDomain.glueNodeEquiv`). -/
theorem endNode_eq_nodeOfFlag {e : x.domain.Flag × Bool}
    (he : e.1 ∉ range x.domain.breakNode) (hf : g.nodeParam e.1 = 0) :
    g.endNode hr e = nodeOfFlag (g.glueDomain hr).data
      ((TrajectoryDomain.glueNodeEquiv hr g.glueBreakParam_nonneg).symm
        ⟨e.1, by rwa [glueParam_deformDomain,
          TrajectoryDomain.glueParam_of_notMem_range (hf := he)]⟩) :=
  TrajectoryDomain.glueIncl_flagPoint_of_eq_zero hr g.glueBreakParam_nonneg _ e.2

/-- **The node point does not depend on the side.** For a branch `e` over a node that is not a
break, with `g.nodeParam e.1 = 0`, the node points of the sides of `e` and of its reverse are the
same point of the glued domain: the node is counted once for its two branches. The reverse of
`e` is `(e.1, !e.2)` (`TauCeti.NodalGluing.serreGraph_rev`). -/
theorem endNode_rev {e : x.domain.Flag × Bool}
    (he : e.1 ∉ range x.domain.breakNode) (hf : g.nodeParam e.1 = 0) :
    g.endNode hr (e.1, !e.2) = g.endNode hr e := by
  rw [g.endNode_eq_nodeOfFlag hr (e := (e.1, !e.2)) he hf, g.endNode_eq_nodeOfFlag hr he hf]

/-- **The side map tends to the node point** as `s → ∞`, uniformly in `t`: along the filter
`atTop ×ˢ ⊤` on `(s, t)`. The centred coordinate `ρ₀ e^{-s - 2π i t}` has norm `|ρ₀| e^{-s}`, which
tends to `0`. No hypothesis on the node or on `ρ₀` is needed. -/
theorem tendsto_neckSide_atTop (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Tendsto (fun st : ℝ × ℝ ↦ g.neckSide hr ρ₀ e st.1 st.2) (atTop ×ˢ ⊤)
      (𝓝 (g.endNode hr e)) := by
  simp_rw [neckSide_eq_mk, endNode_eq_mk]
  have hw : Tendsto (fun st : ℝ × ℝ ↦ Complex.neckExp ρ₀ st) (atTop ×ˢ ⊤) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hnorm (st : ℝ × ℝ) : ‖Complex.neckExp ρ₀ st‖ = |ρ₀| * Real.exp (-st.1) := by
      rw [Complex.neckExp_def, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs]
      simp
    simp_rw [hnorm]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_fst).const_mul |ρ₀|
  refine ((continuous_quotient_mk'.comp (continuous_sigmaMk.comp
    (continuous_const_smul (g.sideMoebius e)))).tendsto _).comp
    ((OnePoint.continuous_coe.tendsto _).comp hw)

/-- **The end map tends to the node point** as `s → ∞`, uniformly in `t`. -/
theorem tendsto_endMap (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    Tendsto (g.endMap hr ρ₀ e) (atTop ×ˢ ⊤) (𝓝 (g.endNode hr e)) :=
  (g.tendsto_neckSide_atTop hr ρ₀ e).comp
    ((tendsto_Ici_atTop.1 tendsto_id).prodMap tendsto_id)

/-! ### The read-back of sections -/

variable {W : Type*} [AddCommMonoid W] [Module ℝ W]

/-- **The read-back of a section to the end of a side of a node**: a function `ξ` on the glued
domain `g.glueDomain hr`, with values in a real vector space `W`, read on the end `s ≥ 0` in the
coordinates `(s, t)` of the side of `e`, through the end map `g.endMap hr ρ₀ e`. It is linear in
`ξ`. -/
def endSection (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    (GluedCurve (g.glueDomain hr).data → W) →ₗ[ℝ] (Ici (0 : ℝ) × ℝ → W) :=
  LinearMap.funLeft ℝ W (g.endMap hr ρ₀ e)

/-- The read-back of a section `ξ` takes at `(s, t)` the value of `ξ` at the image of `(s, t)`
under the side map. -/
@[simp]
theorem endSection_apply (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (ξ : GluedCurve (g.glueDomain hr).data → W) (st : Ici (0 : ℝ) × ℝ) :
    g.endSection hr ρ₀ e ξ st = ξ (g.neckSide hr ρ₀ e st.1 st.2) := by
  rw [endSection, LinearMap.funLeft_apply, endMap_apply]

/-- **The anchor of a section at a node**: the value of a function `ξ` on the glued domain at the
node point of the side of `e`, linear in `ξ`. -/
def endAnchor (e : x.domain.Flag × Bool) : (GluedCurve (g.glueDomain hr).data → W) →ₗ[ℝ] W :=
  LinearMap.proj (g.endNode hr e)

@[simp]
theorem endAnchor_apply (e : x.domain.Flag × Bool) (ξ : GluedCurve (g.glueDomain hr).data → W) :
    g.endAnchor hr e ξ = ξ (g.endNode hr e) :=
  (rfl)

/-- At a node that is not a break, with `g.nodeParam e.1 = 0`, the anchors of the two sides are
the same. -/
theorem endAnchor_rev {e : x.domain.Flag × Bool} (he : e.1 ∉ range x.domain.breakNode)
    (hf : g.nodeParam e.1 = 0) :
    (g.endAnchor hr (e.1, !e.2) :
      (GluedCurve (g.glueDomain hr).data → W) →ₗ[ℝ] W) = g.endAnchor hr e := by
  ext ξ
  rw [endAnchor_apply, endAnchor_apply, g.endNode_rev hr he hf]

/-- **The read-back of a section tends to its anchor**: if `ξ` is continuous at the node point,
its read-back on the end tends to the value of `ξ` at the node as `s → ∞`, uniformly in `t`. -/
theorem tendsto_endSection [TopologicalSpace W] (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    {ξ : GluedCurve (g.glueDomain hr).data → W} (hξ : ContinuousAt ξ (g.endNode hr e)) :
    Tendsto (g.endSection hr ρ₀ e ξ) (atTop ×ˢ ⊤) (𝓝 (g.endAnchor hr e ξ)) := by
  rw [endAnchor_apply]
  exact hξ.tendsto.comp (g.tendsto_endMap hr ρ₀ e)

/-! ### The read-back of one-forms on the ends, in the coordinates `(s, t)` -/

variable {V : (g.glueDomain hr).V → OnePoint ℂ → Type*} [∀ w z, AddCommGroup (V w z)]
  [∀ w z, Module ℝ (V w z)] [∀ w z, TopologicalSpace (V w z)]

/-- **The read-back of a one-form to the end of a side of a node, in the coordinates `(s, t)`**:
the read-back `sideForm` of `η` at the centred coordinate `w = ρ₀ e^{-s - 2π i t}`, composed with
the derivative `OnePoint.neckExpDeriv` of `(s, t) ↦ w`, for `(s, t)` on the end `s ≥ 0`. Its
values on `(1, 0)` and `(0, 1)` are those of the read-back on `∂_s` and `∂_t`. -/
def endForm (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z)
    (st : Ici (0 : ℝ) × ℝ) :
    (ℝ × ℝ) →L[ℝ] V (g.coreClass hr ((serreGraph g.deformDomain.data).src e))
      (g.sideMoebius e • (Complex.neckExp ρ₀ ((st.1 : ℝ), st.2) : OnePoint ℂ)) :=
  (g.sideForm hr e η _).comp (OnePoint.neckExpDeriv ρ₀ ((st.1 : ℝ), st.2))

theorem endForm_def (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (st : Ici (0 : ℝ) × ℝ) :
    g.endForm hr ρ₀ e η st =
      (g.sideForm hr e η _).comp (OnePoint.neckExpDeriv ρ₀ ((st.1 : ℝ), st.2)) :=
  (rfl)

@[simp]
theorem endForm_apply (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) (st : Ici (0 : ℝ) × ℝ) (a : ℝ × ℝ) :
    g.endForm hr ρ₀ e η st a =
      g.sideForm hr e η _ (OnePoint.neckExpDeriv ρ₀ ((st.1 : ℝ), st.2) a) :=
  (rfl)

/-- The read-back on an end of the sum of two one-forms is the sum of their read-backs. -/
@[simp]
theorem endForm_add [∀ w z, IsTopologicalAddGroup (V w z)] (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    (η θ : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.endForm hr ρ₀ e (η + θ) = g.endForm hr ρ₀ e η + g.endForm hr ρ₀ e θ := by
  funext st
  rw [Pi.add_apply, endForm_def, endForm_def, endForm_def, sideForm_add, Pi.add_apply,
    ContinuousLinearMap.add_comp]

/-- The read-back on an end of a constant multiple of a one-form, by a scalar of any topological
`ℝ`-algebra `S` acting on the fibres (such as `ℂ`), is that multiple of its read-back. -/
@[simp]
theorem endForm_const_smul {S : Type*} [CommSemiring S] [Algebra ℝ S] [TopologicalSpace S]
    [∀ w z, Module S (V w z)] [∀ w z, IsScalarTower ℝ S (V w z)]
    [∀ w z, ContinuousSMul S (V w z)] (ρ₀ : ℝ) (e : x.domain.Flag × Bool) (c : S)
    (η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) :
    g.endForm hr ρ₀ e (c • η) = c • g.endForm hr ρ₀ e η := by
  funext st
  rw [Pi.smul_apply, endForm_def, endForm_def, sideForm_const_smul, Pi.smul_apply,
    ContinuousLinearMap.smul_comp]

/-- The read-back on an end of the zero one-form is zero. -/
@[simp]
theorem endForm_zero (ρ₀ : ℝ) (e : x.domain.Flag × Bool) :
    g.endForm hr ρ₀ e (0 : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z) = 0 := by
  funext st
  rw [Pi.zero_apply, endForm_def, sideForm_zero, Pi.zero_apply, ContinuousLinearMap.zero_comp]

/-- **The read-back of a `(0,1)`-form on an end, in the coordinates `(s, t)`**: if `η` is a
`(0,1)`-form at the image `g.sideMoebius e • w` of the centred coordinate
`w = ρ₀ e^{-s - 2π i t}`, then its read-back takes `(0, 1)` to `-2π i` times its value on
`(1, 0)`, that is `η (∂_t) = -2π (i η (∂_s))`. -/
theorem endForm_apply_zero_one [∀ w z, Module ℂ (V w z)] (ρ₀ : ℝ) (e : x.domain.Flag × Bool)
    {η : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V w z} (st : Ici (0 : ℝ) × ℝ)
    (hη : OnePoint.almostComplexStructure.IsZeroOneForm
      (V := V (g.coreClass hr ((serreGraph g.deformDomain.data).src e)))
      (η (g.coreClass hr ((serreGraph g.deformDomain.data).src e))
        (g.sideMoebius e • (Complex.neckExp ρ₀ ((st.1 : ℝ), st.2) : OnePoint ℂ)))) :
    g.endForm hr ρ₀ e η st (0, 1) =
      -((2 * π : ℝ) • (Complex.I • g.endForm hr ρ₀ e η st (1, 0))) := by
  rw [endForm_apply, endForm_apply]
  exact OnePoint.apply_neckExpDeriv_zero_one_of_isZeroOneForm
    (g.isZeroOneForm_sideForm hr e _ hη)

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
