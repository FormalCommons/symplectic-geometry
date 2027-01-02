/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.CylinderNodeSection
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.SphereNodeSection

/-!
# The bubble-node components of the representatives of the weighted domain at `g = 0`

Let `x` be a thickened trajectory, with frames `Φ` on its cylinders, bundle atlases `𝒜` on its
spheres, a weight `κ`, an exponent `2 < r < ∞`, a radius `ρ₀ > 0` and a frame `Ψ` of the glued
domain of the gluing parameter `0`. At this parameter no bubble node is smoothed, so each side of
a bubble node is an end `s ≥ 0`, and `Gluing/GluedNorm.lean` measures a section there by a triple
of `SymplecticGeometry.anchoredNodeSpace F r (1 - 2/r)`. This file builds that triple for an
element `u` of `x.sobolevDomain Φ 𝒜 κ r`, linearly in `u`, and bounds its anchored node seminorm
by `C ‖u‖`.

Write `ξ = GluingParam.sobolevGluedFieldZeroL Φ 𝒜 κ r hr u` for the function on the glued domain
with the values of `u` (`Gluing/ZeroRepresentative.lean`). For a branch `e` of `x.domain`, the map
on the end of `e` is the framed read-back `GluingParam.neckFrameSection hr Ψ ρ₀ e ξ`, taken at
`(max s 0, t)` (`GluingParam.nodeEndSectionL`): it is the framed read-back on the end
(`GluingParam.nodeEndSectionL_eqOn`), and taking `s` to `max s 0` makes it continuous on the
whole plane, as the space asks, where the read-back itself, defined for every real `s`, need not
be. The anchor is the value of `ξ` at the node point `GluingParam.endNode`, read in `Ψ`, the same
for the two branches of the node (`GluingParam.endNode_rev`).

The regularity comes from the two sides of a node, each a sphere or a cylinder
(`GluingParam.NodeSideRegular`): on a sphere side, the hypotheses of
`GluingParam.exists_anchoredEndENorm_sphereNodeSection_le` (`Gluing/SphereNodeSection.lean`), the
change from a trivialization of `TM` to `Ψ` being `C¹` near the closed disc of radius `ρ₀`; on a
cylinder side, those of `GluingParam.exists_anchoredEndENorm_neckFrameSection_zero_le`
(`Gluing/CylinderNodeSection.lean`), the change from the weighted frame of the cylinder to `Ψ`
being `C¹` near that disc. Under these, the map on the end of a side is continuous, differentiable
almost everywhere on the end, and its anchored end norm is at most `C ‖u‖`
(`GluingParam.NodeSideRegular.exists_nodeEndSectionL_le`). The node norm is the end norm of one
side plus the weighted jet norm of the other, which gives the bound.

Following [Pardon2016], §C.4 and §C.6, the norm at a node of the glued domain measures the two
sides on their ends in one frame, with one anchor at the node.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.nodeEndSectionL`: the map on the end of
  a branch, linear in `u`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.NodeSideRegular`: the hypotheses on the
  frames at a side of a node, for a sphere side or a cylinder side.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.bubbleNodeSectionL`: the triple of
  `SymplecticGeometry.anchoredNodeSpace` at one bubble node, linear in `u`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.bubbleNodeSectionsL`: the family of
  these triples over the bubble nodes, the last factor of `GluingParam.GluedSectionProduct`.

## Main results

* `GluingParam.nodeEndSectionL_eqOn`, `GluingParam.nodeEndSectionL_ae_eq`: the maps agree with the
  framed read-backs on the end.
* `GluingParam.exists_anchoredNodeSeminorm_bubbleNodeSectionL_le`: the bound at one node.
* `GluingParam.exists_sum_anchoredNodeSeminorm_bubbleNodeSectionsL_le`: the bound of the sum over
  the bubble nodes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open Set TauCeti NodalGluing MeasureTheory Metric
open scoped ENNReal NNReal Manifold TauCeti.ComplexManifold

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

open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (Φ : ∀ i, x.CylinderFrame i F) (κ : ℝ → ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (2 < r)]

namespace GluingParam

variable (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)
  (Ψ : GluedCurve ((0 : x.GluingParam).glueDomain hr).data → F ≃L[ℝ] E) (ρ₀ : ℝ)

/-! ### The map on the end of a branch -/

/-- **The map on the end of a branch**: for `u` in the weighted product, the framed read-back
`GluingParam.neckFrameSection hr Ψ ρ₀ e` to the side of `e` of the function
`GluingParam.sobolevGluedFieldZeroL Φ 𝒜 κ r hr u` with the values of `u`, taken at
`(max s 0, t)`. It is linear in `u`. -/
def nodeEndSectionL (e : x.domain.Flag × Bool) : SobolevProduct F 𝒜 r →ₗ[ℝ] (ℝ × ℝ → F) :=
  LinearMap.funLeft ℝ F (fun st : ℝ × ℝ ↦ (max st.1 0, st.2)) ∘ₗ
    (0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e ∘ₗ
      (sobolevGluedFieldZeroL Φ 𝒜 κ r hr : SobolevProduct F 𝒜 r →ₗ[ℝ] _)

theorem nodeEndSectionL_apply (e : x.domain.Flag × Bool) (u : SobolevProduct F 𝒜 r)
    (st : ℝ × ℝ) :
    nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u st =
      (0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u)
        (max st.1 0, st.2) :=
  (rfl)

/-- On the end `s ≥ 0`, the map on the end of `e` is the framed read-back of the function with the
values of `u`. -/
theorem nodeEndSectionL_eqOn (e : x.domain.Flag × Bool) (u : SobolevProduct F 𝒜 r) :
    EqOn (nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u)
      ((0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u))
      {st | 0 ≤ st.1} := fun st hst ↦ by
  rw [nodeEndSectionL_apply, max_eq_left (mem_ofPred.1 hst)]

/-- The map on the end of `e` agrees with the framed read-back of the function with the values of
`u` almost everywhere on the end. -/
theorem nodeEndSectionL_ae_eq (e : x.domain.Flag × Bool) (u : SobolevProduct F 𝒜 r) :
    nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u =ᵐ[cylinderEndMeasure]
      (0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u) := by
  rw [cylinderEndMeasure_def]
  exact ae_restrict_of_forall_mem (measurableSet_Ici.prod measurableSet_Icc) fun st hst ↦
    nodeEndSectionL_eqOn 𝒜 Φ κ r hr Ψ ρ₀ e u hst.1

/-- The map on the end of `e` has the anchored end norm of the framed read-back of the function
with the values of `u`, for every anchor. -/
theorem anchoredEndENorm_nodeEndSectionL (δ : ℝ) (ξ₀ : F) (e : x.domain.Flag × Bool)
    (u : SobolevProduct F 𝒜 r) :
    anchoredEndENorm r δ ξ₀ (nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u) =
      anchoredEndENorm r δ ξ₀
        ((0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u)) :=
  anchoredEndENorm_congr_of_eqOn ξ₀ fun _ hst ↦
    nodeEndSectionL_eqOn 𝒜 Φ κ r hr Ψ ρ₀ e u (mem_ofPred.2 (mem_ofPred.1 hst).le)

/-- If on the end the framed read-back of the function with the values of `u` is `m ∘ neckExp ρ₀`
for a function `m` continuous on the closed disc of radius `ρ₀ ≥ 0`, then the map on the end of
`e` is continuous on the whole plane. -/
theorem continuous_nodeEndSectionL_of_eqOn (hρ₀ : 0 ≤ ρ₀) {e : x.domain.Flag × Bool}
    {u : SobolevProduct F 𝒜 r} {m : ℂ → F} (hm : ContinuousOn m (closedBall 0 ρ₀))
    (heq : EqOn
      ((0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u))
      (m ∘ Complex.neckExp ρ₀) {st | 0 ≤ st.1}) :
    Continuous (nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u) := by
  have hc : Continuous fun st : ℝ × ℝ ↦ (max st.1 0, st.2) := by fun_prop
  have hfun : nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u =
      m ∘ Complex.neckExp ρ₀ ∘ fun st : ℝ × ℝ ↦ (max st.1 0, st.2) :=
    funext fun st ↦ heq (show 0 ≤ max st.1 0 from le_max_right _ _)
  rw [hfun]
  exact hm.comp_continuous ((Complex.continuous_neckExp ρ₀).comp hc) fun st ↦
    Complex.neckExp_mem_closedBall hρ₀ (le_max_right _ _)

/-- If on the end the framed read-back of the function with the values of `u` is `m ∘ neckExp ρ₀`,
and `m ∘ neckExp ρ₀` is differentiable almost everywhere on the end, so is the map on the end of
`e`. -/
theorem ae_differentiableAt_nodeEndSectionL_of_eqOn {e : x.domain.Flag × Bool}
    {u : SobolevProduct F 𝒜 r} {m : ℂ → F}
    (hmd : ∀ᵐ q ∂cylinderEndMeasure, DifferentiableAt ℝ (m ∘ Complex.neckExp ρ₀) q)
    (heq : EqOn
      ((0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u))
      (m ∘ Complex.neckExp ρ₀) {st | 0 ≤ st.1}) :
    ∀ᵐ q ∂cylinderEndMeasure, DifferentiableAt ℝ (nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u) q := by
  filter_upwards [hmd, ae_cylinderEndMeasure_pos] with q hq hq0
  refine hq.congr_of_eventuallyEq (Filter.eventually_of_mem
    ((isOpen_lt continuous_const continuous_fst).mem_nhds hq0) fun st hst ↦ ?_)
  have hst : 0 ≤ st.1 := (mem_ofPred.1 hst : 0 < st.1).le
  exact (nodeEndSectionL_eqOn 𝒜 Φ κ r hr Ψ ρ₀ e u hst).trans (heq hst)

/-! ### The hypotheses on the frames at a side of a node -/

/-- **The hypotheses on the frames at a side of a node**, for the branch `e` at the gluing
parameter `0` and the radius `ρ₀`:

* `sphere`: the source of `e` is a sphere `a`, the points of centred coordinate `w` of `e`,
  `‖w‖ ≤ ρ₀`, lie in the domain of a chart `i` of `𝒜 a`, and on an open set `U` containing the
  closed disc of radius `ρ₀`, the map `f a` sends the points of centred coordinate in `U` into the
  base set of the trivialization of `TM` at a point `y₀`, and `Ψ⁻¹` composed with that
  trivialization is `C¹` there;
* `cylinder`: the source of `e` is the cylinder `i`, `sideMoebius e` sends the closed disc into
  `ℂ \ {0}`, and the change of frame `GluingParam.cylinderNodeFrameChange` from the weighted frame
  `Φ i` to `Ψ` is `C¹` on an open set containing the closed disc. -/
inductive NodeSideRegular (e : x.domain.Flag × Bool) : Prop
  | sphere (he : (flagPoint (0 : x.GluingParam).deformDomain.data e).1 ∉ range x.domain.cylinders)
      (i : Fin (𝒜 ⟨_, he⟩).n) (y₀ : M)
      (hdom : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
        ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈ (𝒜 ⟨_, he⟩).dom i)
      {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall 0 ρ₀ ⊆ U)
      (hfU : ∀ w ∈ U, f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2 ∈
        (trivializationAt E (TangentSpace I) y₀).baseSet)
      (hΨ : ContDiffOn ℝ 1 (fun w ↦
        ((Ψ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
            ((0 : x.GluingParam).deformDomain.centeredPoint e w))).symm : E →L[ℝ] F) ∘L
          (trivializationAt E (TangentSpace I) y₀).symmL ℝ
            (f ⟨_, he⟩ ((0 : x.GluingParam).deformDomain.centeredPoint e w).2)) U)
  | cylinder (i : Fin (x.domain.length + 1))
      (hsrc : (serreGraph (0 : x.GluingParam).deformDomain.data).src e = x.domain.cylinders i)
      (he : ∀ w ∈ closedBall (0 : ℂ) ρ₀,
        (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ OnePoint.infty ∧
          (0 : x.GluingParam).sideMoebius e • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
      {U : Set ℂ} (hU : IsOpen U) (hsub : closedBall 0 ρ₀ ⊆ U)
      (hM : ContDiffOn ℝ 1 ((0 : x.GluingParam).cylinderNodeFrameChange hr Ψ κ e (Φ i)) U)

variable {𝒜 Φ κ r hr Ψ ρ₀}

/-- **The map on the end of a side of a node, and its anchored end bound.** Let `r ≠ ∞`,
`ρ₀ > 0`, and let the frames satisfy `GluingParam.NodeSideRegular` at the side of `e`. Then there
is `C < ∞` such that for every `u` in `x.sobolevDomain Φ 𝒜 κ r`, the map on the end of `e` is
continuous, differentiable almost everywhere on the end, and its anchored end norm with weight
`e^{(1 - 2/r) s}` and anchor the value at the node point `GluingParam.endNode` of the function with
the values of `u`, read in `Ψ`, is at most `C ‖u‖`. -/
theorem NodeSideRegular.exists_nodeEndSectionL_le [FiniteDimensional ℝ F] (hrt : r ≠ ⊤)
    (hρ₀ : 0 < ρ₀) {e : x.domain.Flag × Bool} (hreg : NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ e) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u ∈ sobolevDomain Φ 𝒜 κ r,
      Continuous (nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u) ∧
      (∀ᵐ q ∂cylinderEndMeasure, DifferentiableAt ℝ (nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u) q) ∧
      anchoredEndENorm r (1 - 2 / r.toReal)
        ((Ψ ((0 : x.GluingParam).endNode hr e)).symm
          (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u ((0 : x.GluingParam).endNode hr e)))
        (nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u) ≤ C * ‖u‖ₑ := by
  rcases hreg with ⟨he, i, y₀, hdom, hU, hρU, hfU, hΨ⟩ | ⟨i, hsrc, he, hU, hsub, hM⟩
  · obtain ⟨C, hC, hbd⟩ := exists_anchoredEndENorm_sphereNodeSection_le 𝒜 Φ κ r hr Ψ e he i hrt
      y₀ hρ₀ hdom hU hρU hfU hΨ
    obtain ⟨C', D, hCD⟩ := exists_forall_hasWeakFDerivOn_sphereNodeSection 𝒜 Φ κ r hr Ψ e he i y₀
      hdom hU hρU hfU hΨ
    refine ⟨C, hC, fun u hu ↦ ?_⟩
    -- Every point of the source of `e`, a sphere, lies in the punctured domain.
    have hpt : ∀ p : Σ _ : x.domain.V, OnePoint ℂ,
        p.1 = (flagPoint (0 : x.GluingParam).deformDomain.data e).1 →
          Quotient.mk (gluedRelSetoid x.domain.data) p ∈ x.domain.punctured :=
      fun ⟨v, z⟩ hv ↦ by
        obtain rfl : v = _ := hv
        exact x.domain.mk_mem_punctured_of_notMem_range he z
    have heq : EqOn ((0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e
        (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u))
        (sphereNodeSection 𝒜 Φ κ r hr Ψ e u ∘ Complex.neckExp ρ₀) {st | 0 ≤ st.1} :=
      fun st hst ↦ neckFrameSection_eq_sphereNodeSection_comp_neckExp 𝒜 Φ κ r hr Ψ e hρ₀
        (fun w _ _ ↦ sobolevGluedFieldZeroL_glueIncl hr hu
          (hpt _ ((0 : x.GluingParam).deformDomain.fst_centeredPoint e w))) hst
    refine ⟨continuous_nodeEndSectionL_of_eqOn 𝒜 Φ κ r hr Ψ ρ₀ hρ₀.le (hCD u).1 heq,
      ae_differentiableAt_nodeEndSectionL_of_eqOn 𝒜 Φ κ r hr Ψ ρ₀
        (ae_differentiableAt_sphereNodeSection_comp_neckExp 𝒜 Φ κ r hr Ψ e he i y₀ hρ₀ hdom hU
          hρU hfU hΨ u) heq, ?_⟩
    have h0 : sobolevGluedFieldZeroL Φ 𝒜 κ r hr u ((0 : x.GluingParam).endNode hr e) =
        sobolevEvalL Φ 𝒜 κ r (flagPoint (0 : x.GluingParam).deformDomain.data e) u := by
      rw [endNode_def]
      exact sobolevGluedFieldZeroL_glueIncl hr hu (hpt _ rfl)
    rw [anchoredEndENorm_nodeEndSectionL, anchoredEndENorm_congr_of_eqOn _ fun _ hst ↦
      heq (mem_ofPred.2 (mem_ofPred.1 hst).le), h0]
    exact hbd u
  · obtain ⟨C, hC, hbd⟩ :=
      exists_anchoredEndENorm_neckFrameSection_sobolevGluedFieldZeroL_le (𝒜 := 𝒜) hr Ψ hrt hρ₀
        hsrc he hU hsub hM
    refine ⟨C, hC, fun u hu ↦ ?_⟩
    have heq : EqOn ((0 : x.GluingParam).neckFrameSection hr Ψ ρ₀ e
        (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u))
        ((0 : x.GluingParam).cylinderNodeSection 𝒜 hr Ψ κ e Φ r i u ∘ Complex.neckExp ρ₀)
        {st | 0 ≤ st.1} :=
      neckFrameSection_zero_eqOn_cylinderNodeSection hr Ψ hρ₀.le hsrc he fun _ ↦
        sobolevGluedFieldZeroL_glueIncl hr hu
          (x.domain.mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _))
    refine ⟨continuous_nodeEndSectionL_of_eqOn 𝒜 Φ κ r hr Ψ ρ₀ hρ₀.le
        ((0 : x.GluingParam).continuousOn_cylinderNodeSection 𝒜 hr Ψ κ e Φ r i he
          (hM.continuousOn.mono hsub) u) heq,
      ae_differentiableAt_nodeEndSectionL_of_eqOn 𝒜 Φ κ r hr Ψ ρ₀
        ((0 : x.GluingParam).ae_differentiableAt_cylinderNodeSection_comp_neckExp 𝒜 hr Ψ κ e Φ r
          i he Fact.out hrt hρ₀ hU hsub hM u) heq, ?_⟩
    rw [anchoredEndENorm_nodeEndSectionL]
    exact hbd u hu

/-! ### The triple at a bubble node -/

variable (𝒜 Φ κ r hr Ψ ρ₀) in
/-- The anchor and the maps on the ends of `e` and of its reverse `(e.1, !e.2)`, linear in `u`:
the value at the node point of the function with the values of `u`, read in `Ψ`, and the maps
`GluingParam.nodeEndSectionL` on the two ends. -/
def nodeTripleL (e : x.domain.Flag × Bool) :
    SobolevProduct F 𝒜 r →ₗ[ℝ] F × (ℝ × ℝ → F) × (ℝ × ℝ → F) :=
  ((((Ψ ((0 : x.GluingParam).endNode hr e)).symm : E →L[ℝ] F) : E →ₗ[ℝ] F) ∘ₗ
      LinearMap.proj ((0 : x.GluingParam).endNode hr e) ∘ₗ
        (sobolevGluedFieldZeroL Φ 𝒜 κ r hr).toLinearMap).prod
    ((nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e).prod (nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ (e.1, !e.2)))

variable (𝒜 Φ κ r hr Ψ ρ₀) in
theorem nodeTripleL_apply (e : x.domain.Flag × Bool) (u : SobolevProduct F 𝒜 r) :
    nodeTripleL 𝒜 Φ κ r hr Ψ ρ₀ e u =
      ((Ψ ((0 : x.GluingParam).endNode hr e)).symm
          (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u ((0 : x.GluingParam).endNode hr e)),
        nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ e u, nodeEndSectionL 𝒜 Φ κ r hr Ψ ρ₀ (e.1, !e.2) u) :=
  (rfl)

/-- **The anchored node norm of the triple at a bubble node is at most `C ‖u‖`**, with the
hypotheses of `GluingParam.NodeSideRegular` at the two sides of a bubble node `e.1` and for
`r ≠ ∞`, `ρ₀ > 0`; and its two maps are continuous and differentiable almost everywhere on the
end. -/
theorem exists_anchoredNodeENorm_nodeTripleL_le [FiniteDimensional ℝ F] (hrt : r ≠ ⊤)
    (hρ₀ : 0 < ρ₀) {e : x.domain.Flag × Bool} (he : e.1 ∉ range x.domain.breakNode)
    (h₁ : NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ e) (h₂ : NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ (e.1, !e.2)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u ∈ sobolevDomain Φ 𝒜 κ r,
      nodeTripleL 𝒜 Φ κ r hr Ψ ρ₀ e u ∈ anchoredNodeSpace F r (1 - 2 / r.toReal) ∧
      anchoredNodeENorm r (1 - 2 / r.toReal) (nodeTripleL 𝒜 Φ κ r hr Ψ ρ₀ e u).1
        (nodeTripleL 𝒜 Φ κ r hr Ψ ρ₀ e u).2.1 (nodeTripleL 𝒜 Φ κ r hr Ψ ρ₀ e u).2.2 ≤
          C * ‖u‖ₑ := by
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁.exists_nodeEndSectionL_le hrt hρ₀
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂.exists_nodeEndSectionL_le hrt hρ₀
  have hnode : (0 : x.GluingParam).endNode hr (e.1, !e.2) = (0 : x.GluingParam).endNode hr e :=
    (0 : x.GluingParam).endNode_rev hr he (congrFun nodeParam_zero e.1)
  refine ⟨C₁ + C₂, by finiteness, fun u hu ↦ ?_⟩
  obtain ⟨hc₁, hd₁, hn₁⟩ := hb₁ u hu
  obtain ⟨hc₂, hd₂, hn₂⟩ := hb₂ u hu
  rw [hnode] at hn₂
  have hle : anchoredNodeENorm r (1 - 2 / r.toReal) (nodeTripleL 𝒜 Φ κ r hr Ψ ρ₀ e u).1
      (nodeTripleL 𝒜 Φ κ r hr Ψ ρ₀ e u).2.1 (nodeTripleL 𝒜 Φ κ r hr Ψ ρ₀ e u).2.2 ≤
        (C₁ + C₂) * ‖u‖ₑ := by
    rw [nodeTripleL_apply, anchoredNodeENorm_eq_anchoredEndENorm_add, add_mul]
    exact add_le_add hn₁ ((weightedJetENorm_le_anchoredEndENorm _ _).trans hn₂)
  exact ⟨mem_anchoredNodeSpace_iff.2 ⟨⟨hc₁, hd₁⟩, ⟨hc₂, hd₂⟩,
    (hle.trans_lt (by finiteness)).ne⟩, hle⟩

variable (hr Ψ ρ₀) in
/-- **The triple at a bubble node**: for a branch `e` over a bubble node at the gluing parameter
`0`, with the hypotheses of `GluingParam.NodeSideRegular` at its two sides, `r ≠ ∞` and `ρ₀ > 0`,
the map that sends `u` in `x.sobolevDomain Φ 𝒜 κ r` to the triple of
`SymplecticGeometry.anchoredNodeSpace F r (1 - 2/r)` made of the value at the node point of the
function with the values of `u`, read in `Ψ`, and of the maps on the ends of `e` and of its
reverse (`GluingParam.nodeTripleL`). It is linear in `u`. -/
def bubbleNodeSectionL [FiniteDimensional ℝ F] (hrt : r ≠ ⊤) (hρ₀ : 0 < ρ₀)
    (e : x.domain.Flag × Bool) (he : e.1 ∉ range x.domain.breakNode)
    (h₁ : NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ e) (h₂ : NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ (e.1, !e.2)) :
    sobolevDomain Φ 𝒜 κ r →ₗ[ℝ] anchoredNodeSpace F r (1 - 2 / r.toReal) :=
  LinearMap.codRestrict _ (nodeTripleL 𝒜 Φ κ r hr Ψ ρ₀ e ∘ₗ (sobolevDomain Φ 𝒜 κ r).subtype) fun u ↦
    ((exists_anchoredNodeENorm_nodeTripleL_le hrt hρ₀ he h₁ h₂).choose_spec.2 u u.property).1

theorem coe_bubbleNodeSectionL_apply [FiniteDimensional ℝ F] (hrt : r ≠ ⊤) (hρ₀ : 0 < ρ₀)
    (e : x.domain.Flag × Bool) (he : e.1 ∉ range x.domain.breakNode)
    (h₁ : NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ e) (h₂ : NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ (e.1, !e.2))
    (u : sobolevDomain Φ 𝒜 κ r) :
    (bubbleNodeSectionL hr Ψ ρ₀ hrt hρ₀ e he h₁ h₂ u : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)) =
      nodeTripleL 𝒜 Φ κ r hr Ψ ρ₀ e u :=
  (rfl)

/-- **The bound at a bubble node**: under the hypotheses of `GluingParam.bubbleNodeSectionL`,
there is `C` such that the anchored node seminorm of the triple of `u` is at most `C ‖u‖` for
every `u` in `x.sobolevDomain Φ 𝒜 κ r`. -/
theorem exists_anchoredNodeSeminorm_bubbleNodeSectionL_le [FiniteDimensional ℝ F] (hrt : r ≠ ⊤)
    (hρ₀ : 0 < ρ₀) (e : x.domain.Flag × Bool) (he : e.1 ∉ range x.domain.breakNode)
    (h₁ : NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ e) (h₂ : NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ (e.1, !e.2)) :
    ∃ C : ℝ, ∀ u : sobolevDomain Φ 𝒜 κ r,
      anchoredNodeSeminorm r (1 - 2 / r.toReal) (bubbleNodeSectionL hr Ψ ρ₀ hrt hρ₀ e he h₁ h₂ u) ≤
        C * ‖u‖ := by
  obtain ⟨C, hC, hb⟩ := exists_anchoredNodeENorm_nodeTripleL_le hrt hρ₀ he h₁ h₂
  refine ⟨C.toReal, fun u ↦ ?_⟩
  rw [anchoredNodeSeminorm_apply, coe_bubbleNodeSectionL_apply, ← Submodule.norm_coe u,
    ← toReal_eNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness) (hb u u.property).2

/-! ### The family over the bubble nodes -/

variable (hr Ψ ρ₀) in
/-- **The family of triples over the bubble nodes**: at the gluing parameter `0` every bubble node
`f` is unsmoothed, and with the hypotheses of `GluingParam.NodeSideRegular` at its two sides
`(f, false)` and `(f, true)`, `r ≠ ∞` and `ρ₀ > 0`, the map that sends `u` in
`x.sobolevDomain Φ 𝒜 κ r` to the family of the triples `GluingParam.bubbleNodeSectionL` at the
branches `(f, false)`, the factor of the bubble nodes of `GluingParam.GluedSectionProduct`. It is
linear in `u`. -/
def bubbleNodeSectionsL [FiniteDimensional ℝ F] (hrt : r ≠ ⊤) (hρ₀ : 0 < ρ₀)
    (hreg : ∀ (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧
      (0 : x.GluingParam).nodeParam f = 0}) (b : Bool), NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ (f.val, b)) :
    sobolevDomain Φ 𝒜 κ r →ₗ[ℝ]
      ({f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ (0 : x.GluingParam).nodeParam f = 0} →
        anchoredNodeSpace F r (1 - 2 / r.toReal)) :=
  LinearMap.pi fun f ↦
    bubbleNodeSectionL hr Ψ ρ₀ hrt hρ₀ (f.val, false) f.property.1 (hreg f false) (hreg f true)

theorem bubbleNodeSectionsL_apply [FiniteDimensional ℝ F] (hrt : r ≠ ⊤) (hρ₀ : 0 < ρ₀)
    (hreg : ∀ (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧
      (0 : x.GluingParam).nodeParam f = 0}) (b : Bool), NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ (f.val, b))
    (u : sobolevDomain Φ 𝒜 κ r)
    (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧
      (0 : x.GluingParam).nodeParam f = 0}) :
    bubbleNodeSectionsL hr Ψ ρ₀ hrt hρ₀ hreg u f =
      bubbleNodeSectionL hr Ψ ρ₀ hrt hρ₀ (f.val, false) f.property.1 (hreg f false)
        (hreg f true) u :=
  (rfl)

/-- **The bound of the bubble-node components**: under the hypotheses of
`GluingParam.bubbleNodeSectionsL`, there is `C` such that the sum over the bubble nodes of the
anchored node seminorms of the family of `u` is at most `C ‖u‖` for every `u` in
`x.sobolevDomain Φ 𝒜 κ r`. -/
theorem exists_sum_anchoredNodeSeminorm_bubbleNodeSectionsL_le [FiniteDimensional ℝ F]
    (hrt : r ≠ ⊤) (hρ₀ : 0 < ρ₀)
    (hreg : ∀ (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧
      (0 : x.GluingParam).nodeParam f = 0}) (b : Bool), NodeSideRegular 𝒜 Φ κ hr Ψ ρ₀ (f.val, b)) :
    ∃ C : ℝ, ∀ u : sobolevDomain Φ 𝒜 κ r,
      ∑ f, anchoredNodeSeminorm r (1 - 2 / r.toReal)
        (bubbleNodeSectionsL hr Ψ ρ₀ hrt hρ₀ hreg u f) ≤ C * ‖u‖ := by
  choose C hC using fun f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧
      (0 : x.GluingParam).nodeParam f = 0} ↦
    exists_anchoredNodeSeminorm_bubbleNodeSectionL_le hrt hρ₀ (f.val, false) f.property.1
      (hreg f false) (hreg f true)
  exact ⟨∑ f, C f, fun u ↦ (Finset.sum_le_sum fun f _ ↦ hC f u).trans_eq
    (Finset.sum_mul _ _ _).symm⟩

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
