/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.GluedNorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Realization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.VectorField

/-!
# Representatives of the weighted domain at the gluing parameter `0`: cores and cylinder ends

Let `x` be a thickened trajectory, with frames `Φ` on its cylinders, bundle atlases `𝒜` on its
spheres, a weight `κ` and an exponent `2 < r`. An element `u = (ζ, ξ, c, ė)` of the domain
`x.sobolevDomain Φ 𝒜 κ r` of its weighted realization gives, at the gluing parameter `0`, a family
of representatives in `GluingParam.GluedSectionProduct` (`Gluing/GluedNorm.lean`), the product
over the pieces of the glued domain of the spaces that measure them:

* on the core of each sphere `a`, the Sobolev section `ξ a`;
* on the core of each cylinder `i`, the element `ζ i` of `W1p F r`;
* on the necks and ends of each cylinder of the glued domain, counted through the first cylinder
  `i` of its run, again `ζ i`: at the parameter `0` no break is glued, every run is one cylinder,
  and the glued weight is `κ` itself;
* on the necks of the smoothed bubble nodes, nothing: at the parameter `0` no bubble node is
  smoothed, so this factor has no index.

The last factor, that of the bubble nodes that are not smoothed, is a parameter `N` of the map
`GluingParam.sobolevDomainZeroRepL` defined here: its construction needs the change of frame at
the nodes, which is not made in this file.

This file proves that the components above are representatives of any function `ξ` on the glued
domain whose values at the points of the spheres and of the cylinders are those of `u`, read in
`E` by `ThickenedTrajectory.sobolevEvalL`. The relations are those that the read-back lemmas of
`Gluing/SphereCore.lean` take on the sphere cores, and on the cylinders the general lemmas
`TauCeti.CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq_subtype` (cores) and
`TauCeti.CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq` (necks and ends). On a cylinder
core the component is the read-back `GluingParam.cylinderCoreSection` in the frame `Φ i` times the
weight `e^{κ}` of `x.sobolevDomain`, a function defined on the core only; so two
components that read back the same section have the same seminorm on the core, by
`GluingParam.w1pRestrictSeminorm_cylinderCore_eq_of_sobolevEvalL`. The file also proves that the
seminorms of these pieces are at most a constant times `‖u‖`, the constant depending only on the
number of spheres and of cylinders of `x.domain`.

Such a `ξ` exists for `u` in `x.sobolevDomain Φ 𝒜 κ r`: through the identification
`GluingParam.glueDomainZeroIso` of the glued domain at `0` with `x.domain`, under which
`TrajectoryDomain.glueIncl` is the quotient map of `x.domain`, take at each point of the glued
curve the value of `u` at a point of the normalization over it. Over the punctured domain this
does not depend on the point, since the values of `u` at the two points of a node agree, as in
`ThickenedTrajectory.sobolevVectorFieldL`. This is `GluingParam.sobolevGluedFieldZeroL`, with
which the relations above hold with no hypothesis on `ξ`.

## Main definitions

* `GluingParam.sobolevDomainZeroRepL`: the family of representatives of an element of
  `x.sobolevDomain Φ 𝒜 κ r` at the gluing parameter `0`, with a given component `N u` at the bubble
  nodes; it is linear in `u`.
* `GluingParam.sobolevGluedFieldZeroL`: a function on the glued domain at the gluing parameter `0`,
  linear in `u`, whose values at the points of the punctured domain of `x.domain` are those of `u`
  when `u` lies in `x.sobolevDomain Φ 𝒜 κ r`.

## Main results

* `GluingParam.toSection_eq_coreSection_of_sobolevEvalL`,
  `GluingParam.fst_ae_eq_cylinderCoreSection_of_sobolevEvalL` and
  `GluingParam.fst_ae_eq_glueCylinderSection_of_sobolevEvalL`: the components agree with the
  read-backs on the cores and on the necks and ends.
* `GluingParam.toSection_eq_coreSection_sobolevGluedFieldZeroL`,
  `GluingParam.fst_ae_eq_cylinderCoreSection_sobolevGluedFieldZeroL` and
  `GluingParam.fst_ae_eq_glueCylinderSection_sobolevGluedFieldZeroL`: the same for the function
  `GluingParam.sobolevGluedFieldZeroL`, with no hypothesis on `ξ`.
* `GluingParam.w1pRestrictSeminorm_cylinderCore_eq_of_sobolevEvalL`: the seminorm of a cylinder
  component on the core of the cylinder depends only on the section that it reads back.
* `GluingParam.gluedSectionSeminorm_sobolevDomainZeroRepL_le`: the seminorm of the glued domain of
  the family is at most `C ‖u‖` plus the seminorms of the components `N u` at the bubble nodes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open MeasureTheory Set TauCeti Bundle
open StripSobolev (stripMeasure)
open scoped ENNReal NNReal Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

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
  (Φ : ∀ i, x.CylinderFrame i F)
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (κ : ℝ → ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (2 < r)]

namespace GluingParam

/-! ### The family of representatives -/

variable (F) (δ ρ₀ : ℝ)

open Classical in
/-- **The family of representatives of an element of the weighted domain at the gluing parameter
`0`**: for `u = (ζ, ξ, c, ė)` in `x.sobolevDomain Φ 𝒜 κ r`, the family `(ξ, ζ, ζ', 0, N u)` of
`GluingParam.GluedSectionProduct` of the parameter `0`, made of the Sobolev section `ξ a` on the
core of each sphere `a`, of `ζ i` on the core of each cylinder `i`, of `ζ' i = ζ i` on the necks
and ends of the glued cylinder of each first cylinder `i` of a run, of `0` on the necks of the
smoothed bubble nodes, of which there are none (`GluingParam.isEmpty_smoothedBubbleNode_zero`),
and of the given `N u` at the bubble nodes. It is linear in `u`. -/
def sobolevDomainZeroRepL
    (N : sobolevDomain Φ 𝒜 κ r →ₗ[ℝ]
      ({f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ (0 : x.GluingParam).nodeParam f = 0} →
        anchoredNodeSpace F r δ)) :
    sobolevDomain Φ 𝒜 κ r →ₗ[ℝ] (0 : x.GluingParam).GluedSectionProduct F 𝒜 r δ ρ₀ :=
  (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ (sobolevDomain Φ 𝒜 κ r).subtype).prod
    ((LinearMap.fst ℝ _ _ ∘ₗ (sobolevDomain Φ 𝒜 κ r).subtype).prod
      ((LinearMap.pi fun i ↦ LinearMap.proj i.val ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ
        (sobolevDomain Φ 𝒜 κ r).subtype).prod (LinearMap.prod 0 N)))

variable {Φ 𝒜 κ r F δ ρ₀}

open Classical in
@[simp]
theorem sobolevDomainZeroRepL_apply
    (N : sobolevDomain Φ 𝒜 κ r →ₗ[ℝ]
      ({f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ (0 : x.GluingParam).nodeParam f = 0} →
        anchoredNodeSpace F r δ)) (u : sobolevDomain Φ 𝒜 κ r) :
    sobolevDomainZeroRepL F Φ 𝒜 κ r δ ρ₀ N u =
      ((u : SobolevProduct F 𝒜 r).2.1, (u : SobolevProduct F 𝒜 r).1,
        fun i ↦ (u : SobolevProduct F 𝒜 r).1 i.val, 0, N u) :=
  (rfl)

/-- **At the gluing parameter `0` no bubble node is smoothed**: every flag has
`nodeParam = 0` (`GluingParam.nodeParam_zero`), so the factor of the bubble necks of
`GluingParam.GluedSectionProduct` has no index. -/
instance isEmpty_smoothedBubbleNode_zero :
    IsEmpty {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧
      (0 : x.GluingParam).nodeParam f ≠ 0} :=
  ⟨fun f ↦ f.property.2 (congrFun nodeParam_zero f.val)⟩

/-! ### The components are representatives -/

variable (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)
  {ξ : NodalGluing.GluedCurve ((0 : x.GluingParam).glueDomain hr).data → E}

/-- **On the core of a sphere, the sphere component reads back the section**: let `ξ` be a
function on the glued domain of the parameter `0` whose value at each point `z` of the core of
the sphere `a`, in `x.domain`, is the value of `u` there (`ThickenedTrajectory.sobolevEvalL`).
Then at each point of the core the continuous representative of the sphere component `u.2.1 a`
is the read-back of `ξ` (`GluingParam.coreSection`), carried to the fibre by the inverse of the
identification of the fibre with `E`. This is the relation of
`GluingParam.sphereCoreSeminorm_congr_coreSection`, whose other hypothesis, that `u.2.1 a` is
represented by its continuous representative, is
`TauCeti.SobolevSection.chartValueL_ae_eq_coord_toSection`. -/
theorem toSection_eq_coreSection_of_sobolevEvalL {u : SobolevProduct F 𝒜 r}
    (a : {a : x.domain.V // a ∉ range x.domain.cylinders})
    (hξ : ∀ z ∈ x.domain.core ρ₀ a.val,
      ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg ⟨a.val, z⟩) =
        sobolevEvalL Φ 𝒜 κ r ⟨a.val, z⟩ u)
    (z : (0 : x.GluingParam).deformDomain.core ρ₀ a.val) :
    SobolevSection.toSection (u.2.1 a) (z : OnePoint ℂ) =
      ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFiberEquivModel
          (f a) (z : OnePoint ℂ)).symm ((0 : x.GluingParam).coreSection hr ρ₀ a.val ξ z) := by
  have hz : (z : OnePoint ℂ) ∈ x.domain.core ρ₀ a.val :=
    core_deformDomain_zero ρ₀ a.val ▸ z.property
  rw [coreSection_apply, coreIncl_def, hξ z hz, sobolevEvalL_of_notMem_range Φ 𝒜 κ r a.property,
    ContinuousLinearEquiv.symm_apply_apply]

/-- **On the core of a cylinder, the cylinder component reads back the section**: let `ξ` be a
function on the glued domain of the parameter `0` whose value at each point `e^{2π(s + i t)}` of
the cylinder `i` is the value of `u` there (`ThickenedTrajectory.sobolevEvalL`). Then, almost
everywhere on the core of the cylinder, the cylinder component `u.1 i` is the read-back of `ξ`
(`GluingParam.cylinderCoreSection`) read in the frame `Φ i` with the weight `e^{κ}`, the weight of
`x.sobolevDomain`. -/
theorem fst_ae_eq_cylinderCoreSection_of_sobolevEvalL {u : SobolevProduct F 𝒜 r} (hrt : r ≠ ⊤)
    (i : Fin (x.domain.length + 1))
    (hξ : ∀ q : ℝ × ℝ, ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ⟨x.domain.cylinders i,
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) =
      sobolevEvalL Φ 𝒜 κ r ⟨x.domain.cylinders i,
        ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ u) :
    ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).cylinderCore ρ₀ i),
      ∀ hq : q ∈ (0 : x.GluingParam).cylinderCore ρ₀ i,
        ((u.1 i : Lp (F × F × F) r stripMeasure) q).1 = Real.exp (κ q.1) •
          ((Φ i).toEquiv q).symm ((0 : x.GluingParam).cylinderCoreSection hr ρ₀ i ξ ⟨q, hq⟩) := by
  filter_upwards [ae_restrict_of_ae
    (CylinderSobolev.fst_ae_eq_continuousValue Fact.out hrt (u.1 i))] with q hq' hq
  rw [hq', cylinderCoreSection_apply, coreSection_apply, coreIncl_def, coe_cylinderCorePoint,
    hξ, sobolevEvalL_cylinderExp, ← CylinderFrame.inverse_apply,
    CylinderFrame.exp_smul_inverse_weightedEvalL]

/-- **The seminorm of the core of a cylinder measures the section**: if the cylinder components
`u.1 i` and `u'.1 i` of two elements `u`, `u'` of the product both give, through
`ThickenedTrajectory.sobolevEvalL`, the values of one function `ξ` on the glued domain of the
parameter `0` at the points of the cylinder `i`, then they have the same `W^{1,r}` seminorm on the
core of the cylinder. This is
`TauCeti.CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq_subtype` applied to
`GluingParam.fst_ae_eq_cylinderCoreSection_of_sobolevEvalL`, with the read-back in the frame `Φ i`
weighted by `e^{κ}` as the function on the core. -/
theorem w1pRestrictSeminorm_cylinderCore_eq_of_sobolevEvalL {u u' : SobolevProduct F 𝒜 r}
    (hrt : r ≠ ⊤) (i : Fin (x.domain.length + 1))
    (hξ : ∀ q : ℝ × ℝ, ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ⟨x.domain.cylinders i,
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) =
      sobolevEvalL Φ 𝒜 κ r ⟨x.domain.cylinders i,
        ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ u)
    (hξ' : ∀ q : ℝ × ℝ, ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ⟨x.domain.cylinders i,
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) =
      sobolevEvalL Φ 𝒜 κ r ⟨x.domain.cylinders i,
        ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ u') :
    CylinderSobolev.W1p.restrictSeminorm F r ((0 : x.GluingParam).cylinderCore ρ₀ i) (u.1 i) =
      CylinderSobolev.W1p.restrictSeminorm F r ((0 : x.GluingParam).cylinderCore ρ₀ i)
        (u'.1 i) :=
  CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq_subtype
    ((0 : x.GluingParam).measurableSet_cylinderCore ρ₀ i).nullMeasurableSet (φ := fun q ↦
      Real.exp (κ q.val.1) • ((Φ i).toEquiv q).symm
        ((0 : x.GluingParam).cylinderCoreSection hr ρ₀ i ξ q))
    (fst_ae_eq_cylinderCoreSection_of_sobolevEvalL hr hrt i hξ)
    (fst_ae_eq_cylinderCoreSection_of_sobolevEvalL hr hrt i hξ')

/-- **On the necks and ends of a cylinder, the cylinder component reads back the section**: let
`ξ` be a function on the glued domain of the parameter `0` whose value at each point
`e^{2π(s + i t)}` of the cylinder `i` is the value of `u` there
(`ThickenedTrajectory.sobolevEvalL`). Then, almost everywhere on the necks and ends of the glued
cylinder of `i`, the cylinder component `u.1 i` is the read-back of `ξ`
(`GluingParam.glueCylinderSection`) read in the frame `Φ i` with the glued weight of `κ`, of any
width `ε`, so that the seminorm on the ends depends only on `ξ`, by
`TauCeti.CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq`. At the parameter `0`
the glued weight is `κ` (`TrajectoryDomain.glueWeight_of_eq_zero`). -/
theorem fst_ae_eq_glueCylinderSection_of_sobolevEvalL {u : SobolevProduct F 𝒜 r} (hrt : r ≠ ⊤)
    (i : Fin (x.domain.length + 1)) (ε : ℝ)
    (hξ : ∀ q : ℝ × ℝ, ξ (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg
        ⟨x.domain.cylinders i,
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩) =
      sobolevEvalL Φ 𝒜 κ r ⟨x.domain.cylinders i,
        ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ u) :
    ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).glueCylinderEnds ρ₀ i),
      ((u.1 i : Lp (F × F × F) r stripMeasure) q).1 =
        Real.exp ((0 : x.GluingParam).deformDomain.glueWeight (0 : x.GluingParam).glueBreakParam
          (0 : x.GluingParam).nodeParam κ ε ((0 : x.GluingParam).cylinderClass i) q.1) •
          ((Φ i).toEquiv q).symm ((0 : x.GluingParam).glueCylinderSection hr i ξ q) := by
  filter_upwards [ae_restrict_of_ae
    (CylinderSobolev.fst_ae_eq_continuousValue Fact.out hrt (u.1 i))] with q hq'
  rw [TrajectoryDomain.glueWeight_of_eq_zero glueBreakParam_zero nodeParam_zero,
    glueCylinderSection_zero_apply, hξ, sobolevEvalL_cylinderExp, ← CylinderFrame.inverse_apply,
    CylinderFrame.exp_smul_inverse_weightedEvalL, hq']

/-! ### A function on the glued domain with the values of `u` -/

variable (Φ 𝒜 κ r) in
/-- **A function on the glued domain of the parameter `0` with the values of `u`**: the continuous
linear map that sends `u` in `SobolevProduct F 𝒜 r` to the function on the glued curve of the
glued domain of the parameter `0` whose value at a point `p` is `sobolevEvalL Φ 𝒜 κ r` of `u` at a
point of the normalization of `x.domain` over the image of `p` under
`GluingParam.glueDomainZeroIso`. For `u` in `x.sobolevDomain Φ 𝒜 κ r`, its value at the image
under `TrajectoryDomain.glueIncl` of a point of the punctured domain is the value of `u` there
(`GluingParam.sobolevGluedFieldZeroL_glueIncl`). -/
def sobolevGluedFieldZeroL :
    SobolevProduct F 𝒜 r →L[ℝ]
      (NodalGluing.GluedCurve ((0 : x.GluingParam).glueDomain hr).data → E) :=
  ContinuousLinearMap.pi fun p ↦
    sobolevEvalL Φ 𝒜 κ r ((glueDomainZeroIso hr).toIso.gluedCurveHomeomorph p).out

theorem sobolevGluedFieldZeroL_apply (u : SobolevProduct F 𝒜 r)
    (p : NodalGluing.GluedCurve ((0 : x.GluingParam).glueDomain hr).data) :
    sobolevGluedFieldZeroL Φ 𝒜 κ r hr u p =
      sobolevEvalL Φ 𝒜 κ r ((glueDomainZeroIso hr).toIso.gluedCurveHomeomorph p).out u :=
  (rfl)

/-- **The function on the glued domain has the values of `u`**: for `u` in
`x.sobolevDomain Φ 𝒜 κ r` and a point `p` of the normalization of `x.domain` whose class lies in
the punctured domain, the value of `GluingParam.sobolevGluedFieldZeroL` of `u` at the image of `p`
under `TrajectoryDomain.glueIncl` is `sobolevEvalL Φ 𝒜 κ r p u`. The class of `p` has other points
only at the nodes, where the values of `u` agree
(`ThickenedTrajectory.sobolevEvalL_eq_of_mk_eq`). -/
theorem sobolevGluedFieldZeroL_glueIncl {u : SobolevProduct F 𝒜 r}
    (hu : u ∈ sobolevDomain Φ 𝒜 κ r) {p : Σ _ : x.domain.V, OnePoint ℂ}
    (hp : Quotient.mk (NodalGluing.gluedRelSetoid x.domain.data) p ∈ x.domain.punctured) :
    sobolevGluedFieldZeroL Φ 𝒜 κ r hr u
        (TrajectoryDomain.glueIncl hr (0 : x.GluingParam).glueBreakParam_nonneg p) =
      sobolevEvalL Φ 𝒜 κ r p u := by
  have hmk := gluedCurveHomeomorph_glueDomainZeroIso_glueIncl hr p
  refine (sobolevGluedFieldZeroL_apply hr u _).trans (sobolevEvalL_eq_of_mk_eq hu ?_ ?_) <;>
    rw [Quotient.out_eq, hmk]
  exact hp

/-- **On the core of a sphere, the sphere component reads back the function with the values of
`u`**: `GluingParam.toSection_eq_coreSection_of_sobolevEvalL` for the function
`GluingParam.sobolevGluedFieldZeroL` of `u` in `x.sobolevDomain Φ 𝒜 κ r`. -/
theorem toSection_eq_coreSection_sobolevGluedFieldZeroL {u : SobolevProduct F 𝒜 r}
    (hu : u ∈ sobolevDomain Φ 𝒜 κ r) (a : {a : x.domain.V // a ∉ range x.domain.cylinders})
    (z : (0 : x.GluingParam).deformDomain.core ρ₀ a.val) :
    SobolevSection.toSection (u.2.1 a) (z : OnePoint ℂ) =
      ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFiberEquivModel
          (f a) (z : OnePoint ℂ)).symm
        ((0 : x.GluingParam).coreSection hr ρ₀ a.val (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u) z) :=
  toSection_eq_coreSection_of_sobolevEvalL hr a (fun w _ ↦ sobolevGluedFieldZeroL_glueIncl hr hu
    (x.domain.mk_mem_punctured_of_notMem_range a.property w)) z

/-- **On the core of a cylinder, the cylinder component reads back the function with the values of
`u`**: `GluingParam.fst_ae_eq_cylinderCoreSection_of_sobolevEvalL` for the function
`GluingParam.sobolevGluedFieldZeroL` of `u` in `x.sobolevDomain Φ 𝒜 κ r`. -/
theorem fst_ae_eq_cylinderCoreSection_sobolevGluedFieldZeroL {u : SobolevProduct F 𝒜 r}
    (hu : u ∈ sobolevDomain Φ 𝒜 κ r) (hrt : r ≠ ⊤) (i : Fin (x.domain.length + 1)) :
    ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).cylinderCore ρ₀ i),
      ∀ hq : q ∈ (0 : x.GluingParam).cylinderCore ρ₀ i,
        ((u.1 i : Lp (F × F × F) r stripMeasure) q).1 = Real.exp (κ q.1) •
          ((Φ i).toEquiv q).symm ((0 : x.GluingParam).cylinderCoreSection hr ρ₀ i
            (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u) ⟨q, hq⟩) :=
  fst_ae_eq_cylinderCoreSection_of_sobolevEvalL hr hrt i fun _ ↦
    sobolevGluedFieldZeroL_glueIncl hr hu
      (x.domain.mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _))

/-- **On the necks and ends of a cylinder, the cylinder component reads back the function with the
values of `u`**: `GluingParam.fst_ae_eq_glueCylinderSection_of_sobolevEvalL` for the function
`GluingParam.sobolevGluedFieldZeroL` of `u` in `x.sobolevDomain Φ 𝒜 κ r`. -/
theorem fst_ae_eq_glueCylinderSection_sobolevGluedFieldZeroL {u : SobolevProduct F 𝒜 r}
    (hu : u ∈ sobolevDomain Φ 𝒜 κ r) (hrt : r ≠ ⊤) (i : Fin (x.domain.length + 1)) (ε : ℝ) :
    ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).glueCylinderEnds ρ₀ i),
      ((u.1 i : Lp (F × F × F) r stripMeasure) q).1 =
        Real.exp ((0 : x.GluingParam).deformDomain.glueWeight (0 : x.GluingParam).glueBreakParam
          (0 : x.GluingParam).nodeParam κ ε ((0 : x.GluingParam).cylinderClass i) q.1) •
          ((Φ i).toEquiv q).symm ((0 : x.GluingParam).glueCylinderSection hr i
            (sobolevGluedFieldZeroL Φ 𝒜 κ r hr u) q) :=
  fst_ae_eq_glueCylinderSection_of_sobolevEvalL hr hrt i ε fun _ ↦
    sobolevGluedFieldZeroL_glueIncl hr hu
      (x.domain.mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _))

/-! ### The bound -/

open Classical in
/-- **The seminorm of the glued domain of the family of representatives at the parameter `0` is
at most a constant times the norm**: for `u` in `x.sobolevDomain Φ 𝒜 κ r`, the seminorm of the
glued domain of `GluingParam.sobolevDomainZeroRepL … N u` is at most `C ‖u‖` plus the anchored node
seminorms of the components `N u f` at the bubble nodes, with `C` the number of spheres of
`x.domain` plus twice its number of cylinders: each sphere core and each cylinder core is
measured once, and each glued cylinder, of which there are at most as many as cylinders, once
on its necks and ends. -/
theorem gluedSectionSeminorm_sobolevDomainZeroRepL_le
    (N : sobolevDomain Φ 𝒜 κ r →ₗ[ℝ]
      ({f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ (0 : x.GluingParam).nodeParam f = 0} →
        anchoredNodeSpace F r δ)) (u : sobolevDomain Φ 𝒜 κ r) :
    (0 : x.GluingParam).gluedSectionSeminorm F 𝒜 r δ ρ₀ (sobolevDomainZeroRepL F Φ 𝒜 κ r δ ρ₀ N u) ≤
      (Fintype.card {a : x.domain.V // a ∉ range x.domain.cylinders} +
          2 * (x.domain.length + 1) : ℝ) * ‖u‖ +
        ∑ f, anchoredNodeSeminorm r δ (N u f) := by
  set v : SobolevProduct F 𝒜 r := u.val
  have hv : ‖v‖ = ‖u‖ := Submodule.norm_coe u
  have h₁ : ∑ a, (0 : x.GluingParam).sphereCoreSeminorm (𝒜 a) r ρ₀ a.val (v.2.1 a) ≤
      Fintype.card {a : x.domain.V // a ∉ range x.domain.cylinders} * ‖u‖ := by
    refine (Finset.sum_le_sum fun a _ ↦ ((0 : x.GluingParam).sphereCoreSeminorm_le_norm
      (𝒜 a) r ρ₀ a.val (v.2.1 a)).trans ((norm_le_pi_norm v.2.1 a).trans
        ((norm_fst_le v.2).trans (norm_snd_le v)))).trans_eq ?_
    simp [hv]
  have h₂ : ∑ i, CylinderSobolev.W1p.restrictSeminorm F r
      ((0 : x.GluingParam).cylinderCore ρ₀ i) (v.1 i) ≤ (x.domain.length + 1) * ‖u‖ := by
    refine (Finset.sum_le_sum fun i _ ↦ (CylinderSobolev.W1p.restrictSeminorm_le_norm _
      (v.1 i)).trans ((norm_le_pi_norm v.1 i).trans (norm_fst_le v))).trans_eq ?_
    simp [hv]
  have h₃ : ∑ i : {i : Fin (x.domain.length + 1) // (0 : x.GluingParam).deformCylinderIndex i =
        (0 : x.GluingParam).deformDomain.glueRunStart (0 : x.GluingParam).glueBreakParam
          (0 : x.GluingParam).nodeParam ((0 : x.GluingParam).cylinderClass i)},
      CylinderSobolev.W1p.restrictSeminorm F r
        ((0 : x.GluingParam).glueCylinderEnds ρ₀ i.val) (v.1 i.val) ≤
        (x.domain.length + 1) * ‖u‖ := by
    refine (Finset.sum_le_sum (g := fun _ ↦ ‖u‖) fun i _ ↦ ?_).trans ?_
    · rw [← hv]
      exact (CylinderSobolev.W1p.restrictSeminorm_le_norm _ _).trans
        ((norm_le_pi_norm v.1 i.val).trans (norm_fst_le v))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    gcongr
    exact_mod_cast (Fintype.card_le_of_injective _ Subtype.val_injective).trans
      (Fintype.card_fin _).le
  rw [gluedSectionSeminorm_apply, sobolevDomainZeroRepL_apply]
  simp only [Fintype.sum_empty, add_zero]
  refine add_le_add_left ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)) _

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
