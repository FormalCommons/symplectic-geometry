/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.ZeroRepresentative

/-!
# Representatives of the weighted codomain at the gluing parameter `0`: cores and cylinder ends

Let `x` be a thickened trajectory, with frames `Φ` on its cylinders, bundle atlases `𝒜` on its
spheres, a weight `κ` and an exponent `2 < r`. An element `η = (f, θ)` of the codomain
`(∀ i, Lp F r stripMeasure) × (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0)` of the weighted
realization `x.sobolevL Φ 𝒜 κ r` gives, at the gluing parameter `0`, a family of representatives
in `GluingParam.GluedFormProduct` (`Gluing/GluedNorm.lean`), the product over the pieces of the
glued domain of the spaces that measure `(0,1)`-forms:

* on the core of each sphere `a`, the Sobolev `(0,1)`-form `θ a`: at the parameter `0` the core
  is that of `x.domain` (`GluingParam.core_deformDomain_zero`);
* on the core of each cylinder `i`, the element `f i` of `Lp F r stripMeasure`;
* on the necks and ends of each cylinder of the glued domain, counted through the first cylinder
  `i` of its run, again `f i`: at the parameter `0` no break is glued, every run is one cylinder,
  and the glued weight is `κ` itself (`TrajectoryDomain.glueWeight_of_eq_zero`);
* on the necks of the smoothed bubble nodes, nothing: at the parameter `0` no bubble node is
  smoothed, so this factor has no index (`GluingParam.isEmpty_smoothedBubbleNode_zero`).

This is the analogue for `(0,1)`-forms of `Gluing/ZeroRepresentative.lean`, and follows its
layout. As there, the last factor, that of the bubble nodes that are not smoothed, is a
parameter `N` of the map `GluingParam.sobolevCodomainZeroRepL` defined here, since its
construction needs a change of frame at the nodes.

The components on the sphere cores and on the cylinder cores are components of `η` itself, so
a relation of `η` with the read-backs `GluingParam.coreForm` and `GluingParam.cylinderCoreForm`
of a one-form of the glued domain is one of these components, as
`GluingParam.sphereCoreFormSeminorm_congr_coreForm` and
`GluingParam.lpRestrictSeminorm_cylinderCore_eq_of_cylinderCoreForm` take it. As in
`Gluing/ZeroRepresentative.lean`, `f i` carries the weight `e^{κ}` of the codomain, while the
second of these lemmas reads the core without weight; two components with the same weighted
relation still have the same seminorm, by `MeasureTheory.Lp.restrictSeminorm_eq_of_ae_eq`. On
the necks and ends, `GluingParam.ae_eq_glueCylinderForm_zero_of_coreClass` turns the relation of
`f i` with a one-form `ζ` of the glued domain, read in the class of the cylinder `i`, into the
relation with the read-back `GluingParam.glueCylinderForm` and the glued weight that
`GluingParam.lpRestrictSeminorm_glueCylinderEnds_eq_of_glueCylinderForm` takes.

## Main definitions

* `GluingParam.sobolevCodomainZeroRepL`: the family of representatives of an element of the
  codomain of `x.sobolevL Φ 𝒜 κ r` at the gluing parameter `0`, with a given component `N η` at
  the bubble nodes; it is linear in `η`.

## Main results

* `GluingParam.ae_eq_glueCylinderForm_zero_of_coreClass`: on the necks and ends at the parameter
  `0`, the relation with the read-back of a one-form in the class of the cylinder is the relation
  with its read-back `glueCylinderForm`, weighted by the glued weight.
* `GluingParam.gluedFormSeminorm_sobolevCodomainZeroRepL_le`: the seminorm of the glued domain of
  the family is at most `∑ a, ‖θ a‖ + 2 (ℓ + 1) ‖f‖`, with `ℓ + 1` the number of cylinders, plus
  the seminorms of the components `N η` at the bubble nodes. The bound is stated through the norms
  of the components, since the search for the norm of the product over the spheres of
  `zeroOneSobolevSections` does not end within the default limits; each of them is at most the
  norm of `η`.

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

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (r : ℝ≥0∞) [Fact (1 ≤ r)]

namespace GluingParam

/-! ### The family of representatives -/

variable (F) (δ ρ₀ : ℝ)

open Classical in
/-- **The family of representatives of an element of the weighted codomain at the gluing
parameter `0`**: for `η = (f, θ)` in the codomain of `x.sobolevL Φ 𝒜 κ r`, the family
`(θ, f, f', 0, N η)` of `GluingParam.GluedFormProduct` of the parameter `0`, made of the
`(0,1)`-form `θ a` on the core of each sphere `a`, of `f i` on the core of each cylinder `i`, of
`f' i = f i` on the necks and ends of the glued cylinder of each first cylinder `i` of a run, of
`0` on the necks of the smoothed bubble nodes, of which there are none
(`GluingParam.isEmpty_smoothedBubbleNode_zero`), and of the given `N η` at the bubble nodes. It is
linear in `η`. -/
def sobolevCodomainZeroRepL
    (N : ((∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0)) →ₗ[ℝ]
      ({f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ (0 : x.GluingParam).nodeParam f = 0} →
        endFormSpace F r δ × endFormSpace F r δ)) :
    ((∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0)) →ₗ[ℝ]
      (0 : x.GluingParam).GluedFormProduct F 𝒜 r δ ρ₀ :=
  LinearMap.snd ℝ _ _ |>.prod <| LinearMap.fst ℝ _ _ |>.prod <|
    (LinearMap.pi fun i ↦ LinearMap.proj i.val ∘ₗ LinearMap.fst ℝ _ _).prod (LinearMap.prod 0 N)

variable {𝒜 r F δ ρ₀}

open Classical in
@[simp]
theorem sobolevCodomainZeroRepL_apply
    (N : ((∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0)) →ₗ[ℝ]
      ({f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ (0 : x.GluingParam).nodeParam f = 0} →
        endFormSpace F r δ × endFormSpace F r δ))
    (η : (∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0)) :
    sobolevCodomainZeroRepL F 𝒜 r δ ρ₀ N η = (η.2, η.1, fun i ↦ η.1 i.val, 0, N η) :=
  (rfl)

/-! ### The necks and ends -/

variable (hr : ∃ r, (0 : x.GluingParam).deformDomain.NeckDiscs
    (0 : x.GluingParam).deformDomain.centeredCoord (0 : x.GluingParam).deformDomain.specialVector
    ((0 : x.GluingParam).deformDomain.glueParam (0 : x.GluingParam).glueBreakParam
      (0 : x.GluingParam).nodeParam) r)

omit [Fact (1 ≤ r)] in
/-- **On the necks and ends at the gluing parameter `0`, the read-back in the class of the
cylinder is the read-back `glueCylinderForm`**: let `ζ` be a one-form of the glued domain of the
parameter `0` with values in `E`, and let `f` agree almost everywhere on the necks and ends of
the glued cylinder of `i` with `q ↦ e^{κ(q.1)} (Φ q)⁻¹ (ζ (∂_s))`, the value on `∂_s` of `ζ` in
the class `GluingParam.coreClass` of the cylinder `i` at the point `e^{2π(s + i t)}`, read in the
frame `Φ` and weighted by `κ`. Then `f` agrees almost everywhere there with the read-back
`GluingParam.glueCylinderForm` of `ζ`, weighted by the glued weight of `κ` of any width `ε`: this
is the relation of `GluingParam.lpRestrictSeminorm_glueCylinderEnds_eq_of_glueCylinderForm`. At
the parameter `0` the glued weight is `κ` (`TrajectoryDomain.glueWeight_of_eq_zero`). -/
theorem ae_eq_glueCylinderForm_zero_of_coreClass {ρ₀ : ℝ} {κ : ℝ → ℝ}
    {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F) (ε : ℝ)
    {ζ : ∀ (_ : ((0 : x.GluingParam).glueDomain hr).V) (z : OnePoint ℂ),
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E} {f : Lp F r stripMeasure}
    (hf : ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).glueCylinderEnds ρ₀ i),
      f q = Real.exp (κ q.1) • (Φ.toEquiv q).symm
        (ζ ((0 : x.GluingParam).coreClass hr (x.domain.cylinders i))
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
          (OnePoint.cylinderExpDeriv q (1, 0)))) :
    ∀ᵐ q ∂stripMeasure.restrict ((0 : x.GluingParam).glueCylinderEnds ρ₀ i),
      f q = Real.exp ((0 : x.GluingParam).deformDomain.glueWeight
          (0 : x.GluingParam).glueBreakParam (0 : x.GluingParam).nodeParam κ ε
          ((0 : x.GluingParam).cylinderClass i) q.1) •
        (Φ.toEquiv q).symm ((0 : x.GluingParam).glueCylinderForm hr i ζ q (1, 0)) := by
  filter_upwards [hf] with q hq
  rw [TrajectoryDomain.glueWeight_of_eq_zero glueBreakParam_zero nodeParam_zero,
    glueCylinderForm_apply_eq_coreClass, hq]

/-! ### The bound -/

/-- **The seminorm of the glued domain of the family of representatives at the parameter `0` is
bounded by the norms of the components**: for `η = (f, θ)` in the codomain of
`x.sobolevL Φ 𝒜 κ r`, the seminorm of the glued domain on `(0,1)`-forms of
`GluingParam.sobolevCodomainZeroRepL … N η` is at most the sum of the norms `‖θ a‖` over the
spheres, plus `2 (ℓ + 1) ‖f‖`, with `ℓ + 1` the number of cylinders of `x.domain`, plus the
weighted end seminorms of the two components of each `N η e` at the bubble nodes: each sphere
core and each cylinder core is measured once, and each glued cylinder, of which there are at
most as many as cylinders, once on its necks and ends. -/
theorem gluedFormSeminorm_sobolevCodomainZeroRepL_le
    (N : ((∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0)) →ₗ[ℝ]
      ({f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ (0 : x.GluingParam).nodeParam f = 0} →
        endFormSpace F r δ × endFormSpace F r δ))
    (η : (∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) ×
        (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0)) :
    (0 : x.GluingParam).gluedFormSeminorm F 𝒜 r δ ρ₀ (sobolevCodomainZeroRepL F 𝒜 r δ ρ₀ N η) ≤
      ∑ a, ‖η.2 a‖ + 2 * (x.domain.length + 1) * ‖η.1‖ +
        ∑ e, (endFormSeminorm r δ (N η e).1 + endFormSeminorm r δ (N η e).2) := by
  classical
  have h₁ : ∑ a, (0 : x.GluingParam).sphereCoreFormSeminorm (𝒜 a) r ρ₀ a.val (η.2 a) ≤
      ∑ a, ‖η.2 a‖ :=
    Finset.sum_le_sum fun a _ ↦ (0 : x.GluingParam).sphereCoreFormSeminorm_le_norm
      (𝒜 a) r ρ₀ a.val (η.2 a)
  have h₂ : ∑ i, Lp.restrictSeminorm ℝ ((0 : x.GluingParam).cylinderCore ρ₀ i) (η.1 i) ≤
      (x.domain.length + 1) * ‖η.1‖ := by
    refine (Finset.sum_le_sum fun i _ ↦ (Lp.restrictSeminorm_le_norm ℝ _
      (η.1 i)).trans (norm_le_pi_norm η.1 i)).trans_eq ?_
    simp
  have h₃ : ∑ i : {i : Fin (x.domain.length + 1) // (0 : x.GluingParam).deformCylinderIndex i =
        (0 : x.GluingParam).deformDomain.glueRunStart (0 : x.GluingParam).glueBreakParam
          (0 : x.GluingParam).nodeParam ((0 : x.GluingParam).cylinderClass i)},
      Lp.restrictSeminorm ℝ ((0 : x.GluingParam).glueCylinderEnds ρ₀ i.val) (η.1 i.val) ≤
        (x.domain.length + 1) * ‖η.1‖ := by
    refine (Finset.sum_le_sum (g := fun _ ↦ ‖η.1‖) fun i _ ↦
      (Lp.restrictSeminorm_le_norm ℝ _ (η.1 i.val)).trans (norm_le_pi_norm η.1 i.val)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    gcongr
    exact_mod_cast (Fintype.card_le_of_injective _ Subtype.val_injective).trans
      (Fintype.card_fin _).le
  rw [gluedFormSeminorm_apply, sobolevCodomainZeroRepL_apply]
  simp only [Fintype.sum_empty, add_zero]
  exact add_le_add_left ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)) _

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
