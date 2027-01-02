/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereComparison
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.FlowLineDirections
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cylinder
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.PullbackFiber
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder
import SymplecticGeometry.Geometry.Symplectic.StableMap.Sobolev.NodeSubspace
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Variation
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel

/-!
# The weighted realization of a thickened Floer trajectory

This file defines the domain of the weighted realization of the linearization of a thickened
Floer trajectory `x`, and the realization itself, from its cylinder components
(`Weighted/Cylinder.lean`) and its two pieces on each sphere.

## Main definitions

* `ThickenedTrajectory.SobolevProduct F 𝒜 r`: the product of `W1p F r` over the cylinders, of
  `SobolevSection (𝒜 a) volume r 1` over the spheres `a`, of the directions of the flow lines and
  of the directions of the obstruction spaces. The norm of each of its components on a cylinder
  or a sphere is at most its own (`SobolevProduct.norm_fst_apply_le`,
  `SobolevProduct.norm_snd_fst_apply_le`).
* `ThickenedTrajectory.SphereFormProduct 𝒜 r`: the product of
  `zeroOneSobolevSections (𝒜 a) volume r 0` over the spheres `a`, a named type with the normed
  structure of the product, so that its norm is found within the default limits
  (`SphereFormProduct.norm_apply_le`, `SphereFormProduct.norm_le_iff`); a family of forms is made
  into one of its elements by `SphereFormProduct.ofPi`.
* `ThickenedTrajectory.SobolevFormProduct F 𝒜 r`: the product of `Lp F r stripMeasure` over the
  cylinders and of `SphereFormProduct 𝒜 r`, the codomain of the weighted realization, with the
  normed structure of the product (`SobolevFormProduct.norm_def`, `SobolevFormProduct.norm_mk`,
  `SobolevFormProduct.norm_fst_le`, `SobolevFormProduct.norm_snd_le`).
* `ThickenedTrajectory.sobolevEvalL` and `ThickenedTrajectory.sobolevNodeDiffL`: the value, read in
  `E`, at a point of the normalization of the domain, of an element of `SobolevProduct F 𝒜 r`; and
  the differences of these values at the two points of each node that is not between two
  consecutive cylinders.
* `ThickenedTrajectory.sobolevDomain Φ 𝒜 κ r`: the subspace of that product of the elements whose
  directions of the flow lines lie in `flowLineDirections` and whose node differences vanish
  (`mem_sobolevDomain_iff`). It follows the stable-map version `StableMap.sobolevDomain`, with a
  structure `J_a` on each sphere, that of the flow line at the point of attachment of `a`, and
  with the weighted cylinders; on the spheres, the values are those of the stable-map evaluation
  `StableMap.sobolevEvalL`, with the structure `J_a` on the sphere `a`. The exponent satisfies
  `2 < r`, so that the sections have continuous representatives.
* `ThickenedTrajectory.sphereSobolevSuccL hf 𝒜 r k` and
  `ThickenedTrajectory.sphereSobolevK hf 𝒜 r w`:
  the two parts of the sphere component of the weighted realization, on a sphere `a`, for a smooth
  map `f` that agrees with `x.u` on `a` (`hf`) and a finite bundle atlas `𝒜` of
  `J_a.pullbackComplexStructure f`. The first is the realization
  `TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL` of the Cauchy–Riemann operator of
  `sphereLinearization_eq_add`; it agrees with that operator on smooth sections
  (`coe_sphereSobolevSuccL_ofContMDiffSection`). The second is its term of finite rank
  `sphereSplittingForm`, read as Sobolev `(0,1)`-forms of order `0` through
  `TauCeti.smoothZeroOneSectionsToSobolev` (`coe_sphereSobolevK`), as
  `StableMap.LinearizationSplitting.sobolevK` reads the term of finite rank of a splitting at a
  stable map.
* `ThickenedTrajectory.sphereSobolevSuccL_add_sphereSobolevK_of_variation`: along a variation
  `v`, the first applied to the Sobolev section of the `C¹` section that reads the variation of
  `v.u` on the sphere, plus the second at the variation at the extra marks, `deriv v.χ 0` and
  `deriv v.e 0`, is the Sobolev form of the continuous form that reads the sphere linearization.
  It follows `StableMap.LinearizationSplitting.sobolevL_ofContMDiffSection`, with
  `sphereLinearization_eq_add` in place of the splitting's `linearization_eq`.
* `ThickenedTrajectory.sobolevPointEvalL Φ 𝒜 κ r`: the argument of the terms of finite rank, the
  values at the extra marks (`sobolevEvalL` at a point over each mark), the directions of the
  flow lines and the directions of the obstruction spaces, as
  `StableMap.LinearizationSplitting.pointEvalL` for a splitting at a stable map.
* `ThickenedTrajectory.sobolevL w Φ hf 𝒜 κ r`: the weighted realization of the linearization,
  from `sobolevDomain Φ 𝒜 κ r` to `SobolevFormProduct F 𝒜 r`: its elliptic parts,
  `weightedOperatorL` on each cylinder and `sphereSobolevSuccL` on each sphere, plus its terms of
  finite rank `ThickenedTrajectory.sobolevFiniteTermL`, which gathers `weightedFiniteTermL` and
  `sphereSobolevK` taken at `sobolevPointEvalL` (`sobolevL_apply_eq_add`, `sobolevL_apply`). It
  follows `StableMap.LinearizationSplitting.sobolevL`.

## Main results

* `ThickenedTrajectory.isClosed_sobolevDomain`, `ThickenedTrajectory.coFG_sobolevDomain`: the
  domain is closed and has finite codimension.
* `ThickenedTrajectory.sobolevEvalL_eq_mapVariation`,
  `ThickenedTrajectory.Variation.mem_sobolevDomain`,
  `ThickenedTrajectory.sobolevPointEvalL_eq_mapVariation`: for elements `ζ i` of `W1p F r` and
  Sobolev sections `ξ a` that represent the variation of the map of a variation `v`, the values of
  `(ζ, ξ, c, ė)` at the points of the punctured domain are the variation of the map there; so
  `(ζ, ξ, deriv v.χ 0, ė)` lies in `sobolevDomain`, and `sobolevPointEvalL` of `(ζ, ξ, c, ė)` is
  the argument `((v.mapVariation, c), ė)` of the terms of finite rank.
* `ThickenedTrajectory.sobolevL_of_variation`: for an admissible weight and `2 < r < ∞`, on the
  element of `sobolevDomain` given by a variation `v` whose cylinder linearizations vanish near
  the ends (its weighted cylinder variations, the Sobolev sections of `C¹` sections that read its
  variation on the spheres, `deriv v.χ 0` and `deriv v.e 0`), `sobolevL` is on each cylinder a.e.
  the weighted reading `z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderLinearization w v i z)` of the cylinder
  linearization, and on each sphere the Sobolev form of a form that reads the sphere
  linearization. It assembles `Variation.coeFn_weightedOperatorL_add_weightedFiniteTermL`,
  `sphereSobolevSuccL_add_sphereSobolevK_of_variation`, `Variation.mem_sobolevDomain` and
  `sobolevPointEvalL_eq_mapVariation`.

## Implementation notes

The sphere component is not obtained from `StableMap.LinearizationSplitting.sobolevL`: a
`StableMap.LinearizationSplitting` has one structure `J` on all components, while each sphere `a`
here carries the structure `J_a` of its own flow line, its term of finite rank also takes the
directions of the starting points of the flow lines, and its identity `linearization_eq` is
stated for the linearization `StableMap.linearization` of a perturbation term along families of
stable maps, which is not the sphere linearization of a thickened trajectory.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open Set Filter Topology TauCeti

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open MeasureTheory NodalGluing
open scoped ContDiff ENNReal Manifold NNReal TauCeti.ComplexManifold VectorBundle.ComplexToReal
open StripSobolev (jet stripMeasure)

variable [CompleteSpace F]

section SobolevDomain

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (Φ : ∀ i, x.CylinderFrame i F)
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (κ : ℝ → ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (2 < r)]

variable (F) in
omit [Fact (2 < r)] in
/-- **The product of the weighted spaces** of a thickened trajectory `x`, of which
`sobolevDomain Φ 𝒜 κ r` is a subspace: the elements `(ζ, ξ, c, ė)` made of an element `ζ i` of
`W1p F r` for each cylinder `i`, which stands for the section `Φ i (e^{-κ} ζ i)` of the weighted
space, a Sobolev section `ξ a` in `SobolevSection (𝒜 a) volume r 1` for each sphere `a`, directions
`c : Fin (x.domain.length + 1) → Fin n → ℝ` of the starting points of the flow lines, and
directions `ė α` in the obstruction space of each datum `α`. As a product of normed spaces, it is
one too. -/
abbrev SobolevProduct :=
  (∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F r) ×
    (∀ a, SobolevSection (𝒜 a) volume r 1) ×
    (Fin (x.domain.length + 1) → Fin n → ℝ) × (∀ α : A, α.val.2.E)

namespace SobolevProduct

variable {𝒜 r}

omit [CompleteSpace F] [Fact (2 < r)] in
/-- The norm of the component `u.1 i` on a cylinder `i` is at most the norm of `u`. -/
theorem norm_fst_apply_le (u : SobolevProduct F 𝒜 r) (i : Fin (x.domain.length + 1)) :
    ‖u.1 i‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.1 i).trans (norm_fst_le u)

omit [CompleteSpace F] [Fact (2 < r)] in
/-- The extended norm of the component `u.1 i` on a cylinder `i` is at most that of `u`. -/
theorem enorm_fst_apply_le (u : SobolevProduct F 𝒜 r) (i : Fin (x.domain.length + 1)) :
    ‖u.1 i‖ₑ ≤ ‖u‖ₑ :=
  eNorm_le_iff_norm_le.2 (norm_fst_apply_le u i)

omit [CompleteSpace F] [Fact (2 < r)] in
/-- The norm of the component `u.2.1 a` on a sphere `a` is at most the norm of `u`. -/
theorem norm_snd_fst_apply_le (u : SobolevProduct F 𝒜 r)
    (a : {a : x.domain.V // a ∉ range x.domain.cylinders}) : ‖u.2.1 a‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.2.1 a).trans ((norm_fst_le u.2).trans (norm_snd_le u))

omit [CompleteSpace F] [Fact (2 < r)] in
/-- The extended norm of the component `u.2.1 a` on a sphere `a` is at most that of `u`. -/
theorem enorm_snd_fst_apply_le (u : SobolevProduct F 𝒜 r)
    (a : {a : x.domain.V // a ∉ range x.domain.cylinders}) : ‖u.2.1 a‖ₑ ≤ ‖u‖ₑ :=
  eNorm_le_iff_norm_le.2 (norm_snd_fst_apply_le u a)

end SobolevProduct

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- **The product of the spaces of forms over the spheres** of a thickened trajectory `x`: the
families `θ` of Sobolev `(0,1)`-forms `θ a` in `zeroOneSobolevSections (𝒜 a) volume r 0`,
one for each sphere `a`. It is a `def`, with the normed structure of the product stated directly:
for the product itself, the search for a norm tries the normed ring classes on each factor, a
submodule read as a type, and does not end within the default limits. -/
@[expose] def SphereFormProduct :=
  ∀ a, zeroOneSobolevSections (𝒜 a) volume r 0

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
instance : NormedAddCommGroup (SphereFormProduct 𝒜 r) :=
  Pi.normedAddCommGroup

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
instance : NormedSpace ℝ (SphereFormProduct 𝒜 r) :=
  letI : ∀ a, SeminormedAddCommGroup (zeroOneSobolevSections (𝒜 a) volume r 0) :=
    fun _ ↦ NormedAddCommGroup.toSeminormedAddCommGroup
  Pi.normedSpace

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
instance : CompleteSpace (SphereFormProduct 𝒜 r) :=
  inferInstanceAs (CompleteSpace (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0))

namespace SphereFormProduct

variable {𝒜 r}

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- The element of `SphereFormProduct 𝒜 r` whose form on each sphere `a` is `g a`. -/
@[expose] def ofPi (g : ∀ a, zeroOneSobolevSections (𝒜 a) volume r 0) :
    SphereFormProduct 𝒜 r :=
  g

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem ofPi_apply (g : ∀ a, zeroOneSobolevSections (𝒜 a) volume r 0) (a) : ofPi g a = g a :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[ext]
theorem ext {θ θ' : SphereFormProduct 𝒜 r} (h : ∀ a, θ a = θ' a) : θ = θ' :=
  funext h

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem add_apply (θ θ' : SphereFormProduct 𝒜 r) (a) : (θ + θ') a = θ a + θ' a :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem zero_apply (a) : (0 : SphereFormProduct 𝒜 r) a = 0 :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem neg_apply (θ : SphereFormProduct 𝒜 r) (a) : (-θ) a = -θ a :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem sub_apply (θ θ' : SphereFormProduct 𝒜 r) (a) : (θ - θ') a = θ a - θ' a :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem smul_apply (c : ℝ) (θ : SphereFormProduct 𝒜 r) (a) : (c • θ) a = c • θ a :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- The norm of the form on a sphere is at most the norm of the family. -/
theorem norm_apply_le (θ : SphereFormProduct 𝒜 r) (a) : ‖θ a‖ ≤ ‖θ‖ :=
  norm_le_pi_norm (G := fun a ↦ zeroOneSobolevSections (𝒜 a) volume r 0) θ a

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- The norm of a family is at most a nonnegative `C` exactly when the norm of the form on each
sphere is. -/
theorem norm_le_iff {θ : SphereFormProduct 𝒜 r} {C : ℝ} (hC : 0 ≤ C) :
    ‖θ‖ ≤ C ↔ ∀ a, ‖θ a‖ ≤ C :=
  pi_norm_le_iff_of_nonneg (G := fun a ↦ zeroOneSobolevSections (𝒜 a) volume r 0) hC

end SphereFormProduct

variable (F) in
omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- **The product of the spaces of forms** of a thickened trajectory `x`, the codomain of the
weighted realization `sobolevL w Φ hf 𝒜 κ r`: the pairs `(f, θ)` made of an element `f i` of
`Lp F r stripMeasure` for each cylinder `i` and a family `θ : SphereFormProduct 𝒜 r` of Sobolev
`(0,1)`-forms over the spheres. It is a `def` with the normed structure of the product. -/
@[expose] def SobolevFormProduct :=
  (∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure) × SphereFormProduct 𝒜 r

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
instance : NormedAddCommGroup (SobolevFormProduct F 𝒜 r) :=
  inferInstanceAs (NormedAddCommGroup (_ × _))

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
instance : NormedSpace ℝ (SobolevFormProduct F 𝒜 r) :=
  inferInstanceAs (NormedSpace ℝ (_ × _))

omit [InnerProductSpace ℂ F] [Fact (2 < r)] in
instance : CompleteSpace (SobolevFormProduct F 𝒜 r) :=
  inferInstanceAs (CompleteSpace (_ × _))

namespace SobolevFormProduct

variable {r}

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- The element of `SobolevFormProduct F 𝒜 r` with the components `f` on the cylinders and `θ`
on the spheres. -/
@[expose] def mk (f : ∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure)
    (θ : SphereFormProduct 𝒜 r) : SobolevFormProduct F 𝒜 r :=
  (f, θ)

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem fst_mk (f : ∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure)
    (θ : SphereFormProduct 𝒜 r) : (mk 𝒜 f θ).1 = f :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem snd_mk (f : ∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure)
    (θ : SphereFormProduct 𝒜 r) : (mk 𝒜 f θ).2 = θ :=
  rfl

variable {𝒜}

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem mk_fst_snd (η : SobolevFormProduct F 𝒜 r) : mk 𝒜 η.1 η.2 = η :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[ext]
theorem ext {η η' : SobolevFormProduct F 𝒜 r} (h₁ : η.1 = η'.1) (h₂ : η.2 = η'.2) : η = η' :=
  Prod.ext h₁ h₂

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem fst_add (η η' : SobolevFormProduct F 𝒜 r) : (η + η').1 = η.1 + η'.1 :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem snd_add (η η' : SobolevFormProduct F 𝒜 r) : (η + η').2 = η.2 + η'.2 :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem fst_zero : (0 : SobolevFormProduct F 𝒜 r).1 = 0 :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem snd_zero : (0 : SobolevFormProduct F 𝒜 r).2 = 0 :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem fst_neg (η : SobolevFormProduct F 𝒜 r) : (-η).1 = -η.1 :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem snd_neg (η : SobolevFormProduct F 𝒜 r) : (-η).2 = -η.2 :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem fst_sub (η η' : SobolevFormProduct F 𝒜 r) : (η - η').1 = η.1 - η'.1 :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
@[simp]
theorem snd_sub (η η' : SobolevFormProduct F 𝒜 r) : (η - η').2 = η.2 - η'.2 :=
  rfl

omit [CompleteSpace F] [Fact (2 < r)] in
@[simp]
theorem fst_smul (c : ℝ) (η : SobolevFormProduct F 𝒜 r) : (c • η).1 = c • η.1 :=
  rfl

omit [CompleteSpace F] [Fact (2 < r)] in
@[simp]
theorem snd_smul (c : ℝ) (η : SobolevFormProduct F 𝒜 r) : (c • η).2 = c • η.2 :=
  rfl

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- The norm of a pair is the larger of the norms of its components. -/
theorem norm_def (η : SobolevFormProduct F 𝒜 r) : ‖η‖ = max ‖η.1‖ ‖η.2‖ :=
  Prod.norm_def η

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- The norm of `mk 𝒜 f θ` is the larger of the norms of `f` and `θ`. -/
@[simp]
theorem norm_mk (f : ∀ _ : Fin (x.domain.length + 1), Lp F r stripMeasure)
    (θ : SphereFormProduct 𝒜 r) : ‖mk 𝒜 f θ‖ = max ‖f‖ ‖θ‖ :=
  Prod.norm_mk f θ

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- The norm of the component on the cylinders is at most the norm of the pair. -/
theorem norm_fst_le (η : SobolevFormProduct F 𝒜 r) : ‖η.1‖ ≤ ‖η‖ :=
  _root_.norm_fst_le η

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- The norm of the component on the spheres is at most the norm of the pair. -/
theorem norm_snd_le (η : SobolevFormProduct F 𝒜 r) : ‖η.2‖ ≤ ‖η‖ :=
  _root_.norm_snd_le η

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- The norm of the component on a cylinder is at most the norm of the pair. -/
theorem norm_fst_apply_le (η : SobolevFormProduct F 𝒜 r) (i : Fin (x.domain.length + 1)) :
    ‖η.1 i‖ ≤ ‖η‖ :=
  (norm_le_pi_norm η.1 i).trans η.norm_fst_le

omit [CompleteSpace F] [InnerProductSpace ℂ F] [Fact (2 < r)] in
/-- The norm of the component on a sphere is at most the norm of the pair. -/
theorem norm_snd_apply_le (η : SobolevFormProduct F 𝒜 r) (a) : ‖η.2 a‖ ≤ ‖η‖ :=
  (η.2.norm_apply_le a).trans η.norm_snd_le

end SobolevFormProduct

/-- The value at a point `z` of the normalization of the domain, read in the model space `E` of
`M`, of an element `(ζ, ξ, c, ė)` of the product of the weighted spaces: on a cylinder `i`, the
weighted value `Φ i z₀ (e^{-κ(s₀)} ζ_i(z₀))` at the cylinder coordinates `z₀ = (s₀, t₀)` of
`z.2`, with `t₀ ∈ [0, 1)` (`CylinderFrame.weightedEvalL`); on a sphere `a`, the value at `z.2` of
the continuous representative of `ξ a`, which exists since `2 < r`, as the stable-map evaluation
`StableMap.sobolevEvalL` with the structure `J_a` on the sphere `a`. The coordinates carry meaning
only where `z.2` is neither `0` nor `∞`. -/
def sobolevEvalL (z : Σ _ : x.domain.V, OnePoint ℂ) : SobolevProduct F 𝒜 r →L[ℝ] E :=
  if hz : z.1 ∈ range x.domain.cylinders then
    ((Φ (x.domain.attachedIndex z.1)).weightedEvalL κ r
      ((OnePoint.cylinderCoord z.2).1,
        (AddCircle.equivIco 1 0 (OnePoint.cylinderCoord z.2).2 : ℝ))).comp
      ((ContinuousLinearMap.proj (x.domain.attachedIndex z.1)).comp (ContinuousLinearMap.fst ℝ _ _))
  else
    (StableMap.sobolevEvalL 𝒜 r 0 (by simpa using (Fact.out : 2 < r))
      (⟨⟨z.1, hz⟩, z.2⟩ : Σ _ : {a // a ∉ range x.domain.cylinders}, OnePoint ℂ)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- On a cylinder, the value at a point is the weighted value at its cylinder coordinates. -/
theorem sobolevEvalL_of_mem_range {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : z.1 ∈ range x.domain.cylinders) :
    sobolevEvalL Φ 𝒜 κ r z =
      ((Φ (x.domain.attachedIndex z.1)).weightedEvalL κ r
        ((OnePoint.cylinderCoord z.2).1,
          (AddCircle.equivIco 1 0 (OnePoint.cylinderCoord z.2).2 : ℝ))).comp
        ((ContinuousLinearMap.proj (x.domain.attachedIndex z.1)).comp
          (ContinuousLinearMap.fst ℝ _ _)) :=
  dite_eq_left hz

/-- On a cylinder, the value at a point of an element `u` is the weighted value
`Φ i z₀ (e^{-κ(s₀)} ζ_i(z₀))` of its section `ζ_i = u.1 i` on the cylinder `i` of the point,
at the cylinder coordinates `z₀ = (s₀, t₀)` of `z.2`, with `t₀ ∈ [0, 1)`. -/
theorem sobolevEvalL_apply_of_mem_range {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : z.1 ∈ range x.domain.cylinders) (u : SobolevProduct F 𝒜 r) :
    sobolevEvalL Φ 𝒜 κ r z u =
      Φ (x.domain.attachedIndex z.1)
        ((OnePoint.cylinderCoord z.2).1,
          (AddCircle.equivIco 1 0 (OnePoint.cylinderCoord z.2).2 : ℝ))
        (Real.exp (-κ (OnePoint.cylinderCoord z.2).1) •
          CylinderSobolev.continuousValue r (u.1 (x.domain.attachedIndex z.1))
            ((OnePoint.cylinderCoord z.2).1,
              (AddCircle.equivIco 1 0 (OnePoint.cylinderCoord z.2).2 : ℝ))) := by
  rw [sobolevEvalL_of_mem_range Φ 𝒜 κ r hz]
  simp

/-- On a sphere, the value at a point is the value of the continuous representative of the
section on that sphere, read in `E`. -/
theorem sobolevEvalL_of_notMem_range {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : z.1 ∉ range x.domain.cylinders) (u : SobolevProduct F 𝒜 r) :
    sobolevEvalL Φ 𝒜 κ r z u =
      (σ.J ((x.flowLine (x.domain.attachedIndex z.1)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint z.1)).1)).pullbackFiberEquivModel
          (f ⟨z.1, hz⟩) z.2 (SobolevSection.toSection (u.2.1 ⟨z.1, hz⟩) z.2) := by
  rw [show sobolevEvalL Φ 𝒜 κ r z = _ from dite_eq_right hz]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', StableMap.sobolevEvalL_apply]

/-- The differences of the values at the two points of each node of the domain that lies in the
punctured domain, that is, each node that is not between two consecutive cylinders: at such a
flag `f`, the value at `flagPoint (f, false)` minus the value at `flagPoint (f, true)`, both read
in `E` (`ThickenedTrajectory.sobolevEvalL`). -/
def sobolevNodeDiffL :
    SobolevProduct F 𝒜 r →L[ℝ]
      ({f : x.domain.Flag // Quotient.mk (gluedRelSetoid x.domain.data)
        (flagPoint x.domain.data (f, false)) ∈ x.domain.punctured} → E) :=
  ContinuousLinearMap.pi fun f ↦ sobolevEvalL Φ 𝒜 κ r (flagPoint x.domain.data (f.val, false)) -
    sobolevEvalL Φ 𝒜 κ r (flagPoint x.domain.data (f.val, true))

@[simp]
theorem sobolevNodeDiffL_apply (u : SobolevProduct F 𝒜 r)
    (f : {f : x.domain.Flag // Quotient.mk (gluedRelSetoid x.domain.data)
        (flagPoint x.domain.data (f, false)) ∈ x.domain.punctured}) :
    sobolevNodeDiffL Φ 𝒜 κ r u f =
      sobolevEvalL Φ 𝒜 κ r (flagPoint x.domain.data (f.val, false)) u -
        sobolevEvalL Φ 𝒜 κ r (flagPoint x.domain.data (f.val, true)) u :=
  (rfl)

/-- **The domain of the weighted realization** of the linearization of a thickened trajectory
`x`: the elements `(ζ, ξ, c, ė)` of the product of `W1p F r` over the cylinders, of the Sobolev
sections `SobolevSection (𝒜 a) volume r 1` over the spheres `a`, of the directions
`c : Fin (x.domain.length + 1) → Fin n → ℝ` of the starting points of the flow lines and of the
directions `ė : ∀ α : A, α.val.2.E`, such that `c` lies in `x.flowLineDirections` (each `c i`
vanishes where `x.flowLine i 0` is `0` or `1` and is equal on coordinates where it is equal) and the
sections take equal values, in `E`, at the two points of each node outside the nodes between
consecutive cylinders. On a cylinder `i` the value at the point `z₀` is
`Φ i z₀ (e^{-κ(z₀.1)} ζ_i(z₀))`, the value of the section `Φ i η` with `ζ_i = e^{κ} η`
(`ThickenedTrajectory.sobolevEvalL`). It is closed (`isClosed_sobolevDomain`). -/
def sobolevDomain : Submodule ℝ (SobolevProduct F 𝒜 r) :=
  (sobolevNodeDiffL Φ 𝒜 κ r).ker ⊓ x.flowLineDirections.comap
    ((LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)))

theorem sobolevDomain_def :
    sobolevDomain Φ 𝒜 κ r = (sobolevNodeDiffL Φ 𝒜 κ r).ker ⊓ x.flowLineDirections.comap
      ((LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))) :=
  (rfl)

variable {Φ 𝒜 κ r} in
/-- An element is in the domain exactly when its sections take equal values at the two points of
each node in the punctured domain, and its directions of the flow lines lie in
`x.flowLineDirections`. -/
theorem mem_sobolevDomain_iff {u : SobolevProduct F 𝒜 r} :
    u ∈ sobolevDomain Φ 𝒜 κ r ↔
      (∀ f : x.domain.Flag, Quotient.mk (gluedRelSetoid x.domain.data)
          (flagPoint x.domain.data (f, false)) ∈ x.domain.punctured →
        sobolevEvalL Φ 𝒜 κ r (flagPoint x.domain.data (f, false)) u =
          sobolevEvalL Φ 𝒜 κ r (flagPoint x.domain.data (f, true)) u) ∧
      u.2.2.1 ∈ x.flowLineDirections := by
  simp only [sobolevDomain_def, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe, funext_iff, sobolevNodeDiffL_apply, Pi.zero_apply, sub_eq_zero,
    Subtype.forall, LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
    LinearMap.fst_apply]

variable {Φ 𝒜 κ r} in
/-- **The value at a point of the element given by a variation.** Let `v` be a variation, `ζ i`
elements of `W1p F r` whose continuous representatives are `e^{κ(s)} (Φ i z)⁻¹` of the cylinder
variations of `v` (`hζ`), and `ξ a` Sobolev sections whose values, read in `E`, are the
variations of the map of `v` on the spheres (`hξ`). At every point `z` of the normalization of
the domain whose class lies in the punctured domain, the value `sobolevEvalL` of `(ζ, ξ, c, ė)`
is the variation of the map of `v` at that class: on a cylinder the weight `e^{-κ} e^{κ}` and the
frame `Φ i z ∘ (Φ i z)⁻¹` cancel. -/
theorem sobolevEvalL_eq_mapVariation (v : x.Variation)
    {ζ : ∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F r}
    (hζ : ∀ i z, CylinderSobolev.continuousValue r (ζ i) z =
      Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z))
    {ξ : ∀ a, SobolevSection (𝒜 a) volume r 1}
    (hξ : ∀ a y, (σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFiberEquivModel
        (f a) y (SobolevSection.toSection (ξ a) y) =
          v.mapVariation (x.domain.spherePoint a.property y))
    (c : Fin (x.domain.length + 1) → Fin n → ℝ) (ė : ∀ α : A, α.val.2.E)
    {z : Σ _ : x.domain.V, OnePoint ℂ}
    (hz : Quotient.mk (gluedRelSetoid x.domain.data) z ∈ x.domain.punctured) :
    sobolevEvalL Φ 𝒜 κ r z (ζ, ξ, c, ė) = v.mapVariation ⟨_, hz⟩ := by
  obtain ⟨b, y⟩ := z
  by_cases hb : b ∈ range x.domain.cylinders
  · rw [sobolevEvalL_apply_of_mem_range Φ 𝒜 κ r hb, ← CylinderFrame.weightedEvalL_apply,
      (Φ _).weightedEvalL_eq_iff.2 (hζ _ _), Variation.cylinderVariation_def]
    -- The point of the cylinder with the coordinates of `y` is the class of `y`.
    obtain ⟨j, rfl⟩ := hb
    obtain ⟨q, hq⟩ := x.domain.exists_cylinderPoint_eq hz
    have hc := congrArg (fun w : x.domain.punctured ↦ x.domain.cylinderCoord w) hq
    simp only [TrajectoryDomain.cylinderCoord_cylinderPoint, TrajectoryDomain.cylinderCoord_mk,
      TrajectoryDomain.sigmaCylinderCoord_cylinders] at hc
    rw [← hq, TrajectoryDomain.attachedIndex_cylinders]
    refine congrArg v.mapVariation (x.domain.cylinderPoint_eq_cylinderPoint_iff.2 ?_)
    simp [← hc]
  · rw [sobolevEvalL_of_notMem_range Φ 𝒜 κ r hb, hξ ⟨b, hb⟩ y,
      show x.domain.spherePoint hb y = ⟨_, hz⟩ from Subtype.ext (x.domain.coe_spherePoint hb y)]

variable {Φ 𝒜 κ r} in
/-- **The element given by a variation lies in the domain.** For a variation `v`, elements `ζ i`
of `W1p F r` and Sobolev sections `ξ a` that represent the variation of the map of `v` on the
cylinders and on the spheres, as in `sobolevEvalL_eq_mapVariation`, the element
`(ζ, ξ, deriv v.χ 0, ė)` lies in `sobolevDomain Φ 𝒜 κ r`: its values at the two points of a node
are both the variation of the map at that node, and `deriv v.χ 0` lies in `x.flowLineDirections`
(`Variation.deriv_χ_zero_mem_flowLineDirections`). -/
theorem Variation.mem_sobolevDomain (v : x.Variation)
    {ζ : ∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F r}
    (hζ : ∀ i z, CylinderSobolev.continuousValue r (ζ i) z =
      Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z))
    {ξ : ∀ a, SobolevSection (𝒜 a) volume r 1}
    (hξ : ∀ a y, (σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFiberEquivModel
        (f a) y (SobolevSection.toSection (ξ a) y) =
          v.mapVariation (x.domain.spherePoint a.property y))
    (ė : ∀ α : A, α.val.2.E) :
    (ζ, ξ, deriv v.χ 0, ė) ∈ sobolevDomain Φ 𝒜 κ r := by
  refine mem_sobolevDomain_iff.2 ⟨fun e he ↦ ?_, v.deriv_χ_zero_mem_flowLineDirections⟩
  have hmk : Quotient.mk (gluedRelSetoid x.domain.data) (flagPoint x.domain.data (e, false)) =
      Quotient.mk (gluedRelSetoid x.domain.data) (flagPoint x.domain.data (e, true)) := by
    rw [mk_flagPoint, mk_flagPoint]
  rw [sobolevEvalL_eq_mapVariation v hζ hξ _ _ he,
    sobolevEvalL_eq_mapVariation v hζ hξ _ _ (hmk ▸ he : _ ∈ x.domain.punctured)]
  exact congrArg v.mapVariation (Subtype.ext hmk)

/-- **The domain of the weighted realization is closed**, as the intersection of the kernel of
the node differences with the preimage of a subspace of a finite-dimensional space. -/
theorem isClosed_sobolevDomain :
    IsClosed (sobolevDomain Φ 𝒜 κ r : Set (SobolevProduct F 𝒜 r)) := by
  rw [sobolevDomain_def, Submodule.coe_inf]
  exact (sobolevNodeDiffL Φ 𝒜 κ r).isClosed_ker.inter
    ((Submodule.isClosed_of_finiteDimensional _).preimage
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))

/-- **The domain of the weighted realization has finite codimension**: it is the intersection of
the kernel of the node differences, which take values in a finite-dimensional space, with the
preimage of a subspace of the finite-dimensional space of directions of the flow lines. -/
instance coFG_sobolevDomain : (sobolevDomain Φ 𝒜 κ r).CoFG := by
  rw [sobolevDomain_def]
  refine (Submodule.CoFG.ker _).inf ?_
  rw [← Submodule.ker_mkQ x.flowLineDirections, ← LinearMap.ker_comp]
  exact Submodule.CoFG.ker _

end SobolevDomain

/-! ### The sphere component of the weighted realization -/

section SphereComponent

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {a : x.domain.V} {ha : a ∉ range x.domain.cylinders}
  {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y))
  (𝒜 : FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure f).Fiber)
  (r : ℝ≥0∞) [Fact (1 ≤ r)] (k : ℕ)

/-- **The elliptic part of the sphere component.** For a sphere `a` of the domain of `x`, a smooth
map `f` that agrees with `x.u` on `a` and a finite bundle atlas `𝒜` of
`J_a.pullbackComplexStructure f`, where `J_a` is the structure of the flow line at the point of
attachment of `a`: the realization `W^{k+1,r} → W^{k,r}`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`) of the linearized operator at `f` of the
inhomogeneous equation of the frozen term `x.sphereFrozenTerm ha x.e`, which is a smooth real
Cauchy–Riemann operator (`isRealCauchyRiemannOperator_sphereFrozenTerm`,
`contMDiffCovariantDerivativeOn_sphereFrozenTerm`). -/
def sphereSobolevSuccL :
    SobolevSection 𝒜 volume r (k + 1) →L[ℝ] zeroOneSobolevSections 𝒜 volume r k :=
  (isRealCauchyRiemannOperator_sphereFrozenTerm G hf).sobolevSuccL 𝒜
    (contMDiffCovariantDerivativeOn_sphereFrozenTerm G hf) volume r k

/-- The elliptic part of the sphere component is the realization of the linearized operator of
the frozen term. -/
theorem sphereSobolevSuccL_def :
    sphereSobolevSuccL hf 𝒜 r k =
      (isRealCauchyRiemannOperator_sphereFrozenTerm G hf).sobolevSuccL 𝒜
        (contMDiffCovariantDerivativeOn_sphereFrozenTerm G hf) volume r k :=
  (rfl)

/-- **The elliptic part of the sphere component on smooth sections.** If the linearized operator
at `f` of the inhomogeneous equation of the frozen term sends a `C^{k+1}` section `ξ` of
`J_a.pullbackComplexStructure f` to a `Cᵏ` one-form `η`, then `sphereSobolevSuccL` sends the
Sobolev section of `ξ` to the Sobolev section of `η`. -/
theorem coe_sphereSobolevSuccL_ofContMDiffSection
    {ξ : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); G,
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
          f).Fiber⟯}
    {η : Cₛ^((k : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : OnePoint ℂ ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ]
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
            f).Fiber y⟯}
    (h : ∀ y, inhomogeneousLinearizedCauchyRiemannOperator f
      (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
      (x.sphereFrozenTerm ha x.e) ξ y = η y) :
    (sphereSobolevSuccL hf 𝒜 r k (SobolevSection.ofContMDiffSection 𝒜 volume r (k + 1) ξ) :
        SobolevSection 𝒜.tangentHom volume r k) =
      SobolevSection.ofContMDiffSection 𝒜.tangentHom volume r k η :=
  IsRealCauchyRiemannOperator.coe_sobolevSuccL_ofContMDiffSection 𝒜
    (isRealCauchyRiemannOperator_sphereFrozenTerm G hf)
    (contMDiffCovariantDerivativeOn_sphereFrozenTerm G hf) volume r k h

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The term of finite rank of the sphere component.** For a sphere `a` of the domain of `x`, a
smooth map `f` that agrees with `x.u` on `a` and a finite bundle atlas `𝒜` of
`J_a.pullbackComplexStructure f`: the map that sends `Q = ((vs, ċ), ė)` to the smooth
`(0,1)`-form `x.sphereSplittingForm w G hf Q` (`isZeroOneForm_sphereSplittingForm`), read as a
Sobolev `(0,1)`-form of order `0` (`TauCeti.smoothZeroOneSectionsToSobolev`). It is continuous
since its domain is finite-dimensional. -/
def sphereSobolevK :
    x.FiniteDirections →L[ℝ] zeroOneSobolevSections 𝒜 volume r 0 :=
  LinearMap.toContinuousLinearMap <| smoothZeroOneSectionsToSobolev 𝒜 r ∘ₗ
    (x.sphereSplittingForm w G hf).codRestrict _ fun Q ↦
      mem_smoothZeroOneSections_iff.2 (isZeroOneForm_sphereSplittingForm G hf Q)

/-- The term of finite rank of the sphere component at `Q` is the Sobolev section of order `0` of
the smooth form `x.sphereSplittingForm w G hf Q`. -/
theorem coe_sphereSobolevK
    (Q : x.FiniteDirections) :
    (sphereSobolevK hf 𝒜 r w Q : SobolevSection 𝒜.tangentHom volume r 0) =
      SobolevSection.ofContMDiffSection 𝒜.tangentHom volume r 0
        (ContMDiffSection.ofLE (by simp) (x.sphereSplittingForm w G hf Q)) :=
  (coe_smoothZeroOneSectionsToSobolev 𝒜 _).trans
    (congrArg _ (ContMDiffSection.ofLE_eq_mk _ _).symm)

/-- **The sphere component on a variation.** Let `v` be a variation of `x`, `ξ` a `C¹` section of
`J_a.pullbackComplexStructure f` whose reading through `fiberEquiv` is the variation of `v.u` on
the sphere `a`, and `η` a continuous one-form with values in that bundle whose reading through
`fiberEquiv` is the sphere linearization `x.sphereLinearization w v ha`. Then the elliptic part
`sphereSobolevSuccL` of the Sobolev section of `ξ`, plus the term of finite rank `sphereSobolevK`
of the variation of `v.u` at the extra marks, of `deriv v.χ 0` and of `deriv v.e 0`, is the
Sobolev section of order `0` of `η`. -/
theorem sphereSobolevSuccL_add_sphereSobolevK_of_variation (v : x.Variation)
    {ξ : Cₛ^((0 + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); G,
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
          f).Fiber⟯}
    (hξ : ∀ y, ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
        f).fiberEquiv y (ξ y) =
      StableMap.variation I (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
        (fun τ z' ↦ v.u τ (x.domain.spherePoint z'.1.prop z'.2)) ⟨⟨a, ha⟩, y⟩)
    {η : Cₛ^((0 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : OnePoint ℂ ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ]
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
            f).Fiber y⟯}
    (hη : ∀ y ζ, ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
        f).fiberEquiv y (η y ζ) = x.sphereLinearization w v ha y ζ) :
    (sphereSobolevSuccL hf 𝒜 r 0 (SobolevSection.ofContMDiffSection 𝒜 volume r (0 + 1) ξ) +
        sphereSobolevK hf 𝒜 r w ((fun z ↦ v.mapVariation z, deriv v.χ 0), deriv v.e 0) :
        SobolevSection 𝒜.tangentHom volume r 0) =
      SobolevSection.ofContMDiffSection 𝒜.tangentHom volume r 0 η := by
  rw [coe_sphereSobolevK, sphereSobolevSuccL_def]
  refine IsRealCauchyRiemannOperator.coe_sobolevSuccL_ofContMDiffSection_add _ _ _ _ _ _
    fun y ↦ ContinuousLinearMap.ext fun ζ ↦
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
          f).fiberEquiv y |>.injective ?_
  have h := sphereLinearization_eq_add (w := w) v hf hξ y ζ
  rw [← hη, ← fiberEquiv_sphereSplittingForm_apply G hf] at h
  rw [add_apply, map_add, ContMDiffSection.coe_ofLE]
  exact h.symm

variable {𝒜 r} in
/-- For a variation `v` and a `C¹` section `ξ` of `J_a.pullbackComplexStructure f` whose reading
through `fiberEquiv` is the variation of `v.u` on the sphere `a`, the Sobolev section of `ξ`, read
in `E` through `pullbackFiberEquivModel`, is at each point `y` the variation of the map of `v` at
the point of the sphere `a` over `y`: the hypothesis on the spheres of
`Variation.mem_sobolevDomain`. -/
theorem Variation.pullbackFiberEquivModel_toSection_ofContMDiffSection_eq_mapVariation
    (v : x.Variation)
    {ξ : Cₛ^((0 + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); G,
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
          f).Fiber⟯}
    (hξ : ∀ y, ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
        f).fiberEquiv y (ξ y) =
      StableMap.variation I (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
        (fun τ z' ↦ v.u τ (x.domain.spherePoint z'.1.prop z'.2)) ⟨⟨a, ha⟩, y⟩)
    (y : OnePoint ℂ) :
    (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackFiberEquivModel
        f y (SobolevSection.toSection
          (SobolevSection.ofContMDiffSection 𝒜 volume r (0 + 1) ξ) y) =
      v.mapVariation (x.domain.spherePoint ha y) := by
  rw [SobolevSection.toSection_ofContMDiffSection,
    SmoothAlmostComplexStructure.pullbackFiberEquivModel_apply, hξ, StableMap.variation_apply,
    Variation.mapVariation_apply]

end SphereComponent

/-! ### The weighted realization -/

section Realization

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  (Φ : ∀ i, x.CylinderFrame i F)
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (hf : ∀ a y, f a y = x.u (x.domain.spherePoint a.property y))
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (κ : ℝ → ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (2 < r)]

/-- **The argument of the terms of finite rank** of the weighted realization: from an element
`(ζ, ξ, c, ė)` of the product of the weighted spaces, the triple `((vs, c), ė)` where `vs` gives,
at each extra mark `z`, the value `ThickenedTrajectory.sobolevEvalL` at the point `Quotient.out z`
of the normalization of the domain over `z`, as `StableMap.LinearizationSplitting.pointEvalL`
reads the values at the points of a splitting. On `sobolevDomain` this value does not depend on
the point chosen over `z`, since the values at the two points of each node of the punctured domain
agree there. -/
def sobolevPointEvalL :
    SobolevProduct F 𝒜 r →L[ℝ] x.FiniteDirections :=
  ((ContinuousLinearMap.pi fun z : x.extraMarks ↦
      sobolevEvalL Φ 𝒜 κ r (z.val.val.out : Σ _ : x.domain.V, OnePoint ℂ)).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The argument of the terms of finite rank: the values at the extra marks, the directions of
the flow lines and the directions `ė`. -/
@[simp]
theorem sobolevPointEvalL_apply (u : SobolevProduct F 𝒜 r) :
    sobolevPointEvalL Φ 𝒜 κ r u =
      ((fun z : x.extraMarks ↦
        sobolevEvalL Φ 𝒜 κ r (z.val.val.out : Σ _ : x.domain.V, OnePoint ℂ) u, u.2.2.1),
        u.2.2.2) :=
  (rfl)

variable {Φ 𝒜 κ r} in
/-- **The argument of the terms of finite rank on the element given by a variation.** For a
variation `v`, elements `ζ i` of `W1p F r` and Sobolev sections `ξ a` that represent the variation
of the map of `v` on the cylinders and on the spheres, as in `sobolevEvalL_eq_mapVariation`,
`sobolevPointEvalL` sends `(ζ, ξ, c, ė)` to the variation of the map of `v` at the extra marks,
`c` and `ė`. For `c = deriv v.χ 0` and `ė = deriv v.e 0`, this is the argument of the terms of
finite rank in `cylinderLinearization_eq_floerLinearization_add` and `sphereLinearization_eq_add`.
-/
theorem sobolevPointEvalL_eq_mapVariation (v : x.Variation)
    {ζ : ∀ _ : Fin (x.domain.length + 1), CylinderSobolev.W1p F r}
    (hζ : ∀ i z, CylinderSobolev.continuousValue r (ζ i) z =
      Real.exp (κ z.1) • (Φ i z).inverse (v.cylinderVariation i z))
    {ξ : ∀ a, SobolevSection (𝒜 a) volume r 1}
    (hξ : ∀ a y, (σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFiberEquivModel
        (f a) y (SobolevSection.toSection (ξ a) y) =
          v.mapVariation (x.domain.spherePoint a.property y))
    (c : Fin (x.domain.length + 1) → Fin n → ℝ) (ė : ∀ α : A, α.val.2.E) :
    sobolevPointEvalL Φ 𝒜 κ r (ζ, ξ, c, ė) =
      ((fun z : x.extraMarks ↦ v.mapVariation z, c), ė) := by
  rw [sobolevPointEvalL_apply]
  refine congrArg (·, ė) (congrArg (·, c) (funext fun z ↦ ?_))
  have hz : Quotient.mk (gluedRelSetoid x.domain.data) z.val.val.out ∈ x.domain.punctured := by
    rw [Quotient.out_eq]
    exact z.val.property
  rw [sobolevEvalL_eq_mapVariation v hζ hξ c ė hz,
    show (⟨_, hz⟩ : x.domain.punctured) = z.val from Subtype.ext (Quotient.out_eq _)]

/-- The terms of finite rank of the weighted realization `sobolevL w Φ hf 𝒜 κ r`: on the cylinder
`i`, `CylinderFrame.weightedFiniteTermL w (Φ i) κ r`, and on the sphere `a`,
`sphereSobolevK (hf a) (𝒜 a) r w`, both taken at the values `sobolevPointEvalL Φ 𝒜 κ r u` of `u`
at the extra marks, its flow-line directions and its obstruction directions. -/
def sobolevFiniteTermL :
    sobolevDomain Φ 𝒜 κ r →L[ℝ] SobolevFormProduct F 𝒜 r :=
  ((ContinuousLinearMap.pi fun i ↦ (Φ i).weightedFiniteTermL w κ r).prod
    (ContinuousLinearMap.pi fun a ↦ sphereSobolevK (hf a) (𝒜 a) r w)) ∘L
      (sobolevPointEvalL Φ 𝒜 κ r ∘L (sobolevDomain Φ 𝒜 κ r).subtypeL)

variable {Φ κ r} in
theorem sobolevFiniteTermL_def :
    sobolevFiniteTermL w Φ hf 𝒜 κ r =
      ((ContinuousLinearMap.pi fun i ↦ (Φ i).weightedFiniteTermL w κ r).prod
        (ContinuousLinearMap.pi fun a ↦ sphereSobolevK (hf a) (𝒜 a) r w)) ∘L
          (sobolevPointEvalL Φ 𝒜 κ r ∘L (sobolevDomain Φ 𝒜 κ r).subtypeL) :=
  (rfl)

variable {Φ κ r} in
@[simp]
theorem sobolevFiniteTermL_apply (u : sobolevDomain Φ 𝒜 κ r) :
    sobolevFiniteTermL w Φ hf 𝒜 κ r u =
      SobolevFormProduct.mk 𝒜
        (fun i ↦ (Φ i).weightedFiniteTermL w κ r (sobolevPointEvalL Φ 𝒜 κ r u))
        (SphereFormProduct.ofPi fun a ↦
          sphereSobolevK (hf a) (𝒜 a) r w (sobolevPointEvalL Φ 𝒜 κ r u)) :=
  (rfl)

/-- **The weighted realization of the linearization** of a thickened trajectory `x`, for frames
`Φ i` along the cylinders, smooth maps `f a` that agree with `x.u` on the spheres `a` (`hf`),
finite bundle atlases `𝒜 a` and a weight `κ`: the continuous linear map from
`sobolevDomain Φ 𝒜 κ r` to `SobolevFormProduct F 𝒜 r` that sends
`u = (ζ, ξ, c, ė)` to its elliptic parts plus its terms of finite rank `sobolevFiniteTermL`
(`sobolevL_apply_eq_add`):

* on the cylinder `i`, to `CylinderFrame.weightedOperatorL (Φ i) κ r (ζ i)` plus
  `CylinderFrame.weightedFiniteTermL w (Φ i) κ r Q`: the operator of
  `frameCoeff (Φ i) - κ' • fst` on `ζ i`, plus, for a continuous weight, the class of
  `z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderFiniteTerm w i z Q)`;
* on the sphere `a`, to `sphereSobolevSuccL (hf a) (𝒜 a) r 0 (ξ a)` plus
  `sphereSobolevK (hf a) (𝒜 a) r w Q`,

where `Q = sobolevPointEvalL Φ 𝒜 κ r u` gathers the values of `u` at the extra marks, the
directions `c` of the flow lines and the directions `ė` (`sobolevL_apply`). -/
def sobolevL :
    sobolevDomain Φ 𝒜 κ r →L[ℝ] SobolevFormProduct F 𝒜 r :=
  ((ContinuousLinearMap.pi fun i ↦ (Φ i).weightedOperatorL κ r ∘L
        (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.pi fun a ↦ sphereSobolevSuccL (hf a) (𝒜 a) r 0 ∘L
        (ContinuousLinearMap.proj a ∘L
          (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) ∘L
    (sobolevDomain Φ 𝒜 κ r).subtypeL : sobolevDomain Φ 𝒜 κ r →L[ℝ] SobolevFormProduct F 𝒜 r) +
    sobolevFiniteTermL w Φ hf 𝒜 κ r

variable {Φ κ r} in
/-- The weighted realization sends `u = (ζ, ξ, c, ė)` to its elliptic parts
`(Φ i).weightedOperatorL κ r (ζ i)` on the cylinders and `sphereSobolevSuccL (hf a) (𝒜 a) r 0 (ξ a)`
on the spheres, plus its terms of finite rank `sobolevFiniteTermL w Φ hf 𝒜 κ r u`. -/
theorem sobolevL_apply_eq_add (u : sobolevDomain Φ 𝒜 κ r) :
    sobolevL w Φ hf 𝒜 κ r u =
      SobolevFormProduct.mk 𝒜 (fun i ↦ (Φ i).weightedOperatorL κ r ((u : SobolevProduct F 𝒜 r).1 i))
          (SphereFormProduct.ofPi fun a ↦
            sphereSobolevSuccL (hf a) (𝒜 a) r 0 ((u : SobolevProduct F 𝒜 r).2.1 a)) +
        sobolevFiniteTermL w Φ hf 𝒜 κ r u :=
  (rfl)

/-- On the cylinder `i`, the weighted realization sends `u = (ζ, ξ, c, ė)` to the elliptic part
`weightedOperatorL` on `ζ i` plus the term of finite rank `weightedFiniteTermL` of the values at
the extra marks, `c` and `ė`; on the sphere `a`, to the elliptic part `sphereSobolevSuccL` on
`ξ a` plus the term of finite rank `sphereSobolevK` of the same argument. -/
@[simp]
theorem sobolevL_apply (u : sobolevDomain Φ 𝒜 κ r) :
    sobolevL w Φ hf 𝒜 κ r u =
      SobolevFormProduct.mk 𝒜
        (fun i ↦ (Φ i).weightedOperatorL κ r (u.val.1 i) +
          (Φ i).weightedFiniteTermL w κ r (sobolevPointEvalL Φ 𝒜 κ r u))
        (SphereFormProduct.ofPi fun a ↦ sphereSobolevSuccL (hf a) (𝒜 a) r 0 (u.val.2.1 a) +
          sphereSobolevK (hf a) (𝒜 a) r w (sobolevPointEvalL Φ 𝒜 κ r u)) :=
  -- By the definitions of `sobolevL` and `sobolevFiniteTermL`, and of the sum in the product.
  (rfl)

/-- **The weighted realization on a variation.** Let `κ` be an admissible weight of rate `δ`,
`2 < r < ∞`, and `v` a variation of `x` whose cylinder linearizations vanish for `|z.1|` large
(`hv`). Take on each sphere `a` a `C¹` section `ξ a` that reads the variation of `v.u` there and a
continuous one-form `η a` that reads the sphere linearization `x.sphereLinearization w v`, both
through `fiberEquiv`. The element of `sobolevDomain Φ 𝒜 κ r` made of the weighted cylinder
variations `Variation.weightedCylinderVariation`, the Sobolev sections of the `ξ a`, `deriv v.χ 0`
and `deriv v.e 0` (`Variation.mem_sobolevDomain`) is sent by `sobolevL`

* on the cylinder `i`, to the class in `L^r` of the weighted reading
  `z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderLinearization w v i z)` of the cylinder linearization;
* on the sphere `a`, to the Sobolev section of order `0` of `η a`. -/
theorem sobolevL_of_variation {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ)
    (hr : r ≠ ⊤) (v : x.Variation)
    (hv : ∀ i, ∃ R, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderLinearization w v i z = 0)
    {ξ : ∀ a : {a : x.domain.V // a ∉ range x.domain.cylinders},
      Cₛ^((0 + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); G,
      ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
          (f a)).Fiber⟯}
    (hξ : ∀ a y, ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).fiberEquiv y (ξ a y) =
      StableMap.variation I (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
        (fun τ z' ↦ v.u τ (x.domain.spherePoint z'.1.prop z'.2)) ⟨a, y⟩)
    {η : ∀ a : {a : x.domain.V // a ∉ range x.domain.cylinders},
      Cₛ^((0 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun y : OnePoint ℂ ↦
      TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ]
        ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
            (f a)).Fiber y⟯}
    (hη : ∀ a y ζ, ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).fiberEquiv y (η a y ζ) = x.sphereLinearization w v a.property y ζ) :
    letI u : sobolevDomain Φ 𝒜 κ r :=
      ⟨(fun i ↦ v.weightedCylinderVariation w h hr i (hv i),
          fun a ↦ SobolevSection.ofContMDiffSection (𝒜 a) volume r (0 + 1) (ξ a),
          deriv v.χ 0, deriv v.e 0),
        v.mem_sobolevDomain
          (fun i ↦ congrFun (v.coe_continuousValue_weightedCylinderVariation w h Fact.out hr i
            (hv i)))
          (fun a ↦ v.pullbackFiberEquivModel_toSection_ofContMDiffSection_eq_mapVariation
            (hξ a)) _⟩
    (∀ i, ⇑((sobolevL w Φ hf 𝒜 κ r u).1 i) =ᵐ[stripMeasure]
        fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (x.cylinderLinearization w v i z)) ∧
      ∀ a, ((sobolevL w Φ hf 𝒜 κ r u).2 a : SobolevSection (𝒜 a).tangentHom volume r 0) =
        SobolevSection.ofContMDiffSection (𝒜 a).tangentHom volume r 0 (η a) := by
  have := (Φ 0).finiteDimensional
  have hQ := sobolevPointEvalL_eq_mapVariation (𝒜 := 𝒜) v
    (fun i ↦ congrFun (v.coe_continuousValue_weightedCylinderVariation w h Fact.out hr i (hv i)))
    (fun a ↦ v.pullbackFiberEquivModel_toSection_ofContMDiffSection_eq_mapVariation (hξ a))
    (deriv v.χ 0) (deriv v.e 0)
  refine ⟨fun i ↦ ?_, fun a ↦ ?_⟩
  · rw [sobolevL_apply]
    dsimp only
    rw [hQ]
    exact v.coeFn_weightedOperatorL_add_weightedFiniteTermL w h hr i (hv i)
  · rw [sobolevL_apply]
    dsimp only
    rw [hQ]
    exact sphereSobolevSuccL_add_sphereSobolevK_of_variation (hf a) (𝒜 a) r w v (hξ a) (hη a)

end Realization

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
