/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.SeminormOn
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.ReadBack
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic

/-!
# The seminorms of the sphere cores of the glued domain

Let `x` be a thickened trajectory and `g : x.GluingParam` a gluing parameter. On a sphere `a` of
`x.domain`, the weighted realization `x.sobolevL` measures sections in Tau Ceti's Sobolev space
`TauCeti.SobolevSection (𝒜 a) volume r 1` and `(0,1)`-forms in
`TauCeti.zeroOneSobolevSections (𝒜 a) volume r 0`, for a finite bundle atlas `𝒜 a`
(`Thickening/Regular/Sobolev/Weighted/Realization.lean`). This file measures them in the same
way, but only over the core `g.deformDomain.core ρ₀ a` of `a` in the moved domain
(`Gluing/Core.lean`): each chart component is measured on the part of the chart image over the
interior of the core, and the components are combined, as in Tau Ceti's norm, by their maximum
(`TauCeti.SobolevSection.seminormOn`). The boundary of the core, finitely many circles, plays no
role: only the interior is used.

The two seminorms, `GluingParam.sphereCoreSeminorm` on sections and
`GluingParam.sphereCoreFormSeminorm` on `(0,1)`-forms, are bounded by the norms
(`GluingParam.sphereCoreSeminorm_le_norm`, `GluingParam.sphereCoreFormSeminorm_le_norm`), and
depend only on what a Sobolev section is on the core: elements represented by sections, or
one-forms, that agree on the core have the same seminorm (`GluingParam.sphereCoreSeminorm_congr`,
`GluingParam.sphereCoreFormSeminorm_congr`). In particular, if two sections of the glued domain
have the same read-back `GluingParam.coreSection` to the core, or two one-forms the same read-back
`GluingParam.coreForm` (`Gluing/ReadBack.lean`), then elements represented on the core by these
read-backs, through any fibrewise map, have the same seminorm
(`GluingParam.sphereCoreSeminorm_congr_coreSection`,
`GluingParam.sphereCoreFormSeminorm_congr_coreForm`).

Following [Pardon2016], §C.4, each old component keeps its own scale in the glued curve, so the
cores are measured with the atlas of their own component.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereCoreSeminorm`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereCoreFormSeminorm`: the Sobolev
  seminorms over the core of a component, on sections and on `(0,1)`-forms.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereCoreSeminorm_le_norm`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereCoreFormSeminorm_le_norm`: the
  bounds by the norms.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereCoreSeminorm_congr`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereCoreFormSeminorm_congr`: the
  seminorms depend only on the sections over the core.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereCoreSeminorm_congr_coreSection`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.sphereCoreFormSeminorm_congr_coreForm`:
  the same, for elements that read the read-backs on the core.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4.
-/

public noncomputable section

open TauCeti MeasureTheory Bundle
open scoped Manifold ENNReal TauCeti.ComplexManifold VectorBundle.ComplexToReal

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
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {V : OnePoint ℂ → Type*} [TopologicalSpace (TotalSpace G V)] [∀ z, AddCommGroup (V z)]
  [∀ z, Module ℂ (V z)] [∀ z, TopologicalSpace (V z)] [FiberBundle G V] [VectorBundle ℂ G V]
  (𝒜 : FiniteBundleAtlas ℂ (OnePoint ℂ) G V) (r : ℝ≥0∞) [Fact (1 ≤ r)]

/-! ### The seminorm on sections -/

/-- **The seminorm of a sphere core on sections**: the Sobolev seminorm `W^{1,r}` over the
interior of the core `g.deformDomain.core ρ₀ v` of the component `v`, of an element of Tau Ceti's
`TauCeti.SobolevSection 𝒜 volume r 1`: the maximum over the charts of `𝒜` and the components of
the `W^{1,r}` norms on the part of the chart image over the interior of the core. -/
def sphereCoreSeminorm (ρ₀ : ℝ) (v : x.domain.V) :
    Seminorm ℝ (SobolevSection 𝒜 volume r 1) :=
  SobolevSection.seminormOn 𝒜 volume r 1 (isOpen_interior (s := g.deformDomain.core ρ₀ v))

theorem sphereCoreSeminorm_def (ρ₀ : ℝ) (v : x.domain.V) :
    g.sphereCoreSeminorm 𝒜 r ρ₀ v =
      SobolevSection.seminormOn 𝒜 volume r 1 (isOpen_interior (s := g.deformDomain.core ρ₀ v)) :=
  (rfl)

/-- The seminorm of a sphere core is at most the norm of `W^{1,r}`. -/
theorem sphereCoreSeminorm_le_norm (ρ₀ : ℝ) (v : x.domain.V) (w : SobolevSection 𝒜 volume r 1) :
    g.sphereCoreSeminorm 𝒜 r ρ₀ v w ≤ ‖w‖ :=
  SobolevSection.seminormOn_le_norm _ _ _ _ _ w

variable {g 𝒜 r} in
/-- **The seminorm of a sphere core depends only on the section over the core**: elements of
`W^{1,r}` represented by sections that agree on the core have the same seminorm. -/
theorem sphereCoreSeminorm_congr {ρ₀ : ℝ} {v : x.domain.V} {w w' : SobolevSection 𝒜 volume r 1}
    {s s' : ∀ z, V z} (hs : w.Represents s) (hs' : w'.Represents s')
    (h : ∀ z ∈ g.deformDomain.core ρ₀ v, s z = s' z) :
    g.sphereCoreSeminorm 𝒜 r ρ₀ v w = g.sphereCoreSeminorm 𝒜 r ρ₀ v w' :=
  SobolevSection.seminormOn_congr hs hs' fun z hz ↦ h z (interior_subset hz)

variable {g 𝒜 r} in
/-- **The seminorm of a sphere core sees only the read-back**: let `ξ` and `ξ'` be sections of
the glued domain with values in `W` that have the same read-back `GluingParam.coreSection` to the
core of `v`, and let `w` and `w'` be represented by sections `s` and `s'` that read these
read-backs on the core through a fibrewise map `Ψ`. Then `w` and `w'` have the same seminorm. -/
theorem sphereCoreSeminorm_congr_coreSection
    (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
      g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {ρ₀ : ℝ} {v : x.domain.V} {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {ξ ξ' : NodalGluing.GluedCurve (g.glueDomain hr).data → W}
    (hξ : g.coreSection hr ρ₀ v ξ = g.coreSection hr ρ₀ v ξ')
    (Ψ : ∀ z : g.deformDomain.core ρ₀ v, W → V z) {w w' : SobolevSection 𝒜 volume r 1}
    {s s' : ∀ z, V z} (hs : w.Represents s) (hs' : w'.Represents s')
    (hsξ : ∀ z : g.deformDomain.core ρ₀ v, s z = Ψ z (g.coreSection hr ρ₀ v ξ z))
    (hsξ' : ∀ z : g.deformDomain.core ρ₀ v, s' z = Ψ z (g.coreSection hr ρ₀ v ξ' z)) :
    g.sphereCoreSeminorm 𝒜 r ρ₀ v w = g.sphereCoreSeminorm 𝒜 r ρ₀ v w' :=
  sphereCoreSeminorm_congr hs hs' fun z hz ↦ by
    rw [hsξ ⟨z, hz⟩, hsξ' ⟨z, hz⟩, hξ]

/-! ### The seminorm on `(0,1)`-forms -/

variable [∀ z, IsTopologicalAddGroup (V z)] [∀ z, ContinuousSMul ℂ (V z)]

/-- **The seminorm of a sphere core on `(0,1)`-forms**: the Sobolev seminorm `L^r` over the
interior of the core `g.deformDomain.core ρ₀ v` of the component `v`, of an element of Tau Ceti's
`TauCeti.zeroOneSobolevSections 𝒜 volume r 0`, measured in the atlas `𝒜.tangentHom` of one-forms
as `TauCeti.SobolevSection.seminormOn`. -/
def sphereCoreFormSeminorm (ρ₀ : ℝ) (v : x.domain.V) :
    Seminorm ℝ (zeroOneSobolevSections 𝒜 volume r 0) :=
  (SobolevSection.seminormOn 𝒜.tangentHom volume r 0
    (isOpen_interior (s := g.deformDomain.core ρ₀ v))).comp
    (zeroOneSobolevSections 𝒜 volume r 0).subtype

theorem sphereCoreFormSeminorm_apply (ρ₀ : ℝ) (v : x.domain.V)
    (θ : zeroOneSobolevSections 𝒜 volume r 0) :
    g.sphereCoreFormSeminorm 𝒜 r ρ₀ v θ =
      SobolevSection.seminormOn 𝒜.tangentHom volume r 0
        (isOpen_interior (s := g.deformDomain.core ρ₀ v)) θ :=
  (rfl)

/-- The seminorm of a sphere core on `(0,1)`-forms is at most the norm of `L^r`. -/
theorem sphereCoreFormSeminorm_le_norm (ρ₀ : ℝ) (v : x.domain.V)
    (θ : zeroOneSobolevSections 𝒜 volume r 0) : g.sphereCoreFormSeminorm 𝒜 r ρ₀ v θ ≤ ‖θ‖ := by
  rw [sphereCoreFormSeminorm_apply, ← Submodule.norm_coe]
  exact SobolevSection.seminormOn_le_norm _ _ _ _ _ _

variable {g 𝒜 r} in
/-- **The seminorm of a sphere core on `(0,1)`-forms depends only on the form over the core**:
`(0,1)`-forms represented by one-forms that agree on the core have the same seminorm. -/
theorem sphereCoreFormSeminorm_congr {ρ₀ : ℝ} {v : x.domain.V}
    {θ θ' : zeroOneSobolevSections 𝒜 volume r 0}
    {η η' : ∀ z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V z}
    (hη : (θ : SobolevSection 𝒜.tangentHom volume r 0).Represents η)
    (hη' : (θ' : SobolevSection 𝒜.tangentHom volume r 0).Represents η')
    (h : ∀ z ∈ g.deformDomain.core ρ₀ v, η z = η' z) :
    g.sphereCoreFormSeminorm 𝒜 r ρ₀ v θ = g.sphereCoreFormSeminorm 𝒜 r ρ₀ v θ' :=
  SobolevSection.seminormOn_congr hη hη' fun z hz ↦ h z (interior_subset hz)

variable {g 𝒜 r} in
/-- **The seminorm of a sphere core on `(0,1)`-forms sees only the read-back**: let `ζ` and `ζ'`
be one-forms of the glued domain with the same read-back `GluingParam.coreForm` to the core of
`v`, and let `θ` and `θ'` be represented by one-forms `η` and `η'` that read these read-backs on
the core through a fibrewise map `Ψ`. Then `θ` and `θ'` have the same seminorm. -/
theorem sphereCoreFormSeminorm_congr_coreForm
    (hr : ∃ r, g.deformDomain.NeckDiscs g.deformDomain.centeredCoord
      g.deformDomain.specialVector (g.deformDomain.glueParam g.glueBreakParam g.nodeParam) r)
    {ρ₀ : ℝ} {v : x.domain.V} {U : (g.glueDomain hr).V → OnePoint ℂ → Type*}
    [∀ w z, AddCommGroup (U w z)] [∀ w z, Module ℝ (U w z)] [∀ w z, TopologicalSpace (U w z)]
    {ζ ζ' : ∀ w z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] U w z}
    (hζ : g.coreForm hr ρ₀ v ζ = g.coreForm hr ρ₀ v ζ')
    (Ψ : ∀ z : g.deformDomain.core ρ₀ v,
      (TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ) →L[ℝ]
        U (g.coreClass hr v) (g.coreMoebius v • (z : OnePoint ℂ))) →
      (TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ) →L[ℝ] V z))
    {θ θ' : zeroOneSobolevSections 𝒜 volume r 0}
    {η η' : ∀ z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V z}
    (hη : (θ : SobolevSection 𝒜.tangentHom volume r 0).Represents η)
    (hη' : (θ' : SobolevSection 𝒜.tangentHom volume r 0).Represents η')
    (hηζ : ∀ z : g.deformDomain.core ρ₀ v, η z = Ψ z (g.coreForm hr ρ₀ v ζ z))
    (hηζ' : ∀ z : g.deformDomain.core ρ₀ v, η' z = Ψ z (g.coreForm hr ρ₀ v ζ' z)) :
    g.sphereCoreFormSeminorm 𝒜 r ρ₀ v θ = g.sphereCoreFormSeminorm 𝒜 r ρ₀ v θ' :=
  sphereCoreFormSeminorm_congr hη hη' fun z hz ↦ by
    rw [hηζ ⟨z, hz⟩, hηζ' ⟨z, hz⟩, hζ]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
