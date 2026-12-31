/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Domain
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate

/-!
# The cores of the components of the moved domain

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter and `ρ₀` a radius. The
moved domain `g.deformDomain` has the components of `x.domain`, with the special points moved to
the positions `y` of `g`. The core `g.core ρ₀ v` of a component `v` is the set of points `z` of
its sphere `OnePoint ℂ` that lie outside the open disc of radius `ρ₀` about each special point
`c` of `v` in the moved domain, flag points and marks alike. The disc about `c` is measured in
the Möbius coordinate `OnePoint.centeredMatrix c`, that is in `z - c` for finite `c` and in `1 / z`
for `c = ∞`, as `StableCurve.TreeCurve.centeredCoord` measures the necks of the plumbing. In
homogeneous coordinates, `z` lies outside that disc when the vector
`![a, b] = adjugate (OnePoint.centeredMatrix c) *ᵥ OnePoint.toHomogeneous z` satisfies
`ρ₀ * ‖b‖ ≤ ‖a‖`, the form in which `StableCurve.TreeCurve.offNecks` states its discs.

Following [Pardon2016], §C.4, the later steps of the gluing keep each old component at its own
scale, away from its special points; the cores are the parts of the components that they keep.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.core`: the core of a component.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.coe_mem_core_iff` and
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.infty_mem_core_iff`: membership in the
  core as explicit inequalities, `ρ₀ ≤ ‖w - a‖` at a finite special point `a` and `ρ₀ * ‖w‖ ≤ 1`
  at a special point `∞`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.isClosed_core` and
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.isCompact_core`: the core is closed,
  hence compact.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.notMem_core_of_mem_specialPoints`:
  for `0 < ρ₀`, the core contains no special point.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.core_cylinders_subset`: the core of a
  cylinder lies in the compact annulus `ρ₀ ≤ ‖w‖ ≤ ρ₀⁻¹` of `ℂ`, so it misses both ends.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.core_zero`: at `g = 0`, the core is
  taken about the special points of `x.domain`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4.
-/

public noncomputable section

open Set Metric TauCeti
open scoped Matrix OnePoint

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

variable (g : x.GluingParam) (ρ₀ : ℝ) (v : x.domain.V)

/-- **The core of a component of the moved domain.** The points `z` of the component `v` that
lie outside the open disc of radius `ρ₀` about every special point `c` of `v` in the moved
domain `g.deformDomain`, the disc being measured in the Möbius coordinate
`OnePoint.centeredMatrix c`: with `![a, b]` the coordinates
`adjugate (OnePoint.centeredMatrix c) *ᵥ OnePoint.toHomogeneous z` of `z` at `c`,
`ρ₀ * ‖b‖ ≤ ‖a‖`. -/
def core : Set (OnePoint ℂ) :=
  {z | ∀ c ∈ g.deformDomain.marking.specialPoints v,
    ρ₀ * ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 1‖ ≤
      ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 0‖}

variable {g ρ₀ v}

theorem mem_core_iff {z : OnePoint ℂ} : z ∈ g.core ρ₀ v ↔
    ∀ c ∈ g.deformDomain.marking.specialPoints v,
      ρ₀ * ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 1‖ ≤
        ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 0‖ :=
  Iff.rfl

/-- **Membership in the core at a finite point**, as explicit inequalities: `w` lies at distance
at least `ρ₀` from every finite special point `a` of `v`, and, if `∞` is a special point of `v`,
`ρ₀ * ‖w‖ ≤ 1`, that is `w` lies outside the disc `‖1 / w‖ < ρ₀` about `∞`. -/
theorem coe_mem_core_iff {w : ℂ} : (w : OnePoint ℂ) ∈ g.core ρ₀ v ↔
    (∀ a : ℂ, (a : OnePoint ℂ) ∈ g.deformDomain.marking.specialPoints v → ρ₀ ≤ ‖w - a‖) ∧
      (∞ ∈ g.deformDomain.marking.specialPoints v → ρ₀ * ‖w‖ ≤ 1) := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun ha ↦ ?_⟩, fun ⟨h₁, h₂⟩ c hc ↦ ?_⟩
  · simpa [Matrix.adjugate_fin_two, sub_eq_add_neg] using h _ ha
  · simpa [Matrix.adjugate_fin_two] using h _ ha
  · induction c using OnePoint.rec with
    | infty => simpa [Matrix.adjugate_fin_two] using h₂ hc
    | coe a => simpa [Matrix.adjugate_fin_two, sub_eq_add_neg] using h₁ a hc

/-- **Membership of `∞` in the core**: `∞` lies in the core unless it is a special point of `v`
and `0 < ρ₀`. -/
theorem infty_mem_core_iff : ∞ ∈ g.core ρ₀ v ↔
    (∞ ∈ g.deformDomain.marking.specialPoints v → ρ₀ ≤ 0) := by
  refine ⟨fun h ha ↦ by simpa [Matrix.adjugate_fin_two] using h _ ha, fun h c hc ↦ ?_⟩
  induction c using OnePoint.rec with
  | infty => simpa [Matrix.adjugate_fin_two] using h hc
  | coe a => simp [Matrix.adjugate_fin_two]

/-- **The core is closed** in the sphere `OnePoint ℂ`: it is the intersection of finitely many
complements of Möbius images of open discs. -/
theorem isClosed_core : IsClosed (g.core ρ₀ v) := by
  set A : OnePoint ℂ → GL (Fin 2) ℂ := fun c ↦
    (Matrix.GeneralLinearGroup.mkOfDetNeZero _ (OnePoint.det_centeredMatrix_ne_zero c)).adjugate
  -- The point `z` lies outside the disc about `c` when `A c • z` lies outside the disc about `0`.
  have key : ∀ c z : OnePoint ℂ,
      ρ₀ * ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 1‖ ≤
          ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 0‖ ↔
        A c • z ∉ ((↑) : ℂ → OnePoint ℂ) '' ball 0 ρ₀ := fun c z ↦ by
    classical
    rw [← OnePoint.ofHomogeneous_mulVec_toHomogeneous, Matrix.GeneralLinearGroup.coe_adjugate,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, OnePoint.ofHomogeneous_mem_image_coe_ball_iff,
      not_lt]
  have : g.core ρ₀ v = ⋂ c ∈ g.deformDomain.marking.specialPoints v,
      (fun z ↦ A c • z) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' ball 0 ρ₀)ᶜ := by
    ext z
    simp only [mem_core_iff, mem_iInter, mem_preimage, mem_compl_iff, key]
  rw [this]
  exact isClosed_biInter fun c _ ↦
    (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl.preimage (continuous_const_smul _)

/-- **The core is compact**, being closed in the sphere. -/
theorem isCompact_core : IsCompact (g.core ρ₀ v) :=
  isClosed_core.isCompact

/-- **The core contains no special point**: for `0 < ρ₀`, a special point `c` of `v` lies in the
disc of radius `ρ₀` about itself. -/
theorem notMem_core_of_mem_specialPoints (hρ₀ : 0 < ρ₀) {c : OnePoint ℂ}
    (hc : c ∈ g.deformDomain.marking.specialPoints v) : c ∉ g.core ρ₀ v := fun h ↦ by
  have hle := h c hc
  rw [← OnePoint.centeredMatrix_mulVec_zero_one, Matrix.adjugate_mulVec_mulVec] at hle
  have hdet := OnePoint.det_centeredMatrix_ne_zero c
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, norm_zero, mul_one] at hle
  exact hle.not_gt (by positivity)

/-- **The core of a cylinder lies in a compact annulus of `ℂ`**: since `0` and `∞` are special
points of every cylinder, for `0 < ρ₀` its core consists of finite points `w` with
`ρ₀ ≤ ‖w‖ ≤ ρ₀⁻¹`. -/
theorem core_cylinders_subset (hρ₀ : 0 < ρ₀) (i : Fin (x.domain.length + 1)) :
    g.core ρ₀ (x.domain.cylinders i) ⊆
      ((↑) : ℂ → OnePoint ℂ) '' (closedBall 0 ρ₀⁻¹ \ ball 0 ρ₀) := by
  have h0 := g.coe_zero_mem_specialPoints_deformDomain_cylinders i
  have hinf := g.infty_mem_specialPoints_deformDomain_cylinders i
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact absurd hz (notMem_core_of_mem_specialPoints hρ₀ hinf)
  | coe w =>
    obtain ⟨h₁, h₂⟩ := coe_mem_core_iff.1 hz
    refine ⟨w, ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff]
      calc ‖w‖ = ρ₀⁻¹ * (ρ₀ * ‖w‖) := by field_simp
        _ ≤ ρ₀⁻¹ * 1 := by gcongr; exact h₂ hinf
        _ = ρ₀⁻¹ := mul_one _
    · simpa using h₁ 0 h0

/-- **The core of a cylinder misses its end `0`**, for `0 < ρ₀`. -/
theorem coe_zero_notMem_core_cylinders (hρ₀ : 0 < ρ₀) (i : Fin (x.domain.length + 1)) :
    ((0 : ℂ) : OnePoint ℂ) ∉ g.core ρ₀ (x.domain.cylinders i) :=
  notMem_core_of_mem_specialPoints hρ₀ (g.coe_zero_mem_specialPoints_deformDomain_cylinders i)

/-- **The core of a cylinder misses its end `∞`**, for `0 < ρ₀`. -/
theorem infty_notMem_core_cylinders (hρ₀ : 0 < ρ₀) (i : Fin (x.domain.length + 1)) :
    ∞ ∉ g.core ρ₀ (x.domain.cylinders i) :=
  notMem_core_of_mem_specialPoints hρ₀ (g.infty_mem_specialPoints_deformDomain_cylinders i)

/-- **The core at the parameter `0`** is taken about the special points of `x.domain`, which no
gluing parameter has moved. -/
theorem core_zero : (0 : x.GluingParam).core ρ₀ v =
    {z | ∀ c ∈ x.domain.marking.specialPoints v,
      ρ₀ * ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 1‖ ≤
        ‖((OnePoint.centeredMatrix c).adjugate *ᵥ OnePoint.toHomogeneous z) 0‖} := by
  ext z
  rw [mem_core_iff, specialPoints_deformDomain_zero, mem_ofPred_eq]

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
