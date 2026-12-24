/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Frames along the cylinders of a thickened Floer trajectory

To compare the linearized operator of a thickened Floer trajectory `x` with an operator on
weighted Sobolev spaces of maps into a fixed space, the tangent vectors of `M` along each cylinder
of `x` are read in a frame. This file defines these frames.

## Main definitions

* `SymplecticGeometry.IsUnitaryLoopFrame ω J γ ψ`: a smooth `1`-periodic family of invertible
  linear maps `ψ t : F → T_(γ t) M`, from a complex inner product space `F`, carrying `Complex.I`
  to `J` and `Im ⟪·, ·⟫` to `ω`: a loop of unitary frames along `γ`.
* `SymplecticGeometry.TendstoFrameLoop I u Φ l γ ψ`: a family of linear maps
  `Φ z : F → T_(u z) M` along `u : ℝ × ℝ → M` tends, along `l` in the first variable, to the
  family `ψ t : F → T_(γ t) M` along `γ`, together with its first derivatives, locally uniformly
  in the second variable, read in the charts of the tangent bundle at the points of `γ` (Tau Ceti's
  `TauCeti.Manifold.sectionCoord`).
* `SymplecticGeometry.Floer.ThickenedTrajectory.CylinderFrame x i F`: a frame along the cylinder
  `i` of `x`, a smooth family of invertible real-linear maps `Φ z : F → T_(x.u z) M` of period
  one in `t`, carrying `Complex.I` to the structure of the flow line `x.flowLine i`, carrying
  `Im ⟪·, ·⟫` to `ω` near both ends, and tending at both ends to loops of unitary frames along
  the periodic orbits of the ends.
* `CylinderFrame.limitFrameAtBot` and `CylinderFrame.limitFrameAtTop`: these loops of unitary
  frames.

## Main results

* `CylinderFrame.ext`: a frame is determined by its values.
* `CylinderFrame.eventually_isSymplecticFrame`: for every `R` large enough, a frame is a
  symplectic frame, in the sense of Tau Ceti's `TauCeti.SmoothTwoForm.IsSymplecticFrame`, on
  `R ≤ |s|`.
* `CylinderFrame.isUnitaryLoopFrame_limitFrameAtBot`,
  `CylinderFrame.tendstoFrameLoop_limitFrameAtBot` and their versions at `+∞`: the limits are
  loops of unitary frames, and the frame tends to them.
* `CylinderFrame.finrank_real_eq`: a frame exists only when `dim_ℝ T M = 2 dim_ℂ F`.

The condition near the ends asks for some `R` and holds for every larger one, so it can be
combined with the facts that the structure of the flow line is that of a vertex, and compatible
with `ω`, for `|s|` large (`JHSimplex.eventually_J_eq`, `JHSimplex.compatible`). Since the
conditions at the ends are propositions, a frame is determined by its values (`CylinderFrame.ext`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (unitary trivializations
  along Floer cylinders and their asymptotic orbits).
-/

public noncomputable section

open TauCeti TauCeti.Manifold Filter
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

section LoopFrame

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **A loop of unitary frames** along a map `γ : ℝ → M`, for a two-form `ω` and an almost
complex structure `J`: a family of invertible real-linear maps `ψ t : F → T_(γ t) M`, from a
complex inner product space `F`, of period one, smooth into the tangent bundle on each vector,
carrying multiplication by `Complex.I` to `J` and the symplectic form `Im ⟪·, ·⟫` of `F` to `ω`. -/
structure IsUnitaryLoopFrame (ω : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (γ : ℝ → M) (ψ : ℝ → F →L[ℝ] E) : Prop where
  /-- The frame is invertible at every time. -/
  isInvertible (t : ℝ) : (ψ t).IsInvertible
  /-- The frame has period one. -/
  periodic : Function.Periodic ψ 1
  /-- The frame is smooth into the tangent bundle on each vector. -/
  contMDiff (v : F) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞) fun t ↦ (⟨γ t, ψ t v⟩ : TangentBundle I M)
  /-- The frame carries multiplication by `Complex.I` to `J`. -/
  apply_I_smul (t : ℝ) (v : F) : ψ t (Complex.I • v) = J (γ t) (ψ t v)
  /-- The frame carries `Im ⟪·, ·⟫` to `ω`. -/
  isSymplecticFrame : SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F) γ
    fun t ↦ (isInvertible t).toContinuousLinearEquiv

end LoopFrame

section Tendsto

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (I) in
/-- **A family of frames along a map of the plane tends to a loop of frames at an end.** For
`u : ℝ × ℝ → M` and linear maps `Φ z : F → T_(u z) M`, a filter `l` on `ℝ` (`atTop` or `atBot`),
and linear maps `ψ t : F → T_(γ t) M` along `γ : ℝ → M`: for every time `t₀` and vector `v`, the
difference of the readings of `Φ (s, t) v` and of `ψ t v` in the chart of the tangent bundle at
`γ t₀` (`TauCeti.Manifold.sectionCoord`) tends to zero, together with its derivative, as `s`
tends along `l` and `t` tends to `t₀`. When `Φ` and `ψ` have period one in `t`, the convergence
is uniform in `t`, by compactness of the circle. -/
def TendstoFrameLoop (u : ℝ × ℝ → M) (Φ : ℝ × ℝ → F →L[ℝ] E) (l : Filter ℝ) (γ : ℝ → M)
    (ψ : ℝ → F →L[ℝ] E) : Prop :=
  ∀ (t₀ : ℝ) (v : F),
    Tendsto (fun z ↦
        sectionCoord ℝ (F := E) (V := TangentSpace I) u (fun z ↦ Φ z v) (γ t₀) z -
          sectionCoord ℝ (F := E) (V := TangentSpace I) γ (fun t ↦ ψ t v) (γ t₀) z.2)
        (l ×ˢ 𝓝 t₀) (𝓝 0) ∧
      Tendsto (fderiv ℝ fun z ↦
          sectionCoord ℝ (F := E) (V := TangentSpace I) u (fun z ↦ Φ z v) (γ t₀) z -
            sectionCoord ℝ (F := E) (V := TangentSpace I) γ (fun t ↦ ψ t v) (γ t₀) z.2)
        (l ×ˢ 𝓝 t₀) (𝓝 0)

theorem tendstoFrameLoop_iff {u : ℝ × ℝ → M} {Φ : ℝ × ℝ → F →L[ℝ] E} {l : Filter ℝ}
    {γ : ℝ → M} {ψ : ℝ → F →L[ℝ] E} :
    TendstoFrameLoop I u Φ l γ ψ ↔ ∀ (t₀ : ℝ) (v : F),
      Tendsto (fun z ↦
          sectionCoord ℝ (F := E) (V := TangentSpace I) u (fun z ↦ Φ z v) (γ t₀) z -
            sectionCoord ℝ (F := E) (V := TangentSpace I) γ (fun t ↦ ψ t v) (γ t₀) z.2)
          (l ×ˢ 𝓝 t₀) (𝓝 0) ∧
        Tendsto (fderiv ℝ fun z ↦
            sectionCoord ℝ (F := E) (V := TangentSpace I) u (fun z ↦ Φ z v) (γ t₀) z -
              sectionCoord ℝ (F := E) (V := TangentSpace I) γ (fun t ↦ ψ t v) (γ t₀) z.2)
          (l ×ˢ 𝓝 t₀) (𝓝 0) :=
  Iff.rfl

end Tendsto

namespace Floer

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

variable (x : ThickenedTrajectory σ p q β h 𝔰 A) (i : Fin (x.domain.length + 1))
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **A frame along a cylinder of a thickened trajectory**, read in a complex inner product space
`F`: a family of invertible real-linear maps `Φ (s, t) : F → T_y M`, for `y` the value of `x.u` at
the point `(s, t)` of the cylinder `i`, which

* is smooth as a map into the tangent bundle on each vector,
* has period one in `t`,
* carries multiplication by `Complex.I` to the almost complex structure of the flow line
  `x.flowLine i` at the time `s`,
* carries the symplectic form `Im ⟪·, ·⟫` of `F` to `ω` for `R ≤ |s|`, for some `R`, in the
  sense of Tau Ceti's `TauCeti.SmoothTwoForm.IsSymplecticFrame`,
* tends at `-∞` and at `+∞`, in the sense of `TendstoFrameLoop`, to loops of unitary frames
  (`IsUnitaryLoopFrame`) along the periodic orbits at the two ends of the cylinder, for the
  almost complex structures of their vertices.

Such a frame forces `dim_ℝ T M = 2 dim_ℂ F` (`CylinderFrame.finrank_real_eq`). -/
structure CylinderFrame where
  /-- The linear maps of the frame, at the points of coordinates `(s, t)` of the cylinder. -/
  toFun : ℝ × ℝ → F →L[ℝ] E
  isInvertible' (z : ℝ × ℝ) : (toFun z).IsInvertible
  contMDiff' (v : F) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
    fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), toFun z v⟩ : TangentBundle I M)
  apply_add_one' (s t : ℝ) : toFun (s, t + 1) = toFun (s, t)
  apply_I_smul' (z : ℝ × ℝ) (v : F) : toFun z (Complex.I • v) =
    σ.J ((x.flowLine i).curve z.1) (x.u (x.domain.cylinderPoint i z)) (toFun z v)
  exists_isSymplecticFrame' : ∃ R : ℝ, SmoothTwoForm.IsSymplecticFrame ω
    (imInnerSymplecticForm F) (fun z : {z : ℝ × ℝ // R ≤ |z.1|} ↦
      x.u (x.domain.cylinderPoint i z)) fun z ↦ (isInvertible' z).toContinuousLinearEquiv
  exists_tendsto_atBot' : ∃ ψ : ℝ → F →L[ℝ] E,
    IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val ψ ∧
      TendstoFrameLoop I (fun z ↦ x.u (x.domain.cylinderPoint i z)) toFun atBot
        (x.orbit i.castSucc).2.val ψ
  exists_tendsto_atTop' : ∃ ψ : ℝ → F →L[ℝ] E,
    IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val ψ ∧
      TendstoFrameLoop I (fun z ↦ x.u (x.domain.cylinderPoint i z)) toFun atTop
        (x.orbit i.succ).2.val ψ

namespace CylinderFrame

variable {x i F}

instance : CoeFun (x.CylinderFrame i F) fun _ ↦ ℝ × ℝ → F →L[ℝ] E :=
  ⟨CylinderFrame.toFun⟩

variable (Φ : x.CylinderFrame i F)

@[simp]
theorem toFun_eq_coe : Φ.toFun = ⇑Φ :=
  (rfl)

/-- A frame along a cylinder is determined by its values. -/
@[ext]
theorem ext {Φ Ψ : x.CylinderFrame i F} (h : ∀ z, Φ z = Ψ z) : Φ = Ψ := by
  obtain ⟨Φ, _⟩ := Φ
  obtain ⟨Ψ, _⟩ := Ψ
  obtain rfl : Φ = Ψ := funext h
  rfl

/-- A frame is invertible at every point. -/
theorem isInvertible (z : ℝ × ℝ) : (Φ z).IsInvertible :=
  Φ.isInvertible' z

/-- A frame is smooth as a map into the tangent bundle on each vector. -/
theorem contMDiff (v : F) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
    fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z v⟩ : TangentBundle I M) :=
  Φ.contMDiff' v

/-- A frame has period one in `t`. -/
@[simp]
theorem apply_add_one (s t : ℝ) : Φ (s, t + 1) = Φ (s, t) :=
  Φ.apply_add_one' s t

/-- A frame carries multiplication by `Complex.I` to the almost complex structure of the flow
line of the cylinder. -/
theorem apply_I_smul (z : ℝ × ℝ) (v : F) : Φ z (Complex.I • v) =
    σ.J ((x.flowLine i).curve z.1) (x.u (x.domain.cylinderPoint i z)) (Φ z v) :=
  Φ.apply_I_smul' z v

/-- The value of a frame at a point, as a continuous linear equivalence. -/
def toEquiv (z : ℝ × ℝ) : F ≃L[ℝ] E :=
  (Φ.isInvertible z).toContinuousLinearEquiv

@[simp]
theorem coe_toEquiv (z : ℝ × ℝ) : (Φ.toEquiv z : F →L[ℝ] E) = Φ z :=
  (Φ.isInvertible z).coe_toContinuousLinearEquiv

@[simp]
theorem toEquiv_apply (z : ℝ × ℝ) (v : F) : Φ.toEquiv z v = Φ z v :=
  (Φ.isInvertible z).toContinuousLinearEquiv_apply v

/-- **A frame is symplectic near the ends**: for every `R` large enough, on `R ≤ |s|` it carries
`Im ⟪·, ·⟫` to `ω`, as a symplectic frame along the map. -/
theorem eventually_isSymplecticFrame : ∀ᶠ R in atTop,
    SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F)
      (fun z : {z : ℝ × ℝ // R ≤ |z.1|} ↦ x.u (x.domain.cylinderPoint i z))
      fun z ↦ Φ.toEquiv z := by
  obtain ⟨R₀, hR₀⟩ := Φ.exists_isSymplecticFrame'
  filter_upwards [eventually_ge_atTop R₀] with R hR
  exact hR₀.comp (g := fun z : {z : ℝ × ℝ // R ≤ |z.1|} ↦ ⟨z.val, hR.trans z.property⟩)
    (continuous_subtypeVal.subtype_mk _)

/-- A frame exists only when the real dimension of `M` is twice the complex dimension of
`F`. -/
theorem finrank_real_eq (Φ : x.CylinderFrame i F) :
    Module.finrank ℝ E = 2 * Module.finrank ℂ F := by
  rw [← (Φ.toEquiv 0).toLinearEquiv.finrank_eq, finrank_real_of_complex]

/-! ### The limits at the ends -/

/-- The loop of unitary frames along the periodic orbit at the end `-∞` of the cylinder to which
a frame tends. -/
def limitFrameAtBot : ℝ → F →L[ℝ] E :=
  Φ.exists_tendsto_atBot'.choose

/-- The loop of unitary frames along the periodic orbit at the end `+∞` of the cylinder to which
a frame tends. -/
def limitFrameAtTop : ℝ → F →L[ℝ] E :=
  Φ.exists_tendsto_atTop'.choose

/-- The limit of a frame at `-∞` is a loop of unitary frames along the orbit at that end, for the
almost complex structure of its vertex. -/
theorem isUnitaryLoopFrame_limitFrameAtBot :
    IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val
      Φ.limitFrameAtBot :=
  Φ.exists_tendsto_atBot'.choose_spec.1

/-- The limit of a frame at `+∞` is a loop of unitary frames along the orbit at that end, for the
almost complex structure of its vertex. -/
theorem isUnitaryLoopFrame_limitFrameAtTop :
    IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val
      Φ.limitFrameAtTop :=
  Φ.exists_tendsto_atTop'.choose_spec.1

/-- A frame tends at `-∞` to its limit loop of frames, in `C¹` and uniformly in `t`. -/
theorem tendstoFrameLoop_limitFrameAtBot :
    TendstoFrameLoop I (fun z ↦ x.u (x.domain.cylinderPoint i z)) Φ atBot
      (x.orbit i.castSucc).2.val Φ.limitFrameAtBot :=
  Φ.exists_tendsto_atBot'.choose_spec.2

/-- A frame tends at `+∞` to its limit loop of frames, in `C¹` and uniformly in `t`. -/
theorem tendstoFrameLoop_limitFrameAtTop :
    TendstoFrameLoop I (fun z ↦ x.u (x.domain.cylinderPoint i z)) Φ atTop
      (x.orbit i.succ).2.val Φ.limitFrameAtTop :=
  Φ.exists_tendsto_atTop'.choose_spec.2

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
