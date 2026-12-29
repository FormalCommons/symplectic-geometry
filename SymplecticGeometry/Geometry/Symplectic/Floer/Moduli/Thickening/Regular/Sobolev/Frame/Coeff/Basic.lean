/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.TorsionFree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Comparison
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Periodic

/-!
# The coefficient field of a cylinder frame

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
`x`. Read in `Φ`, the linearized operator of `x` on that cylinder, Tau Ceti's covariant
linearization `D = ω.floerLinearization cov` of the Floer operator for the structure and the
Hamiltonian of the flow line `x.flowLine i`, plus the term of order zero
`Z = x.cylinderFrozenDeriv i z cov` of `cylinderLinearization_eq_floerLinearization_add`, becomes
a first-order operator `Φ⁻¹ (D + Z) Φ` on maps `ℝ × ℝ → F`. This file defines its coefficient field
on jets `(ζ, ∂ₛζ, ∂ₜζ)`.

## Main definitions

* `CylinderFrame.zeroOrderCoeff Φ cov`: the coefficient of order zero of this operator, whose
  value at `z` sends `a` to `(Φ z)⁻¹ (D (w ↦ Φ w a) z + Z (Φ z a))`: Tau Ceti's coefficient
  `TauCeti.SmoothTwoForm.floerFrameCoeff` of `D` in the frame, plus `(Φ z)⁻¹ ∘ Z ∘ Φ z`.
* `CylinderFrame.frameCoeffOf Φ cov`: for a connection `cov` on `TM`, the field
  `ℝ × ℝ → F × F × F →L[ℝ] F` of the operator, Tau Ceti's `TauCeti.firstOrderJetCoeff` for
  `∂ₛ + i ∂ₜ` and the coefficient of order zero; its value at `z` on `(a, b, c)` is
  `b + Complex.I • c + (Φ z)⁻¹ (D (w ↦ Φ w a) z + Z (Φ z a))`.
* `CylinderFrame.frameCoeff Φ`: the same field for the smooth torsion-free connection
  `CovariantDerivative.torsionFreeConnection I M`.

## Main results

* `CylinderFrame.apply_frameCoeffOf`: on the jet of a map `ζ` differentiable along the two
  coordinate lines through `z`, `Φ z` carries the value of `frameCoeffOf Φ cov` to
  `D (w ↦ Φ w (ζ w)) z + Z (Φ z (ζ z))`; `CylinderFrame.apply_frameCoeffOf_jet` is the same on
  Tau Ceti's `TauCeti.StripSobolev.jet` of a differentiable map.
* `CylinderFrame.frameCoeffOf_apply_zero_fst`: the principal part is `∂ₛ + i ∂ₜ`.
* `CylinderFrame.frameCoeffOf_add_one`: the field has period one in `t`.
* the same for `frameCoeff`.

## Implementation notes

The first summand of the coefficient of order zero is Tau Ceti's coefficient
`TauCeti.SmoothTwoForm.floerFrameCoeff` of `D` in the frame, and the defining property of the
field comes from Tau Ceti's
`TauCeti.SmoothTwoForm.floerLinearization_apply_eq_apply_floerFrameCoeff`,
which writes `D (w ↦ Φ w (ζ w))` as `Φ z (∂ₛζ + Complex.I • ∂ₜζ + C ζ)` for a frame carrying
multiplication by `Complex.I` to `J` (`CylinderFrame.apply_I_smul`). Tau Ceti's
`TauCeti.StripSobolev.frameJetCoeff` does the same for a frame valued in a fixed space, through
`fderiv ℝ Φ`; the values of a cylinder frame lie in the tangent spaces of `M` along `x.u`, read
in `E` but in a chart that moves with the point, so the derivative of the frame is the covariant
one, which is what `floerFrameCoeff` uses. The period of the coefficient comes from Tau Ceti's
`TauCeti.SmoothTwoForm.floerFrameCoeff_add_of_forall_eq`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator
  in a unitary trivialization along a Floer cylinder).
-/

public noncomputable section

open TauCeti TauCeti.Manifold
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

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
  {x : ThickenedTrajectory σ p q β h 𝔰 A} {i : Fin (x.domain.length + 1)}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace CylinderFrame

variable (Φ : x.CylinderFrame i F)

variable (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))

/-- The coefficient of order zero of the operator read in the frame: the map
`a ↦ (Φ z)⁻¹ (D (w ↦ Φ w a) z + Z (Φ z a))`. Its first summand is Tau Ceti's coefficient
`TauCeti.SmoothTwoForm.floerFrameCoeff` of `D` in the frame. -/
def zeroOrderCoeff (z : ℝ × ℝ) : F →L[ℝ] F :=
  haveI := Φ.finiteDimensional
  ω.floerFrameCoeff cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
      (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i) (fun w ↦ Φ w) z +
    ((Φ.toEquiv z).symm : E →L[ℝ] F) ∘L x.cylinderFrozenDeriv i z cov ∘L Φ z

theorem zeroOrderCoeff_def (z : ℝ × ℝ) :
    Φ.zeroOrderCoeff cov z =
      haveI := Φ.finiteDimensional
      ω.floerFrameCoeff cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i)
          (fun w ↦ Φ w) z +
        ((Φ.toEquiv z).symm : E →L[ℝ] F) ∘L x.cylinderFrozenDeriv i z cov ∘L Φ z :=
  (rfl)

/-- The coefficient of order zero applied to `a` is Tau Ceti's coefficient of `D` in the frame
applied to `a`, plus `(Φ z)⁻¹ (Z (Φ z a))`. -/
theorem zeroOrderCoeff_apply_eq_floerFrameCoeff_add (z : ℝ × ℝ) (a : F) :
    Φ.zeroOrderCoeff cov z a =
      haveI := Φ.finiteDimensional
      ω.floerFrameCoeff cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i)
          (fun w ↦ Φ w) z a +
        (Φ.toEquiv z).symm (x.cylinderFrozenDeriv i z cov (Φ z a)) := by
  rw [zeroOrderCoeff_def, add_apply]
  -- The goal mixes `E` with the tangent spaces along the cylinder, where `rw` cannot reach.
  exact congrArg (_ + ·) ((ContinuousLinearMap.comp_apply _ _ _).trans
    (congrArg _ (ContinuousLinearMap.comp_apply _ _ _)))

/-- The value of the coefficient of order zero of the operator read in a frame. -/
theorem zeroOrderCoeff_apply (z : ℝ × ℝ) (a : F) :
    Φ.zeroOrderCoeff cov z a =
      (Φ.toEquiv z).symm
        (HAdd.hAdd (α := E) (β := E)
          (ω.floerLinearization cov
            (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
            (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
            (x.cylinderMap i) (fun w ↦ Φ w a) z)
          (x.cylinderFrozenDeriv i z cov (Φ z a))) := by
  have := Φ.finiteDimensional
  refine (Φ.zeroOrderCoeff_apply_eq_floerFrameCoeff_add cov z a).trans
    ((congrArg (· + _) ?_).trans (map_add (Φ.toEquiv z).symm _ _).symm)
  exact ((Φ.toEquiv z).symm_apply_eq.2 ((Φ.toEquiv_apply z _).trans
    (SmoothTwoForm.apply_floerFrameCoeff ω cov _ _ _ _ (Φ.isInvertible z)
      (Φ.differentiableAt_sectionCoord_fst · z) (Φ.differentiableAt_sectionCoord_snd · z)
      a)).symm).symm

/-- **The coefficient of order zero has period one in `t`**, since the frame, the map, the
structure and the Hamiltonian of the flow line, and the frozen perturbation field have period
one. -/
@[simp]
theorem zeroOrderCoeff_add_one (s t : ℝ) :
    Φ.zeroOrderCoeff cov (s, t + 1) = Φ.zeroOrderCoeff cov (s, t) := by
  have := Φ.finiteDimensional
  have hC := SmoothTwoForm.floerFrameCoeff_add_of_forall_eq ω cov
    (J := fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
    (Ks := fun _ _ ↦ 0) (Kt := σ.flowLineHamiltonian (x.flowLine i)) (u := x.cylinderMap i)
    (Φ := fun w ↦ Φ w) (τ := (0, 1)) (fun _ ↦ by simp) (fun _ ↦ rfl)
    (fun ⟨a, b⟩ ↦ by simpa using σ.flowLineHamiltonian_add_one _ a b)
    (fun ⟨a, b⟩ v ↦ by
      simp only [Prod.mk_add_mk, add_zero, apply_add_one, Bundle.TotalSpace.mk.injEq,
        PreTrajectory.cylinderMap_add_one, true_and]
      exact HEq.rfl) (z := (s, t)) (Φ.isInvertible _)
  rw [show ((s, t) : ℝ × ℝ) + (0, 1) = (s, t + 1) by simp] at hC
  rw [zeroOrderCoeff_def, zeroOrderCoeff_def, hC, toEquiv_add_one, cylinderFrozenDeriv_add_one,
    apply_add_one, x.domain.cylinderPoint_add_one i s t]

/-- **The coefficient field of a cylinder frame for a connection.** For a connection `cov` on
`TM`, with `D` Tau Ceti's covariant linearization of the Floer operator for the structure and
the Hamiltonian of the flow line `x.flowLine i`, along the cylinder, and `Z` the covariant
derivative `x.cylinderFrozenDeriv i z cov` of the frozen perturbation field: Tau Ceti's field
`TauCeti.firstOrderJetCoeff` of the operator `∂ₛ + i ∂ₜ + C`, for the coefficient of order zero
`C = CylinderFrame.zeroOrderCoeff Φ cov z`. Its value at `z` sends `(a, b, c)` to
`b + Complex.I • c + (Φ z)⁻¹ (D (w ↦ Φ w a) z + Z (Φ z a))` (`CylinderFrame.frameCoeffOf_apply`).
On the jet of a map `ζ` it is the operator `Φ⁻¹ (D + Z) Φ` applied to `ζ`
(`CylinderFrame.apply_frameCoeffOf`). -/
def frameCoeffOf (z : ℝ × ℝ) : F × F × F →L[ℝ] F :=
  firstOrderJetCoeff (Complex.I • ContinuousLinearMap.id ℝ F) (Φ.zeroOrderCoeff cov z)

theorem frameCoeffOf_def (z : ℝ × ℝ) :
    Φ.frameCoeffOf cov z =
      firstOrderJetCoeff (Complex.I • ContinuousLinearMap.id ℝ F) (Φ.zeroOrderCoeff cov z) :=
  (rfl)

/-- The value of the coefficient field of a frame for a connection. -/
theorem frameCoeffOf_apply (z : ℝ × ℝ) (v : F × F × F) :
    Φ.frameCoeffOf cov z v =
      v.2.1 + Complex.I • v.2.2 +
        (Φ.toEquiv z).symm
          (HAdd.hAdd (α := E) (β := E)
            (ω.floerLinearization cov
              (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
              (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
              (x.cylinderMap i) (fun w ↦ Φ w v.1) z)
            (x.cylinderFrozenDeriv i z cov (Φ z v.1))) := by
  rw [frameCoeffOf_def, firstOrderJetCoeff_apply, zeroOrderCoeff_apply,
    smul_apply, ContinuousLinearMap.id_apply]

/-- **The principal part of the coefficient field is `∂ₛ + i ∂ₜ`**: on a jet whose value is
zero, the field is `(0, b, c) ↦ b + Complex.I • c`. -/
@[simp]
theorem frameCoeffOf_apply_zero_fst (z : ℝ × ℝ) (b c : F) :
    Φ.frameCoeffOf cov z (0, b, c) = b + Complex.I • c := by
  rw [frameCoeffOf_def, firstOrderJetCoeff_apply, map_zero, add_zero,
    smul_apply, ContinuousLinearMap.id_apply]

/-- **The defining property of the coefficient field.** Let `ζ : ℝ × ℝ → F` be differentiable
along the two coordinate lines through `z`. On the jet `(ζ z, ∂ₛζ z, ∂ₜζ z)`, the coefficient
field of `Φ` for `cov`, followed by `Φ z`, is `D (w ↦ Φ w (ζ w)) z + Z (Φ z (ζ z))`, with `D`
the covariant linearization of the Floer operator along the cylinder and `Z` the covariant
derivative of the frozen perturbation field. -/
theorem apply_frameCoeffOf {ζ : ℝ × ℝ → F} {z : ℝ × ℝ}
    (hs : DifferentiableAt ℝ (fun s ↦ ζ (s, z.2)) z.1)
    (ht : DifferentiableAt ℝ (fun t ↦ ζ (z.1, t)) z.2) :
    Φ z (Φ.frameCoeffOf cov z
        (ζ z, deriv (fun s ↦ ζ (s, z.2)) z.1, deriv (fun t ↦ ζ (z.1, t)) z.2)) =
      HAdd.hAdd (α := E) (β := E)
        (ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (x.cylinderMap i) (fun w ↦ Φ w (ζ w)) z)
        (x.cylinderFrozenDeriv i z cov (Φ z (ζ z))) := by
  have := Φ.finiteDimensional_complex
  have key := ω.floerLinearization_apply_eq_apply_floerFrameCoeff cov
    (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y) (fun _ _ ↦ 0)
    (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i) (Φ := fun w ↦ Φ w)
    (Φ.isInvertible z) (Φ.differentiableAt_sectionCoord_fst · z)
    (Φ.differentiableAt_sectionCoord_snd · z) (fun v ↦ (Φ.apply_I_smul z v).symm) hs ht
  have h : Φ.frameCoeffOf cov z
      (ζ z, deriv (fun s ↦ ζ (s, z.2)) z.1, deriv (fun t ↦ ζ (z.1, t)) z.2) =
      deriv (fun s ↦ ζ (s, z.2)) z.1 + Complex.I • deriv (fun t ↦ ζ (z.1, t)) z.2 +
        ω.floerFrameCoeff cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i)) (x.cylinderMap i)
          (fun w ↦ Φ w) z (ζ z) +
        (Φ.toEquiv z).symm (x.cylinderFrozenDeriv i z cov (Φ z (ζ z))) := by
    rw [frameCoeffOf_def, firstOrderJetCoeff_apply, zeroOrderCoeff_apply_eq_floerFrameCoeff_add,
      smul_apply, ContinuousLinearMap.id_apply, ← add_assoc]
  exact (congrArg (Φ z) h).trans ((map_add (Φ z) _ _).trans
    (congrArg₂ (HAdd.hAdd (α := E) (β := E)) key.symm (Φ.apply_toEquiv_symm_apply z _)))

/-- **The defining property of the coefficient field, on Tau Ceti's jets.** For `ζ`
differentiable at `z`, the coefficient field of `Φ` for `cov` on `TauCeti.StripSobolev.jet ζ z`,
followed by `Φ z`, is `D (w ↦ Φ w (ζ w)) z + Z (Φ z (ζ z))`. -/
theorem apply_frameCoeffOf_jet {ζ : ℝ × ℝ → F} {z : ℝ × ℝ} (hζ : DifferentiableAt ℝ ζ z) :
    Φ z (Φ.frameCoeffOf cov z (StripSobolev.jet ζ z)) =
      HAdd.hAdd (α := E) (β := E)
        (ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (x.cylinderMap i) (fun w ↦ Φ w (ζ w)) z)
        (x.cylinderFrozenDeriv i z cov (Φ z (ζ z))) := by
  have hs : HasDerivAt (fun s ↦ ζ (s, z.2)) (fderiv ℝ ζ z (1, 0)) z.1 :=
    hζ.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have ht : HasDerivAt (fun t ↦ ζ (z.1, t)) (fderiv ℝ ζ z (0, 1)) z.2 :=
    hζ.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  rw [StripSobolev.jet_apply, ← hs.deriv, ← ht.deriv]
  exact Φ.apply_frameCoeffOf cov hs.differentiableAt ht.differentiableAt

/-- **The coefficient field has period one in `t`**, since its coefficient of order zero has
(`CylinderFrame.zeroOrderCoeff_add_one`). -/
@[simp]
theorem frameCoeffOf_add_one (s t : ℝ) :
    Φ.frameCoeffOf cov (s, t + 1) = Φ.frameCoeffOf cov (s, t) := by
  rw [frameCoeffOf_def, frameCoeffOf_def, zeroOrderCoeff_add_one]

/-! ### The coefficient field for a chosen torsion-free connection -/

/-- **The coefficient field of a cylinder frame**: `frameCoeffOf Φ cov` for the smooth
torsion-free connection `cov = CovariantDerivative.torsionFreeConnection I M` on `TM`. -/
def frameCoeff : ℝ × ℝ → F × F × F →L[ℝ] F :=
  Φ.frameCoeffOf (CovariantDerivative.torsionFreeConnection I M)

theorem frameCoeff_def :
    Φ.frameCoeff = Φ.frameCoeffOf (CovariantDerivative.torsionFreeConnection I M) :=
  (rfl)

/-- The principal part of the coefficient field of a frame is `∂ₛ + i ∂ₜ`. -/
@[simp]
theorem frameCoeff_apply_zero_fst (z : ℝ × ℝ) (b c : F) :
    Φ.frameCoeff z (0, b, c) = b + Complex.I • c := by
  rw [frameCoeff_def, frameCoeffOf_apply_zero_fst]

/-- The coefficient field of a frame has period one in `t`. -/
@[simp]
theorem frameCoeff_add_one (s t : ℝ) : Φ.frameCoeff (s, t + 1) = Φ.frameCoeff (s, t) := by
  rw [frameCoeff_def, frameCoeffOf_add_one]

/-- The defining property of the coefficient field of a frame, for the connection that it is
built on (`CylinderFrame.apply_frameCoeffOf`). -/
theorem apply_frameCoeff {ζ : ℝ × ℝ → F} {z : ℝ × ℝ}
    (hs : DifferentiableAt ℝ (fun s ↦ ζ (s, z.2)) z.1)
    (ht : DifferentiableAt ℝ (fun t ↦ ζ (z.1, t)) z.2) :
    Φ z (Φ.frameCoeff z
        (ζ z, deriv (fun s ↦ ζ (s, z.2)) z.1, deriv (fun t ↦ ζ (z.1, t)) z.2)) =
      HAdd.hAdd (α := E) (β := E)
        (ω.floerLinearization (CovariantDerivative.torsionFreeConnection I M)
          (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (x.cylinderMap i) (fun w ↦ Φ w (ζ w)) z)
        (x.cylinderFrozenDeriv i z (CovariantDerivative.torsionFreeConnection I M)
          (Φ z (ζ z))) := by
  rw [frameCoeff_def]
  exact Φ.apply_frameCoeffOf _ hs ht

/-- The defining property of the coefficient field of a frame on Tau Ceti's jets, for the
connection that it is built on (`CylinderFrame.apply_frameCoeffOf_jet`). -/
theorem apply_frameCoeff_jet {ζ : ℝ × ℝ → F} {z : ℝ × ℝ} (hζ : DifferentiableAt ℝ ζ z) :
    Φ z (Φ.frameCoeff z (StripSobolev.jet ζ z)) =
      HAdd.hAdd (α := E) (β := E)
        (ω.floerLinearization (CovariantDerivative.torsionFreeConnection I M)
          (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (x.cylinderMap i) (fun w ↦ Φ w (ζ w)) z)
        (x.cylinderFrozenDeriv i z (CovariantDerivative.torsionFreeConnection I M)
          (Φ z (ζ z))) := by
  rw [frameCoeff_def]
  exact Φ.apply_frameCoeffOf_jet _ hζ

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
