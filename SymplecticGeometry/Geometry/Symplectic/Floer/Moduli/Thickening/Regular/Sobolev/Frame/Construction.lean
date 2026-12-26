/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Complex
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Unitary

/-!
# The unitary frame along a cylinder of a thickened trajectory

Let `x` be a thickened Floer trajectory, `i` one of its cylinders, and `F` a finite-dimensional
complex inner product space with `dim_ℝ T M = 2 dim_ℂ F`. This file puts together the two steps
of the construction of a frame along the cylinder: the complex frame
`x.cylinderComplexFrame i hdim` (`Sobolev/Frame/Complex.lean`), and its unitary normalization
`x.cylinderUnitaryNormalization` (`Sobolev/Frame/Unitary.lean`) for the Hermitian product of the
tame structure of the flow line, taken in the standard orthonormal basis of `F`.

The complex frame `x.cylinderComplexFrame i hdim` is chosen from an existence statement, and this
file uses only four of its properties: its values are invertible, it is smooth into the tangent
bundle on each vector, of period one in `t`, and complex linear for the structure of the flow
line. That it is a transport along the lines of fixed `t`
(`exists_alongCurve_cylinderComplexFrame_add_eq_zero`) is left for the limits at the ends.

The result, `x.cylinderUnitaryFrame i hdim`, has every property that a
`Floer.ThickenedTrajectory.CylinderFrame` (`Sobolev/Frame/Basic.lean`) asks for except the limits
at the ends: its values are invertible, it is smooth into the tangent bundle on each vector, of
period one in `t`, complex linear for the structure of the flow line, unitary for the Hermitian
product of the tame structure, and, far enough along both ends, a symplectic frame for
`Im ⟪·, ·⟫`, in the form of the field `exists_isSymplecticFrame'`.

## Main definitions

* `Floer.ThickenedTrajectory.cylinderUnitaryFrame x i hdim`: the frame.

## Main results

* `isInvertible_cylinderUnitaryFrame`, `contMDiff_cylinderUnitaryFrame`,
  `cylinderUnitaryFrame_add_one`, `cylinderUnitaryFrame_apply_I_smul`: the fields `isInvertible'`,
  `contMDiff'`, `apply_add_one'` and `apply_I_smul'` of `CylinderFrame`.
* `hermitianCoreAt_inner_cylinderUnitaryFrame`: it carries the inner product of `F` to the
  Hermitian product of the tame structure.
* `exists_isSymplecticFrame_cylinderUnitaryFrame`: the field `exists_isSymplecticFrame'`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  §3.1, for the connections that preserve an almost complex structure.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5, for the metric of a tame pair.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (unitary trivializations
  along Floer cylinders).
-/

public noncomputable section

open TauCeti
open scoped Manifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The unitary frame along a cylinder of a thickened trajectory**, read in a finite-dimensional
complex inner product space `F` with `dim_ℝ T M = 2 dim_ℂ F`: the unitary normalization
`cylinderUnitaryNormalization`, in the standard orthonormal basis of `F`, of the complex frame
`cylinderComplexFrame` along the cylinder `i`, which is some invertible, smooth, periodic and
complex linear frame. -/
def cylinderUnitaryFrame (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F) :
    ℝ × ℝ → F →L[ℝ] E :=
  x.cylinderUnitaryNormalization i (stdOrthonormalBasis ℂ F) (x.cylinderComplexFrame i hdim)

theorem cylinderUnitaryFrame_def (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F) :
    x.cylinderUnitaryFrame i hdim =
      x.cylinderUnitaryNormalization i (stdOrthonormalBasis ℂ F) (x.cylinderComplexFrame i hdim) :=
  (rfl)

variable {x i} (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F)

/-- The values of the unitary frame along a cylinder are invertible. -/
theorem isInvertible_cylinderUnitaryFrame (z : ℝ × ℝ) :
    (x.cylinderUnitaryFrame i hdim z).IsInvertible := by
  rw [cylinderUnitaryFrame_def]
  exact isInvertible_cylinderUnitaryNormalization _ (isInvertible_cylinderComplexFrame hdim z)
    (cylinderComplexFrame_apply_I_smul hdim z)

/-- On each vector, the unitary frame along a cylinder is smooth as a map into the tangent
bundle. -/
theorem contMDiff_cylinderUnitaryFrame (v : F) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z ↦ (⟨x.cylinderMap i z, x.cylinderUnitaryFrame i hdim z v⟩ : TangentBundle I M) := by
  rw [cylinderUnitaryFrame_def]
  exact contMDiff_cylinderUnitaryNormalization _ (contMDiff_cylinderComplexFrame hdim)
    (fun z ↦ (isInvertible_cylinderComplexFrame hdim z).bijective.1)
    (cylinderComplexFrame_apply_I_smul hdim) v

/-- The unitary frame along a cylinder has period one in `t`. -/
theorem cylinderUnitaryFrame_add_one (s t : ℝ) :
    x.cylinderUnitaryFrame i hdim (s, t + 1) = x.cylinderUnitaryFrame i hdim (s, t) := by
  rw [cylinderUnitaryFrame_def]
  exact cylinderUnitaryNormalization_add_one _ (cylinderComplexFrame_add_one hdim) s t

/-- The unitary frame along a cylinder carries multiplication by `Complex.I` to the structure of
the flow line `x.flowLine i` at the time `s = z.1`. -/
theorem cylinderUnitaryFrame_apply_I_smul (z : ℝ × ℝ) (v : F) :
    x.cylinderUnitaryFrame i hdim z (Complex.I • v) =
      σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (x.cylinderUnitaryFrame i hdim z v) := by
  rw [cylinderUnitaryFrame_def]
  exact cylinderUnitaryNormalization_apply_I_smul _ z v

/-- The unitary frame along a cylinder carries the inner product of `F` to the Hermitian product
`Tames.hermitianCoreAt` of the tame structure of the flow line at `x.cylinderMap i z`. -/
theorem hermitianCoreAt_inner_cylinderUnitaryFrame (z : ℝ × ℝ) (u v : F) :
    letI := ((σ.J ((x.flowLine i).curve z.1)).almostComplexStructureAt
      (x.cylinderMap i z)).complexModule
    @inner ℂ (TangentSpace I (x.cylinderMap i z))
        ((σ.tames ((x.flowLine i).curve z.1)).hermitianCoreAt (x.cylinderMap i z)).toInner
        (x.cylinderUnitaryFrame i hdim z u) (x.cylinderUnitaryFrame i hdim z v) =
      inner ℂ u v := by
  rw [cylinderUnitaryFrame_def]
  exact hermitianCoreAt_inner_cylinderUnitaryNormalization _
    (isInvertible_cylinderComplexFrame hdim z).bijective.1
    (cylinderComplexFrame_apply_I_smul hdim z) u v

/-- **The unitary frame along a cylinder is symplectic near the ends**: for some `R`, it carries
`Im ⟪·, ·⟫` to `ω` on `R ≤ |s|`, as a symplectic frame along the cylinder map. -/
theorem exists_isSymplecticFrame_cylinderUnitaryFrame :
    ∃ R : ℝ, SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F)
      (fun z : {z : ℝ × ℝ // R ≤ |z.1|} ↦ x.cylinderMap i z)
      fun z ↦
        (isInvertible_cylinderUnitaryFrame (x := x) (i := i) hdim z.val).toContinuousLinearEquiv :=
  exists_isSymplecticFrame_cylinderUnitaryNormalization _
    (isInvertible_cylinderComplexFrame hdim) (contMDiff_cylinderComplexFrame hdim)
    (cylinderComplexFrame_apply_I_smul hdim)

end ThickenedTrajectory

end Floer

end SymplecticGeometry
