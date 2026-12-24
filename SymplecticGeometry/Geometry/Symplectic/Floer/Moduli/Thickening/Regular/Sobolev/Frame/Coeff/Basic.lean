/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.TorsionFree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Comparison
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import TauCeti.Analysis.Sobolev.Strip.Jet
import SymplecticGeometry.Geometry.Symplectic.Floer.CovariantLinearization.Periodic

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

* `CylinderFrame.frameCoeffOf Φ cov`: for a connection `cov` on `TM`, the field
  `ℝ × ℝ → F × F × F →L[ℝ] F` whose value at `z` on `(a, b, c)` is
  `(Φ z)⁻¹ (D (w ↦ Φ w a) z + Z (Φ z a)) + b + Complex.I • c`.
* `CylinderFrame.frameCoeff Φ`: the same field for a smooth torsion-free connection chosen once
  and for all (`CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree`).

## Main results

* `CylinderFrame.apply_frameCoeffOf`: on the jet of a map `ζ` differentiable along the two
  coordinate lines through `z`, `Φ z` carries the value of `frameCoeffOf Φ cov` to
  `D (w ↦ Φ w (ζ w)) z + Z (Φ z (ζ z))`; `CylinderFrame.apply_frameCoeffOf_jet` is the same on
  Tau Ceti's `TauCeti.StripSobolev.jet` of a differentiable map.
* `CylinderFrame.frameCoeffOf_apply_zero_fst`: the principal part is `∂ₛ + i ∂ₜ`.
* `CylinderFrame.frameCoeffOf_add_one`: the field has period one in `t`.
* the same for `frameCoeff`.

## Implementation notes

The value of the field at `z` comes from Tau Ceti's
`TauCeti.SmoothTwoForm.floerLinearization_apply_apply`, which splits `D (w ↦ Φ w (ζ w))` into
the operator on the frame with coefficients frozen at `ζ z`, a term of order zero, plus
`Φ z (∂ₛζ) + J Φ z (∂ₜζ)`; since `Φ z (Complex.I • v) = J (Φ z v)`
(`CylinderFrame.apply_I_smul`), the latter is `Φ z (∂ₛζ + Complex.I • ∂ₜζ)`. Tau Ceti's
`TauCeti.StripSobolev.frameJetCoeff` does the same for a frame valued in a fixed space, through
`fderiv ℝ Φ`; the values of a cylinder frame lie in the tangent spaces of `M` along `x.u`, read
in `E` but in a chart that moves with the point, so the derivative of the frame is the covariant
one, which is what `floerLinearization_apply_apply` uses.

The frame of `floerLinearization_apply_apply` is read in the model space `E` of `M`; a cylinder
frame is read in `F`, so it is used through the identification `Φ 0 : F ≃ E`.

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

/-- The space in which a frame is read is finite-dimensional over `ℝ`, since each value of the
frame is an isomorphism onto `E`. -/
theorem finiteDimensional (Φ : x.CylinderFrame i F) : FiniteDimensional ℝ F :=
  (Φ.toEquiv 0).symm.toLinearEquiv.finiteDimensional

/-- Along the line of fixed `t` through `z`, a frame applied to a fixed vector has differentiable
coordinate readings in the trivialization of the tangent bundle at `x.u` of the point `z`. -/
theorem differentiableAt_sectionCoord_fst (v : F) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (V := TangentSpace I)
      (fun s ↦ x.u (x.domain.cylinderPoint i (s, z.2))) (fun s ↦ Φ (s, z.2) v)
      (x.u (x.domain.cylinderPoint i z))) z.1 := by
  have h := ((Φ.contMDiff v).comp
    (contDiff_id.prodMk (contDiff_const (c := z.2))).contMDiff).mdifferentiableAt (x := z.1)
      (by simp)
  simp only [Function.comp_def, id_eq] at h
  rw [PreTrajectory.cylinderMap_def] at h
  exact differentiableAt_sectionCoord _ _ h (FiberBundle.mem_baseSet_trivializationAt' _)

/-- Along the line of fixed `s` through `z`, a frame applied to a fixed vector has differentiable
coordinate readings in the trivialization of the tangent bundle at `x.u` of the point `z`. -/
theorem differentiableAt_sectionCoord_snd (v : F) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (V := TangentSpace I)
      (fun t ↦ x.u (x.domain.cylinderPoint i (z.1, t))) (fun t ↦ Φ (z.1, t) v)
      (x.u (x.domain.cylinderPoint i z))) z.2 := by
  have h := ((Φ.contMDiff v).comp
    ((contDiff_const (c := z.1)).prodMk contDiff_id).contMDiff).mdifferentiableAt (x := z.2)
      (by simp)
  simp only [Function.comp_def, id_eq] at h
  rw [PreTrajectory.cylinderMap_def] at h
  exact differentiableAt_sectionCoord _ _ h (FiberBundle.mem_baseSet_trivializationAt' _)

/-- A frame at `z` undoes the inverse of its value at `z`. -/
@[simp]
theorem apply_toEquiv_symm_apply (z : ℝ × ℝ) (y : E) : Φ z ((Φ.toEquiv z).symm y) = y := by
  rw [← toEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

variable (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))

/-- The covariant linearization along the cylinder, on the frame applied to a fixed vector, is
additive in the vector. The sum is taken in `E`. -/
private theorem floerLinearization_frame_add (a a' : F) (z : ℝ × ℝ) :
    ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
        (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
        (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w (a + a')) z =
      HAdd.hAdd (α := E) (β := E)
        (ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w a) z)
        (ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w a') z) :=
  -- The sum of the two fields is taken along the cylinder, as `floerLinearization_add` has it.
  Eq.trans (congrArg (fun ξ ↦ ω.floerLinearization cov
      (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
      (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
      (fun z' ↦ x.u (x.domain.cylinderPoint i z')) ξ z) (funext fun w ↦ map_add (Φ w) a a'))
    (SmoothTwoForm.floerLinearization_add _ _ _ _ _ _ _ _ _
      (Φ.differentiableAt_sectionCoord_fst a z) (Φ.differentiableAt_sectionCoord_fst a' z)
      (Φ.differentiableAt_sectionCoord_snd a z) (Φ.differentiableAt_sectionCoord_snd a' z))

/-- The covariant linearization along the cylinder, on the frame applied to a fixed vector, is
homogeneous in the vector. The product is taken in `E`. -/
private theorem floerLinearization_frame_smul (r : ℝ) (a : F) (z : ℝ × ℝ) :
    ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
        (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
        (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w (r • a)) z =
      HSMul.hSMul (α := ℝ) (β := E) r
        (ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w a) z) :=
  Eq.trans (congrArg (fun ξ ↦ ω.floerLinearization cov
      (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
      (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
      (fun z' ↦ x.u (x.domain.cylinderPoint i z')) ξ z) (funext fun w ↦ map_smul (Φ w) r a))
    (SmoothTwoForm.floerLinearization_smul _ _ _ _ _ _ _ _ r)

/-- The term of order zero of the operator read in the frame, before the inverse of the frame:
`a ↦ D (w ↦ Φ w a) z + Z (Φ z a)`, linear in `a` (`floerLinearization_add`,
`floerLinearization_smul`). -/
private def zeroOrderTerm (z : ℝ × ℝ) : F →ₗ[ℝ] E where
  -- The two terms lie in the tangent space at `x.u` of the point; the sum is taken in `E`.
  toFun a := HAdd.hAdd (α := E) (β := E)
    (ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
      (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
      (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w a) z)
    (x.cylinderFrozenDeriv i z cov (Φ z a))
  map_add' a a' := by
    have hZ : x.cylinderFrozenDeriv i z cov (Φ z (a + a')) = HAdd.hAdd (α := E) (β := E)
        (x.cylinderFrozenDeriv i z cov (Φ z a)) (x.cylinderFrozenDeriv i z cov (Φ z a')) := by
      rw [map_add (Φ z)]
      exact map_add _ _ _
    rw [floerLinearization_frame_add, hZ]
    abel
  map_smul' r a := by
    have hZ : x.cylinderFrozenDeriv i z cov (Φ z (r • a)) = HSMul.hSMul (α := ℝ) (β := E) r
        (x.cylinderFrozenDeriv i z cov (Φ z a)) := by
      rw [map_smul (Φ z)]
      exact map_smul _ _ _
    rw [floerLinearization_frame_smul, hZ]
    exact (smul_add r _ _).symm

/-- **The coefficient field of a cylinder frame for a connection.** For a connection `cov` on
`TM`, with `D` Tau Ceti's covariant linearization of the Floer operator for the structure and
the Hamiltonian of the flow line `x.flowLine i`, along the cylinder, and `Z` the covariant
derivative `x.cylinderFrozenDeriv i z cov` of the frozen perturbation field: the field whose
value at `z` sends `(a, b, c)` to `(Φ z)⁻¹ (D (w ↦ Φ w a) z + Z (Φ z a)) + b + Complex.I • c`
(`CylinderFrame.frameCoeffOf_apply`). On the jet of a map `ζ` it is the operator `Φ⁻¹ (D + Z) Φ`
applied to `ζ` (`CylinderFrame.apply_frameCoeffOf`). -/
def frameCoeffOf (z : ℝ × ℝ) : F × F × F →L[ℝ] F :=
  haveI := Φ.finiteDimensional
  LinearMap.toContinuousLinearMap
    { toFun v := (Φ.toEquiv z).symm (Φ.zeroOrderTerm cov z v.1) + v.2.1 + Complex.I • v.2.2
      map_add' v v' := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
        abel
      map_smul' r v := by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply,
          smul_comm r Complex.I] }

private theorem frameCoeffOf_apply_zeroOrderTerm (z : ℝ × ℝ) (v : F × F × F) :
    Φ.frameCoeffOf cov z v =
      (Φ.toEquiv z).symm (Φ.zeroOrderTerm cov z v.1) + v.2.1 + Complex.I • v.2.2 :=
  (rfl)

/-- The value of the coefficient field of a frame for a connection. -/
theorem frameCoeffOf_apply (z : ℝ × ℝ) (v : F × F × F) :
    Φ.frameCoeffOf cov z v =
      (Φ.toEquiv z).symm
          (HAdd.hAdd (α := E) (β := E)
            (ω.floerLinearization cov
              (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
              (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
              (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w v.1) z)
            (x.cylinderFrozenDeriv i z cov (Φ z v.1))) + v.2.1 + Complex.I • v.2.2 :=
  (rfl)

/-- **The principal part of the coefficient field is `∂ₛ + i ∂ₜ`**: on a jet whose value is
zero, the field is `(0, b, c) ↦ b + Complex.I • c`. -/
@[simp]
theorem frameCoeffOf_apply_zero_fst (z : ℝ × ℝ) (b c : F) :
    Φ.frameCoeffOf cov z (0, b, c) = b + Complex.I • c := by
  rw [frameCoeffOf_apply_zeroOrderTerm, map_zero, map_zero, zero_add]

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
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w (ζ w)) z)
        (x.cylinderFrozenDeriv i z cov (Φ z (ζ z))) := by
  -- Tau Ceti's frame is read in `E`: through an isomorphism `L : F ≃ E`, use the frame
  -- `w ↦ Φ w ∘ L⁻¹` on the coefficients `L ∘ ζ`.
  have L : F ≃L[ℝ] E := Φ.toEquiv 0
  have hs' : HasDerivAt (fun s ↦ L (ζ (s, z.2))) (L (deriv (fun s ↦ ζ (s, z.2)) z.1)) z.1 :=
    L.hasFDerivAt.comp_hasDerivAt z.1 hs.hasDerivAt
  have ht' : HasDerivAt (fun t ↦ L (ζ (z.1, t))) (L (deriv (fun t ↦ ζ (z.1, t)) z.2)) z.2 :=
    L.hasFDerivAt.comp_hasDerivAt z.2 ht.hasDerivAt
  have key := ω.floerLinearization_apply_apply cov
    (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y) (fun _ _ ↦ 0)
    (σ.flowLineHamiltonian (x.flowLine i)) (fun z' ↦ x.u (x.domain.cylinderPoint i z')) z
    (fun w ↦ Φ w ∘L (L.symm : E →L[ℝ] F)) (ζ := fun w ↦ L (ζ w))
    (fun v ↦ Φ.differentiableAt_sectionCoord_fst (L.symm v) z)
    (fun v ↦ Φ.differentiableAt_sectionCoord_snd (L.symm v) z) hs'.differentiableAt
    ht'.differentiableAt
  -- In `key` the frame is applied as a map into the tangent spaces along the cylinder.
  have hc (w : ℝ × ℝ) (v : F) :
      (show E →L[ℝ] TangentSpace I (x.u (x.domain.cylinderPoint i w)) from
        Φ w ∘L (L.symm : E →L[ℝ] F)) (L v) = Φ w v :=
    congrArg (Φ w) (L.symm_apply_apply v)
  simp only [hc, hs'.deriv, ht'.deriv] at key
  -- The sums of `key` are taken in the tangent space at `x.u` of the point, which is `E`.
  have key' : ω.floerLinearization cov
      (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y) (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (x.flowLine i)) (fun z' ↦ x.u (x.domain.cylinderPoint i z'))
      (fun w ↦ Φ w (ζ w)) z =
      HAdd.hAdd (α := E) (β := E) (HAdd.hAdd (α := E) (β := E)
        (ω.floerLinearization cov
          (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y) (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine i)) (fun z' ↦ x.u (x.domain.cylinderPoint i z'))
          (fun w ↦ Φ w (ζ z)) z) (Φ z (deriv (fun s ↦ ζ (s, z.2)) z.1)))
        ((σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))
          (Φ z (deriv (fun t ↦ ζ (z.1, t)) z.2))) :=
    key
  rw [key', frameCoeffOf_apply]
  dsimp only
  rw [map_add (Φ z), map_add (Φ z), apply_toEquiv_symm_apply, apply_I_smul,
    PreTrajectory.cylinderMap_apply]
  abel

/-- **The defining property of the coefficient field, on Tau Ceti's jets.** For `ζ`
differentiable at `z`, the coefficient field of `Φ` for `cov` on `TauCeti.StripSobolev.jet ζ z`,
followed by `Φ z`, is `D (w ↦ Φ w (ζ w)) z + Z (Φ z (ζ z))`. -/
theorem apply_frameCoeffOf_jet {ζ : ℝ × ℝ → F} {z : ℝ × ℝ} (hζ : DifferentiableAt ℝ ζ z) :
    Φ z (Φ.frameCoeffOf cov z (StripSobolev.jet ζ z)) =
      HAdd.hAdd (α := E) (β := E)
        (ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w (ζ w)) z)
        (x.cylinderFrozenDeriv i z cov (Φ z (ζ z))) := by
  have hs : HasDerivAt (fun s ↦ ζ (s, z.2)) (fderiv ℝ ζ z (1, 0)) z.1 :=
    hζ.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have ht : HasDerivAt (fun t ↦ ζ (z.1, t)) (fderiv ℝ ζ z (0, 1)) z.2 :=
    hζ.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  rw [StripSobolev.jet_apply, ← hs.deriv, ← ht.deriv]
  exact Φ.apply_frameCoeffOf cov hs.differentiableAt ht.differentiableAt

/-- **The coefficient field has period one in `t`**, since the frame, the map, the structure and
the Hamiltonian of the flow line, and the frozen perturbation field have period one. -/
theorem frameCoeffOf_add_one (s t : ℝ) :
    Φ.frameCoeffOf cov (s, t + 1) = Φ.frameCoeffOf cov (s, t) := by
  have hL : Φ.toEquiv (s, t + 1) = Φ.toEquiv (s, t) :=
    ContinuousLinearEquiv.ext <| funext fun v ↦ by simp only [toEquiv_apply, apply_add_one]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hD := SmoothTwoForm.floerLinearization_mk_add_period ω cov
    (J := fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y) (Ks := fun _ _ ↦ 0)
    (Kt := σ.flowLineHamiltonian (x.flowLine i)) (u := fun z' ↦ x.u (x.domain.cylinderPoint i z'))
    (ξ := fun w ↦ Φ w v.1) (T := 1) (fun s t ↦ by rw [x.domain.cylinderPoint_add_one])
    (fun s t ↦ by rw [apply_add_one]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun s t ↦ σ.flowLineHamiltonian_add_one _ s t) s t
  rw [frameCoeffOf_apply, frameCoeffOf_apply, hL, hD, cylinderFrozenDeriv_add_one, apply_add_one,
    x.domain.cylinderPoint_add_one i s t]

/-! ### The coefficient field for a chosen torsion-free connection -/

/-- **The coefficient field of a cylinder frame**: `frameCoeffOf Φ cov` for a smooth torsion-free
connection `cov` on `TM`, chosen by
`CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree`. -/
def frameCoeff : ℝ × ℝ → F × F × F →L[ℝ] F :=
  Φ.frameCoeffOf
    (CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree (I := I) (M := M)).choose

theorem frameCoeff_def : Φ.frameCoeff = Φ.frameCoeffOf
    (CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree
      (I := I) (M := M)).choose :=
  (rfl)

/-- The principal part of the coefficient field of a frame is `∂ₛ + i ∂ₜ`. -/
@[simp]
theorem frameCoeff_apply_zero_fst (z : ℝ × ℝ) (b c : F) :
    Φ.frameCoeff z (0, b, c) = b + Complex.I • c := by
  rw [frameCoeff_def, frameCoeffOf_apply_zero_fst]

/-- The coefficient field of a frame has period one in `t`. -/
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
        (ω.floerLinearization
          (CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree
            (I := I) (M := M)).choose
          (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w (ζ w)) z)
        (x.cylinderFrozenDeriv i z
          (CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree
            (I := I) (M := M)).choose (Φ z (ζ z))) := by
  rw [frameCoeff_def]
  exact Φ.apply_frameCoeffOf _ hs ht

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
