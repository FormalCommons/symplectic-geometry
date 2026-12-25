/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.PeriodicFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.TorsionFree
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity

/-!
# Complex frames along the cylinders of a thickened Floer trajectory

Along the cylinder `i` of a thickened trajectory `x`, this file chooses a complex frame: a
family of invertible real-linear maps `Φ₀ z : F → T_(x.cylinderMap i z) M`, smooth into the
tangent bundle on each vector, of period one in `t`, and carrying multiplication by `Complex.I`
to the almost complex structure of the flow line `x.flowLine i` at the time `s`. It is a first
step towards a `CylinderFrame` (`Sobolev/Frame/Basic.lean`), which also asks for unitarity near
the ends and for limits at the ends.

The frame is the general one of
`SymplecticGeometry.exists_contMDiff_periodic_complexFrame_prod_of_finrank_eq`, for the map
`x.cylinderMap i` and the structures `σ.J ((x.flowLine i).curve s)` at its points: a periodic
complex frame of the loop at `s = 0`, transported along the lines of fixed `t` by the complex
linear part of a connection. The structures form a smooth family of endomorphisms by
`Floer.JHSimplex.contMDiff_toEndomorphism_J_flowLine`.

## Main definitions

* `Floer.ThickenedTrajectory.cylinderComplexFrame x i hdim`: the frame.

## Main results

* `isInvertible_cylinderComplexFrame`, `contMDiff_cylinderComplexFrame`,
  `cylinderComplexFrame_add_one` and `cylinderComplexFrame_apply_I_smul`: its values are
  invertible, it is smooth on each vector, of period one in `t`, and complex linear for the
  structure of the flow line.
* `exists_alongCurve_cylinderComplexFrame_add_eq_zero`: along each line of fixed `t`, the frame
  solves the linear equation of the complex-linear part of a smooth torsion-free connection, so
  that it is the transport of its value at `s = 0`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  §3.1, for the connections that preserve an almost complex structure.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (trivializations along
  Floer cylinders).
-/

public noncomputable section

open TauCeti Bundle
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

variable (x : ThickenedTrajectory σ p q β h 𝔰 A) (i : Fin (x.domain.length + 1))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The structures of the flow line `x.flowLine i` at the points of the cylinder `i`, as a smooth
map into the endomorphism bundle of `TM`. -/
theorem contMDiff_toEndomorphism_J_cylinderMap :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        (x.cylinderMap i z) ((σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.cylinderMap i z)) :=
  ((σ.contMDiff_toEndomorphism_J_flowLine (x.flowLine i)).comp
    (contMDiff_id.prodMk (x.contMDiff_cylinderMap i)))

private theorem exists_cylinderComplexFrame
    (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F) :
    ∃ Φ₀ : ℝ × ℝ → F →L[ℝ] E, (∀ z, (Φ₀ z).IsInvertible) ∧
      (∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
        fun z ↦ (⟨x.cylinderMap i z, Φ₀ z v⟩ : TangentBundle I M)) ∧
      (∀ s t, Φ₀ (s, t + 1) = Φ₀ (s, t)) ∧
      (∀ z v, Φ₀ z (Complex.I • v) =
        σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (Φ₀ z v)) ∧
      ∃ cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y),
        CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) ∧
        cov.IsTorsionFree ∧
        ∀ t v s, cov.alongCurve (fun r ↦ x.cylinderMap i (r, t)) (fun r ↦ Φ₀ (r, t) v) s +
          cov.complexLinearTermAlongCurve ⟨fun r ↦ x.cylinderMap i (r, t),
            (x.contMDiff_cylinderMap i).comp (contMDiff_id.prodMk_space contMDiff_const)⟩
            (fun r ↦ (σ.J ((x.flowLine i).curve r)).toEndomorphism (x.cylinderMap i (r, t))) s
            (Φ₀ (s, t) v) = 0 := by
  obtain ⟨cov, hcov, htor⟩ :=
    CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree (I := I) (M := M)
  obtain ⟨Φ₀, h₁, h₂, h₃, h₄, h₅⟩ := exists_contMDiff_periodic_complexFrame_prod_of_finrank_eq
    hdim cov (x.cylinderMap_add_one i)
    (x.contMDiff_toEndomorphism_J_cylinderMap i) (fun z ↦ (σ.J _).square_neg _)
    (J := fun z ↦ (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.cylinderMap i z))
    (fun s t ↦ by rw [x.cylinderMap_add_one i])
  exact ⟨Φ₀, h₁, h₂, h₃, h₄, cov, hcov, htor, h₅⟩

/-- **A complex frame along a cylinder of a thickened trajectory**, read in a finite-dimensional
complex space `F` with `dim_ℝ T M = 2 dim_ℂ F`: a family of real-linear maps
`F → T_(x.cylinderMap i z) M` that are invertible (`isInvertible_cylinderComplexFrame`), smooth
on each vector (`contMDiff_cylinderComplexFrame`), of period one in `t`
(`cylinderComplexFrame_add_one`) and complex linear for the structure of the flow line
`x.flowLine i` (`cylinderComplexFrame_apply_I_smul`). It is built by transporting a complex frame
of the loop at `s = 0` along the lines of fixed `t`
(`exists_alongCurve_cylinderComplexFrame_add_eq_zero`). -/
def cylinderComplexFrame (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F) :
    ℝ × ℝ → F →L[ℝ] E :=
  (x.exists_cylinderComplexFrame i hdim).choose

variable {x i} (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F)

/-- The values of the complex frame along a cylinder are invertible. -/
theorem isInvertible_cylinderComplexFrame (z : ℝ × ℝ) :
    (x.cylinderComplexFrame i hdim z).IsInvertible :=
  (x.exists_cylinderComplexFrame i hdim).choose_spec.1 z

/-- On each vector, the complex frame along a cylinder is smooth as a map into the tangent
bundle. -/
theorem contMDiff_cylinderComplexFrame (v : F) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z ↦ (⟨x.cylinderMap i z, x.cylinderComplexFrame i hdim z v⟩ : TangentBundle I M) :=
  (x.exists_cylinderComplexFrame i hdim).choose_spec.2.1 v

/-- The complex frame along a cylinder has period one in `t`. -/
theorem cylinderComplexFrame_add_one (s t : ℝ) :
    x.cylinderComplexFrame i hdim (s, t + 1) = x.cylinderComplexFrame i hdim (s, t) :=
  (x.exists_cylinderComplexFrame i hdim).choose_spec.2.2.1 s t

/-- The complex frame along a cylinder carries multiplication by `Complex.I` to the structure of
the flow line `x.flowLine i` at the time `s = z.1`. -/
theorem cylinderComplexFrame_apply_I_smul (z : ℝ × ℝ) (v : F) :
    x.cylinderComplexFrame i hdim z (Complex.I • v) =
      σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (x.cylinderComplexFrame i hdim z v) :=
  (x.exists_cylinderComplexFrame i hdim).choose_spec.2.2.2.1 z v

/-- **The complex frame along a cylinder is a transport along the lines of fixed `t`.** There is
a smooth torsion-free covariant derivative `cov` on `TM` such that, for each `t` and `v`, the field
`r ↦ x.cylinderComplexFrame i hdim (r, t) v` along the line `r ↦ x.cylinderMap i (r, t)` solves
`D_s V + A V = 0`. Here `D_s` is `cov.alongCurve`, and `A = -½ J ∘ D_s J` is
`cov.complexLinearTermAlongCurve` for the structures `J r` of the flow line `x.flowLine i` at the
time `r`, so that `D_s + A` is the complex-linear part of `cov` along the line. By
`CovariantDerivative.transportAlongCurve_apply_of_alongCurve_add_eq_zero`, the frame at `(s, t)`
is then the transport of the frame at `(0, t)` from `0` to `s` for this equation. -/
theorem exists_alongCurve_cylinderComplexFrame_add_eq_zero :
    ∃ cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y),
      CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) ∧
      cov.IsTorsionFree ∧
      ∀ t v s, cov.alongCurve (fun r ↦ x.cylinderMap i (r, t))
          (fun r ↦ x.cylinderComplexFrame i hdim (r, t) v) s +
        cov.complexLinearTermAlongCurve ⟨fun r ↦ x.cylinderMap i (r, t),
          (x.contMDiff_cylinderMap i).comp (contMDiff_id.prodMk_space contMDiff_const)⟩
          (fun r ↦ (σ.J ((x.flowLine i).curve r)).toEndomorphism (x.cylinderMap i (r, t))) s
          (x.cylinderComplexFrame i hdim (s, t) v) = 0 :=
  (x.exists_cylinderComplexFrame i hdim).choose_spec.2.2.2.2

end ThickenedTrajectory

end Floer

end SymplecticGeometry
