/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.End.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.End.Limit

/-!
# Existence of frames along the cylinders of a thickened Floer trajectory

Every cylinder of a thickened Floer trajectory `x` carries a frame
`Floer.ThickenedTrajectory.CylinderFrame x i F` (`Sobolev/Frame/Basic.lean`), read in any
finite-dimensional complex inner product space `F` with `dim_ℝ T M = 2 dim_ℂ F`; conversely a
frame forces this equality of dimensions (`CylinderFrame.finrank_real_eq`).

The frame is put together from the steps of the folder:

* a complex frame `Φ'` along the cylinder, invertible, smooth into the tangent bundle on each
  vector, of period one in `t` and complex linear for the structure of the flow line, which near
  each end is a smooth function `G (t, v (s, t))` of `t` and of the point of the cylinder map read
  in a periodic chart along the orbit of that end
  (`Floer.ThickenedTrajectory.exists_complexFrame_eventually_eq_apply_loopChart`,
  `Sobolev/Frame/End/Basic.lean`);
* its unitary normalization `x.cylinderUnitaryNormalization i e Φ'` for the Hermitian product of
  the tame structure, which keeps these properties and is a symplectic frame for `Im ⟪·, ·⟫`
  far enough along both ends (`Sobolev/Frame/Unitary.lean`);
* the limits of that normalization at the two ends, loops of unitary frames along the orbits
  (`exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization_atTop` and `_atBot`,
  `Sobolev/Frame/End/Limit.lean`).

## Main results

* `Floer.ThickenedTrajectory.nonempty_cylinderFrame`: every cylinder of a thickened trajectory
  carries a frame; `Floer.ThickenedTrajectory.nonempty_cylinderFrame_euclideanSpace`: one read
  in `ℂⁿ`, with `2n = dim_ℝ T M`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  §3.1, for the connections that preserve an almost complex structure.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (unitary trivializations
  along Floer cylinders and their limits at the ends).
-/

public section

open TauCeti

namespace SymplecticGeometry.Floer.ThickenedTrajectory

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
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (i : Fin (x.domain.length + 1))
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Every cylinder of a thickened Floer trajectory carries a frame.** For a finite-dimensional
complex inner product space `F` with `dim_ℝ T M = 2 dim_ℂ F`, the cylinder `i` of `x` carries a
frame `x.CylinderFrame i F`: invertible real-linear maps `F → T_(x.cylinderMap i z) M`, smooth
into the tangent bundle on each vector, of period one in `t`, complex linear for the structure of
the flow line, symplectic for `Im ⟪·, ·⟫` near both ends, and tending in `C¹` at both ends to
loops of unitary frames along the orbits. The equality of dimensions is necessary
(`CylinderFrame.finrank_real_eq`). -/
theorem nonempty_cylinderFrame (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F) :
    Nonempty (x.CylinderFrame i F) := by
  obtain ⟨Φ', hinv, hsm, hper, hI, ⟨ρ₁, ψ₁, κ₁, a₁, v₁, h₁, S₁, ρ₁', hρ₁', -, G₁, hG₁inv,
      hG₁sm, hG₁per, hG₁J, hG₁⟩, ⟨ρ₂, ψ₂, κ₂, a₂, v₂, h₂, S₂, ρ₂', hρ₂', -, G₂, hG₂inv, hG₂sm,
      hG₂per, hG₂J, hG₂⟩⟩ := x.exists_complexFrame_eventually_eq_apply_loopChart i hdim
  let e := stdOrthonormalBasis ℂ F
  exact ⟨{
    toFun := x.cylinderUnitaryNormalization i e Φ'
    isInvertible' := fun z ↦ isInvertible_cylinderUnitaryNormalization e (hinv z) (hI z)
    contMDiff' :=
      contMDiff_cylinderUnitaryNormalization e hsm (fun z ↦ (hinv z).bijective.1) hI
    apply_add_one' := cylinderUnitaryNormalization_add_one e hper
    apply_I_smul' := cylinderUnitaryNormalization_apply_I_smul e
    exists_isSymplecticFrame' :=
      exists_isSymplecticFrame_cylinderUnitaryNormalization e hinv hsm hI
    exists_tendsto_atBot' :=
      exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization_atBot e h₂ hρ₂'
        hG₂inv hG₂sm hG₂per hG₂J hG₂
    exists_tendsto_atTop' :=
      exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization_atTop e h₁ hρ₁'
        hG₁inv hG₁sm hG₁per hG₁J hG₁ }⟩

/-- **Every cylinder carries a frame read in `ℂⁿ`**, for `2n = dim_ℝ T M`: the model space of `M`
has even dimension since `ω` is nondegenerate (Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.two_mul_finrank_euclideanSpace`), so
`nonempty_cylinderFrame` applies. -/
theorem nonempty_cylinderFrame_euclideanSpace :
    Nonempty (x.CylinderFrame i (EuclideanSpace ℂ (Fin (Module.finrank ℝ E / 2)))) :=
  x.nonempty_cylinderFrame i (hω.isNondegenerate.two_mul_finrank_euclideanSpace (x.cylinderMap i 0))

end SymplecticGeometry.Floer.ThickenedTrajectory

end
