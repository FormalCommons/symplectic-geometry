/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Trans
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.CylinderTrans
import SymplecticGeometry.Geometry.Symplectic.Manifold.CylinderChernNumber
import TauCeti.Geometry.Symplectic.WittExtension

/-!
# The gradings at the two ends of a cylinder with a symplectic frame

Let `x` be a one-periodic solution of `X_{H_t} = ω.hamiltonianVectorField (-H_t)` and `y` one of
`X_{H'_t} = ω.hamiltonianVectorField (-H'_t)`, for two Hamiltonians `H` and `H'` that may differ,
whose loops lie in the class `c`, `β` a capping of `x` by a class of cylinders from the reference
loop `R.point c`, and `v` a smooth cylinder from the loop of `x` to the loop of `y`
(`TauCeti.IsSmoothCylinder`), which is a cylinder `w` on `[0, 1] × ℝ`. Let `χ` be a symplectic frame
of the tangent bundle along `v` on the unit square, with any finite-dimensional symplectic model
`(W, ω₀)`, periodic on every loop: `χ (s, 1) = χ (s, 0)`. Write `CZ_x` and `CZ_y` for the
Conley–Zehnder indices of `x` and `y` read in the frames `t ↦ χ (0, t)` and `t ↦ χ (1, t)` of the
two ends (`SymplecticGeometry.Floer.LoopCappedOrbit.frameConleyZehnderIndex`, Tau Ceti's
`TauCeti.SmoothTwoForm.frameConleyZehnderIndex` of their linearized flows).

This file shows that the indices of `x` and `y` through cylinders from their loops to the reference
loop (`SymplecticGeometry.Floer.LoopCappedOrbit.cylinderConleyZehnderIndex`) that represent the
reversed cappings `β.symm` and `(β.trans (CylinderClass.mk w)).symm` are `CZ_x + 2 m` and
`CZ_y + 2 m` for one integer `m`. So the difference of the two indices is `CZ_y - CZ_x`, and the
gradings of the capped solutions `⟨x, β⟩` of `H` and `⟨y, β.trans (CylinderClass.mk w)⟩` of `H'`
differ by `round CZ_y - round CZ_x`, with the grading `n - round (CZ)`. Each index is computed
from the linearized flow along its own solution, so nothing ties `H'` to `H`; with `H' = H` these
are the statements for two solutions of one Hamiltonian.

The proof takes for the cylinder of `y` the reversed `v` followed by the cylinder `u_x` of `x`, and
a frame `χ_x` of `u_x` extending the frame of the reference loop. The index of `y` through the
glued cylinder is its index through the reversed `v` with the reference frame `χ_x (0, ·)` along
the loop of `x` (`TauCeti.IsSmoothCylinder.conleyZehnderIndex_trans_of_isCylinderFrame`). Moving
that reference frame to `χ (0, ·)` adds twice the Maslov index `m` of the change of frame from
`χ (0, ·)` to `χ_x (0, ·)` (`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_add_maslovIndex`),
and the index through the reversed `v` with the reversed `χ` as frame is `CZ_y`. The same change
of frame along the loop of `x` turns the index of `x` through `u_x`, read in `χ_x (0, ·)`, into
`CZ_x + 2 m` (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_add_maslovIndex`).

The same holds for a cylinder `w` that is only continuous and a frame `χ` along `w` on the unit
square that is only continuous into the tangent bundle. Take a smooth cylinder `v` that restricts
to a cylinder `w'` in the class of `w` (`SymplecticGeometry.CylinderClass.exists_isSmoothCylinder`),
and a frame `χ'` along `v` that agrees with `χ` along the loop of `x`: the reversal of a frame of
the reversed `v` extending `χ (0, ·)` (`TauCeti.IsSmoothCylinder.exists_isCylinderFrame`). The
smooth case applies to `v` and `χ'`, and the index of `y` is the same in `χ' (1, ·)` as in
`χ (1, ·)`, since `w` and `w'` lie in one class
(`TauCeti.SmoothTwoForm.IsSymplecticFrame.frameConleyZehnderIndex_eq_of_mk_eq_mk`).

## Main results

In the namespace `SymplecticGeometry.Floer.LoopCappedOrbit`:

* `exists_cylinderConleyZehnderIndex_eq_add`: the two indices are `CZ_x` and `CZ_y` shifted by
  the same even integer.
* `cylinderConleyZehnderIndex_sub_cylinderConleyZehnderIndex`: the difference of the two indices
  is `CZ_y - CZ_x`.
* `grading_sub_grading`: the difference of the gradings is `round CZ_y - round CZ_x`.
* `cylinderConleyZehnderIndex_sub_cylinderConleyZehnderIndex_of_homotopy` and
  `grading_sub_grading_of_homotopy`: the last two for a continuous cylinder `w` and a continuous
  frame along it.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1 (the Conley–Zehnder index in a
  trivialization along the reference loop extended over the capping)
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.2 (the grading of capped orbits)
-/

public section

open scoped Manifold

namespace SymplecticGeometry.Floer.LoopCappedOrbit

open Module TauCeti

variable {E HM M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {ω : SmoothTwoForm I M} {R : ReferenceLoops I ω}

variable {H : ℝ → M → ℝ} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))
  (hω : ω.IsSymplectic) (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))

variable {H' : ℝ → M → ℝ}
  (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H' p.1) p.2⟩ : TangentBundle I M)))
  (hH' : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H' t))

/-- The two indices of `exists_cylinderConleyZehnderIndex_eq_add`, for the cylinder of `y` glued
from the reversed `v` and the cylinder `ux` of `x`, and a frame `χ` with the model of the
reference frames. -/
private theorem exists_cylinderConleyZehnderIndex_eq_add_aux
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H' t)) 1) {v ux : ℝ × ℝ → M}
    (hv : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ periodicSolutionLoop y t) v)
    (hv' : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop y t)
      (fun t : ℝ ↦ periodicSolutionLoop x t) (v ∘ Prod.map (fun s ↦ 1 - s) id))
    (hux : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) ux)
    (huv : ∀ t, (v ∘ Prod.map (fun s ↦ 1 - s) id) (1, t) = ux (0, t))
    {χ : ∀ z : unitInterval × unitInterval,
      EuclideanSpace ℂ (Fin (finrank ℝ E / 2)) ≃L[ℝ] TangentSpace I (v (z.1, z.2))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω
      (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))))
      (fun z : unitInterval × unitInterval ↦ v (z.1, z.2)) χ)
    (hχ₁ : ∀ (s : unitInterval) e, χ (s, 1) e = χ (s, 0) e) :
    ∃ m : ℤ,
      cylinderConleyZehnderIndex R hX hω hH x hux =
        frameConleyZehnderIndex hX hω hH
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) x
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ) + 2 * m ∧
      cylinderConleyZehnderIndex R hX' hω hH' y (hv'.trans hux huv) =
        frameConleyZehnderIndex hX' hω hH'
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) y
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ) + 2 * m := by
  obtain ⟨χx, hχx⟩ :=
    hux.exists_isCylinderFrame hω.isNondegenerate (R.isSymplecticFrame c) (R.frame_zero c)
  have hA := (isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ
  have hA₁ (e) : χ (0, 0) e = χ (0, 1) e := (hχ₁ 0 e).symm
  have hB := hχx.isSymplecticFrame_apply_zero hux
  have hB₁ (e) : χx (0, 0) e = χx (0, 1) e := (hχx.periodic 0 e).symm
  have hper := SmoothTwoForm.trans_symm_zero_eq_trans_symm_one (I := I)
    (γ := fun t : unitInterval ↦ periodicSolutionLoop x t) (χ := fun t ↦ χ (0, t))
    (χ' := fun t ↦ χx (0, t)) hA₁ hB₁
  refine ⟨(imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))).maslovIndex
    (SmoothTwoForm.transitionLoop hA.continuous hB.continuous hper)
    (SmoothTwoForm.apply_transitionLoop_apply hA hB hper), ?_, ?_⟩
  · rw [cylinderConleyZehnderIndex_def, frameConleyZehnderIndex_def hX hω hH _ x hA,
      hux.conleyZehnderIndex_eq hω.isNondegenerate (R.isSymplecticFrame c) (R.frame_zero c) hχx,
      SmoothTwoForm.frameConleyZehnderIndex_eq_add_maslovIndex hA hB hper]
  · -- The reversed `χ` is a frame of the reversed `v` extending `χ (0, ·)`.
    have hχ' : SmoothTwoForm.IsCylinderFrame ω (γ₀ := fun t : ℝ ↦ periodicSolutionLoop x t)
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))))
        (v ∘ Prod.map (fun s ↦ 1 - s) id) (fun t ↦ χ (0, t))
        (fun z ↦ χ (unitInterval.symm z.1, z.2)) :=
      { isSymplecticFrame := hχ.comp (g := fun z : unitInterval × unitInterval ↦
          (unitInterval.symm z.1, z.2))
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
        seam := fun s e ↦ hχ₁ _ e
        -- The two sides lie in the tangent spaces at `v (0, t)` and at the point `t` of the loop
        -- of `x`, equal only definitionally, so `rw` leaves a goal for `rfl`.
        apply_one := fun t e ↦ by dsimp only; rw [unitInterval.symm_one]; rfl }
    rw [cylinderConleyZehnderIndex_def, frameConleyZehnderIndex_def hX' hω hH' _ y
        ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ),
      hv'.conleyZehnderIndex_trans_of_isCylinderFrame hω.isNondegenerate hux huv
        (R.isSymplecticFrame c) (R.frame_zero c) hχx,
      hv'.conleyZehnderIndex_eq_add_maslovIndex hω.isNondegenerate hA hA₁ hB hB₁,
      hv'.conleyZehnderIndex_eq hω.isNondegenerate hA hA₁ hχ']
    congr 1
    exact SmoothTwoForm.frameConleyZehnderIndex_reparam _ _ _ continuous_id rfl rfl _ _ _
      (fun t e ↦ by rw [unitInterval.symm_zero]; rfl) fun _ _ ↦ rfl

/-- **The indices at the two ends of a smooth cylinder with a symplectic frame.** Let `x`, `y` be
periodic solutions of the Hamiltonians `H` and `H'`, `β` a capping of `x`, `v` a smooth cylinder
from the loop of `x` to the loop of `y` that is the cylinder `w` on `[0, 1] × ℝ`, and `χ` a
symplectic frame along `v` on the unit square, with a finite-dimensional symplectic model `(W, ω₀)`,
periodic on every loop. Then there is an integer `m` such that the Conley–Zehnder index of `x`
through every smooth cylinder to the reference loop representing `β.symm` is `CZ_x + 2 m`, and that
of `y` through every smooth cylinder to the reference loop representing
`(β.trans (CylinderClass.mk w)).symm` is `CZ_y + 2 m`, where `CZ_x` and `CZ_y` are the indices of
the linearized flows along `x` and `y` read in the frames `t ↦ χ (0, t)` and `t ↦ χ (1, t)`. -/
theorem exists_cylinderConleyZehnderIndex_eq_add {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H' t)) 1)
    (β : CylinderClass (R.point c) (periodicSolutionLoop x)) {v : ℝ × ℝ → M}
    (hv : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ periodicSolutionLoop y t) v)
    {w : ContinuousMap.Homotopy (periodicSolutionLoop x) (periodicSolutionLoop y)}
    (hw : ∀ (s : unitInterval) (t : ℝ), w (s, t) = v (s, t))
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (v (z.1, z.2))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun z : unitInterval × unitInterval ↦ v (z.1, z.2)) χ)
    (hχ₁ : ∀ (s : unitInterval) e, χ (s, 1) e = χ (s, 0) e) :
    ∃ m : ℤ,
      (∀ {ux : ℝ × ℝ → M} (hux : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
          (fun t : ℝ ↦ R.point c t) ux)
          {wx : ContinuousMap.Homotopy (periodicSolutionLoop x) (R.point c)},
          (∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → wx (s, t) = ux (s, t)) →
          CylinderClass.mk wx = β.symm →
        cylinderConleyZehnderIndex R hX hω hH x hux =
          frameConleyZehnderIndex hX hω hH ω₀ x
              ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ) + 2 * m) ∧
      (∀ {uy : ℝ × ℝ → M} (huy : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop y t)
          (fun t : ℝ ↦ R.point c t) uy)
          {wy : ContinuousMap.Homotopy (periodicSolutionLoop y) (R.point c)},
          (∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → wy (s, t) = uy (s, t)) →
          CylinderClass.mk wy = (β.trans (CylinderClass.mk w)).symm →
        cylinderConleyZehnderIndex R hX' hω hH' y huy =
          frameConleyZehnderIndex hX' hω hH' ω₀ y
              ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ) + 2 * m) := by
  -- Move the model of `χ` to that of the reference frames.
  obtain ⟨e, he⟩ := SymplecticForm.exists_isSymplectomorphism
    (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) ω₀
    ((R.frame c 0).toLinearEquiv.finrank_eq.trans (χ (0, 0)).toLinearEquiv.finrank_eq.symm)
  have he' : ∀ a b, ω₀ (e.toContinuousLinearEquiv a) (e.toContinuousLinearEquiv b) =
      imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) a b :=
    he.apply
  -- The reversed `v` followed by a cylinder `ux` of `x` is a cylinder of `y`.
  have hvy (t : ℝ) : v (1, t) = periodicSolutionLoop y t := by
    simpa using (hw 1 t).symm
  have hv' : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop y t)
      (fun t : ℝ ↦ periodicSolutionLoop x t) (v ∘ Prod.map (fun s ↦ 1 - s) id) := by
    have h := hv.comp_prodMap_one_sub
    rwa [show (fun t ↦ v (1, t)) = fun t : ℝ ↦ periodicSolutionLoop y t from funext hvy] at h
  obtain ⟨ux, wx, hux, hwx, hβx⟩ := CylinderClass.exists_isSmoothCylinder
    (contMDiff_periodicSolutionLoop_coe hX x) (R.contMDiff_point_coe c) β.symm
  have huv (t : ℝ) : (v ∘ Prod.map (fun s ↦ 1 - s) id) (1, t) = ux (0, t) := by
    simp [hv.apply_zero, hux.apply_zero]
  obtain ⟨-, wy, hwy, hβy⟩ := CylinderClass.exists_mk_eq_trans_rectangleTrans
    (w := w.symm) (u := v ∘ Prod.map (fun s ↦ 1 - s) id)
    (fun s t ↦ by simp [ContinuousMap.Homotopy.symm_apply, hw]) hwx
  rw [CylinderClass.mk_symm, hβx, ← CylinderClass.trans_symm_rev] at hβy
  obtain ⟨m, hmx, hmy⟩ := exists_cylinderConleyZehnderIndex_eq_add_aux hX hω hH hX' hH' x y hv hv'
    hux huv (hχ.trans e.toContinuousLinearEquiv he') fun s a ↦ hχ₁ s _
  refine ⟨m, fun hux' wx' hwx' hβx' ↦ ?_, fun huy wy' hwy' hβy' ↦ ?_⟩
  · rw [cylinderConleyZehnderIndex_eq_of_mk_eq hX hω hH x hux hux' (fun s t _ ↦ hwx s t) hwx'
      (hβx.trans hβx'.symm), hmx]
    exact congrArg (· + _) (frameConleyZehnderIndex_trans hX hω hH _ _ _ he')
  · rw [cylinderConleyZehnderIndex_eq_of_mk_eq hX' hω hH' y (hv'.trans hux huv) huy
      (fun s t _ ↦ hwy s t) hwy' (hβy.trans hβy'.symm), hmy]
    exact congrArg (· + _) (frameConleyZehnderIndex_trans hX' hω hH' _ _ _ he')

/-- **The difference of the indices at the two ends of a smooth cylinder with a symplectic
frame.** In the setting of `exists_cylinderConleyZehnderIndex_eq_add`, let `ux`, `uy` be smooth
cylinders from the loops of `x` and `y` to the reference loop representing `β.symm` and
`(β.trans (CylinderClass.mk w)).symm`. Then the index of `y` through `uy` minus that of `x`
through `ux` is `CZ_y - CZ_x`, the difference of the indices of the linearized flows along `y`
and `x` read in the frames `t ↦ χ (1, t)` and `t ↦ χ (0, t)`. -/
theorem cylinderConleyZehnderIndex_sub_cylinderConleyZehnderIndex {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H' t)) 1)
    (β : CylinderClass (R.point c) (periodicSolutionLoop x)) {v : ℝ × ℝ → M}
    (hv : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ periodicSolutionLoop y t) v)
    {w : ContinuousMap.Homotopy (periodicSolutionLoop x) (periodicSolutionLoop y)}
    (hw : ∀ (s : unitInterval) (t : ℝ), w (s, t) = v (s, t))
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (v (z.1, z.2))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun z : unitInterval × unitInterval ↦ v (z.1, z.2)) χ)
    (hχ₁ : ∀ (s : unitInterval) e, χ (s, 1) e = χ (s, 0) e) {ux uy : ℝ × ℝ → M}
    (hux : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) ux)
    {wx : ContinuousMap.Homotopy (periodicSolutionLoop x) (R.point c)}
    (hwx : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → wx (s, t) = ux (s, t))
    (hβx : CylinderClass.mk wx = β.symm)
    (huy : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop y t)
      (fun t : ℝ ↦ R.point c t) uy)
    {wy : ContinuousMap.Homotopy (periodicSolutionLoop y) (R.point c)}
    (hwy : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → wy (s, t) = uy (s, t))
    (hβy : CylinderClass.mk wy = (β.trans (CylinderClass.mk w)).symm) :
    cylinderConleyZehnderIndex R hX' hω hH' y huy - cylinderConleyZehnderIndex R hX hω hH x hux =
      frameConleyZehnderIndex hX' hω hH' ω₀ y
        ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ) -
        frameConleyZehnderIndex hX hω hH ω₀ x
        ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ) := by
  obtain ⟨m, hmx, hmy⟩ :=
    exists_cylinderConleyZehnderIndex_eq_add hX hω hH hX' hH' x y β hv hw hχ hχ₁
  rw [hmx hux hwx hβx, hmy huy hwy hβy]
  ring

/-- **The gradings at the two ends of a smooth cylinder with a symplectic frame.** Let `x`, `y` be
periodic solutions of the Hamiltonians `H` and `H'` in the class `c`, `β` a capping of `x`, `v` a
smooth cylinder from the loop of `x` to the loop of `y` that is the cylinder `w` on `[0, 1] × ℝ`,
and `χ` a symplectic frame along `v` on the unit square, with a finite-dimensional symplectic model,
periodic on every loop. Then the grading of `⟨x, β⟩` minus that of
`⟨y, β.trans (CylinderClass.mk w)⟩` is `round CZ_y - round CZ_x`, where `CZ_x` and `CZ_y` are the
Conley–Zehnder indices of the linearized flows along `x` and `y` read in the frames `t ↦ χ (0, t)`
and `t ↦ χ (1, t)`. -/
theorem grading_sub_grading {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c})
    (y : {y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H' t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop y) = c})
    (β : CylinderClass (R.point c) (periodicSolutionLoop x.val)) {v : ℝ × ℝ → M}
    (hv : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x.val t)
      (fun t : ℝ ↦ periodicSolutionLoop y.val t) v)
    {w : ContinuousMap.Homotopy (periodicSolutionLoop x.val) (periodicSolutionLoop y.val)}
    (hw : ∀ (s : unitInterval) (t : ℝ), w (s, t) = v (s, t))
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (v (z.1, z.2))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun z : unitInterval × unitInterval ↦ v (z.1, z.2)) χ)
    (hχ₁ : ∀ (s : unitInterval) e, χ (s, 1) e = χ (s, 0) e) :
    grading hX hω hH (⟨x, β⟩ : LoopCappedOrbit R H c) -
        grading hX' hω hH' (⟨y, β.trans (CylinderClass.mk w)⟩ : LoopCappedOrbit R H' c) =
      round (frameConleyZehnderIndex hX' hω hH' ω₀ y.val
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ)) -
        round (frameConleyZehnderIndex hX hω hH ω₀ x.val
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ)) := by
  obtain ⟨m, hmx, hmy⟩ :=
    exists_cylinderConleyZehnderIndex_eq_add hX hω hH hX' hH' x.val y.val β hv hw hχ hχ₁
  obtain ⟨ux, wx, hux, hwx, hβx⟩ := CylinderClass.exists_isSmoothCylinder
    (contMDiff_periodicSolutionLoop_coe hX x.val) (R.contMDiff_point_coe c) β.symm
  obtain ⟨uy, wy, huy, hwy, hβy⟩ := CylinderClass.exists_isSmoothCylinder
    (contMDiff_periodicSolutionLoop_coe hX' y.val) (R.contMDiff_point_coe c)
    (β.trans (CylinderClass.mk w)).symm
  rw [grading_mk hX hω hH x β hux (fun s t _ ↦ hwx s t) hβx,
    grading_mk hX' hω hH' y _ huy (fun s t _ ↦ hwy s t) hβy, hmx hux (fun s t _ ↦ hwx s t) hβx,
    hmy huy (fun s t _ ↦ hwy s t) hβy, ← Int.cast_ofNat, ← Int.cast_mul, round_add_intCast,
    round_add_intCast, sub_sub_sub_cancel_left]
  exact add_sub_add_right_eq_sub _ _ _

/-! ### Continuous cylinders and frames -/

/-- A continuous cylinder `w` from the loop of `x` to the loop of `y`, with a continuous symplectic
frame `χ` along it on the unit square that is periodic on every loop, can be replaced by a smooth
cylinder `v` that restricts to a cylinder `w'` in the class of `w`, with a frame `χ'` along `v` on
the unit square, periodic on every loop, in which the Conley–Zehnder indices of `x` and `y` are
those read in `χ (0, ·)` and `χ (1, ·)`. -/
private theorem exists_isSmoothCylinder_frameConleyZehnderIndex_eq {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H' t)) 1)
    (w : ContinuousMap.Homotopy (periodicSolutionLoop x) (periodicSolutionLoop y))
    {χ : ∀ z : unitInterval × unitInterval,
      W ≃L[ℝ] TangentSpace I (w (z.1, ((z.2 : ℝ) : AddCircle (1 : ℝ))))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun z : unitInterval × unitInterval ↦ w (z.1, ((z.2 : ℝ) : AddCircle (1 : ℝ)))) χ)
    (hχ₁ : ∀ (s : unitInterval) e, χ (s, 1) e = χ (s, 0) e) :
    ∃ (v : ℝ × ℝ → M) (hv : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
        (fun t : ℝ ↦ periodicSolutionLoop y t) v)
      (w' : ContinuousMap.Homotopy (periodicSolutionLoop x) (periodicSolutionLoop y))
      (_ : ∀ (s : unitInterval) (t : ℝ), w' (s, t) = v (s, t))
      (χ' : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (v (z.1, z.2)))
      (hχ' : SmoothTwoForm.IsSymplecticFrame ω ω₀
        (fun z : unitInterval × unitInterval ↦ v (z.1, z.2)) χ')
      (_ : ∀ (s : unitInterval) e, χ' (s, 1) e = χ' (s, 0) e),
      CylinderClass.mk w' = CylinderClass.mk w ∧
      frameConleyZehnderIndex hX hω hH ω₀ x
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ') =
        frameConleyZehnderIndex hX hω hH ω₀ x
          ((hχ.comp (Continuous.prodMk_right 0)).congr fun _ ↦ (w.apply_zero _).symm) ∧
      frameConleyZehnderIndex hX' hω hH' ω₀ y
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ') =
        frameConleyZehnderIndex hX' hω hH' ω₀ y
          ((hχ.comp (Continuous.prodMk_right 1)).congr fun _ ↦ (w.apply_one _).symm) := by
  obtain ⟨v, w', hv, hw', hc⟩ := CylinderClass.exists_isSmoothCylinder
    (contMDiff_periodicSolutionLoop_coe hX x) (contMDiff_periodicSolutionLoop_coe hX' y)
    (CylinderClass.mk w)
  have hvy (t : ℝ) : v (1, t) = periodicSolutionLoop y t := by
    simpa using (hw' 1 t).symm
  have hv' : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop y t)
      (fun t : ℝ ↦ periodicSolutionLoop x t) (v ∘ Prod.map (fun s ↦ 1 - s) id) := by
    have h := hv.comp_prodMap_one_sub
    rwa [show (fun t ↦ v (1, t)) = fun t : ℝ ↦ periodicSolutionLoop y t from funext hvy] at h
  -- A frame of the reversed `v` extending `χ (0, ·)` along the loop of `x`, run backwards.
  have hA : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun t : unitInterval ↦ periodicSolutionLoop x (t : ℝ)) fun t ↦ χ (0, t) :=
    (hχ.comp (Continuous.prodMk_right 0)).congr fun _ ↦ (w.apply_zero _).symm
  obtain ⟨χr, hχr⟩ := hv'.exists_isCylinderFrame hω.isNondegenerate hA fun e ↦ (hχ₁ 0 e).symm
  let χ' : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (v (z.1, z.2)) :=
    fun z ↦ χr (unitInterval.symm z.1, z.2)
  have hχ' : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun z : unitInterval × unitInterval ↦ v (z.1, z.2)) χ' :=
    (hχr.isSymplecticFrame.comp (g := fun z : unitInterval × unitInterval ↦
      (unitInterval.symm z.1, z.2))
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).congr
      fun z ↦ by simp [unitInterval.coe_symm_eq]
  have hχ'₁ (s : unitInterval) (e : W) : χ' (s, 1) e = χ' (s, 0) e := hχr.periodic _ e
  have hχ'₀ (t : unitInterval) (e : W) : χ' (0, t) e = χ (0, t) e := by
    simp only [χ']
    rw [unitInterval.symm_zero]
    exact hχr.apply_one t e
  refine ⟨v, hv, w', hw', χ', hχ', hχ'₁, hc, ?_, ?_⟩
  · exact (frameConleyZehnderIndex_def ..).trans
      ((SmoothTwoForm.frameConleyZehnderIndex_reparam _ _ _ continuous_id rfl rfl _ _ _ hχ'₀
        fun _ _ ↦ rfl).trans (frameConleyZehnderIndex_def ..).symm)
  · -- `w`, read on the plane, and `v` agree along `s = 0` and lie in one class.
    let u : ℝ × ℝ → M := fun p ↦ w (Set.projIcc 0 1 zero_le_one p.1, (p.2 : AddCircle (1 : ℝ)))
    have hχu : SmoothTwoForm.IsSymplecticFrame ω ω₀
        (fun z : unitInterval × unitInterval ↦ u (z.1, z.2)) χ :=
      hχ.congr fun z ↦ by simp [u]
    refine (frameConleyZehnderIndex_def ..).trans
      ((SmoothTwoForm.IsSymplecticFrame.frameConleyZehnderIndex_eq_of_mk_eq_mk
        hω.isNondegenerate hc.symm (fun t ↦ by simp [u, hv.apply_zero]) (fun s t _ ↦ by simp [u])
        (fun s t _ ↦ hw' s t) hχu hχ' hχ₁ hχ'₁ (fun t e ↦ (hχ'₀ t e).symm)
        (fun t ↦ by simp [u]) _ _).trans (frameConleyZehnderIndex_def ..).symm)

/-- **The indices at the two ends of a continuous cylinder with a symplectic frame.** Let `x`, `y`
be periodic solutions of the Hamiltonians `H` and `H'`, `β` a capping of `x`, `w` a continuous
cylinder from the loop of `x` to the loop of `y`, and `χ` a symplectic frame along `w` on the unit
square, continuous into the tangent bundle, with a finite-dimensional symplectic model `(W, ω₀)`,
periodic on every loop. Let `ux`, `uy` be smooth cylinders from the loops of `x` and `y` to the
reference loop representing `β.symm` and `(β.trans (CylinderClass.mk w)).symm`. Then the index of
`y` through `uy` minus that of `x` through `ux` is `CZ_y - CZ_x`, the difference of the indices of
the linearized flows along `y` and `x` read in the frames `t ↦ χ (1, t)` and `t ↦ χ (0, t)`. -/
theorem cylinderConleyZehnderIndex_sub_cylinderConleyZehnderIndex_of_homotopy {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H' t)) 1)
    (β : CylinderClass (R.point c) (periodicSolutionLoop x))
    (w : ContinuousMap.Homotopy (periodicSolutionLoop x) (periodicSolutionLoop y))
    {χ : ∀ z : unitInterval × unitInterval,
      W ≃L[ℝ] TangentSpace I (w (z.1, ((z.2 : ℝ) : AddCircle (1 : ℝ))))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun z : unitInterval × unitInterval ↦ w (z.1, ((z.2 : ℝ) : AddCircle (1 : ℝ)))) χ)
    (hχ₁ : ∀ (s : unitInterval) e, χ (s, 1) e = χ (s, 0) e) {ux uy : ℝ × ℝ → M}
    (hux : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) ux)
    {wx : ContinuousMap.Homotopy (periodicSolutionLoop x) (R.point c)}
    (hwx : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → wx (s, t) = ux (s, t))
    (hβx : CylinderClass.mk wx = β.symm)
    (huy : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop y t)
      (fun t : ℝ ↦ R.point c t) uy)
    {wy : ContinuousMap.Homotopy (periodicSolutionLoop y) (R.point c)}
    (hwy : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → wy (s, t) = uy (s, t))
    (hβy : CylinderClass.mk wy = (β.trans (CylinderClass.mk w)).symm) :
    cylinderConleyZehnderIndex R hX' hω hH' y huy - cylinderConleyZehnderIndex R hX hω hH x hux =
      frameConleyZehnderIndex hX' hω hH' ω₀ y
        ((hχ.comp (Continuous.prodMk_right 1)).congr fun _ ↦ (w.apply_one _).symm) -
        frameConleyZehnderIndex hX hω hH ω₀ x
        ((hχ.comp (Continuous.prodMk_right 0)).congr fun _ ↦ (w.apply_zero _).symm) := by
  obtain ⟨v, hv, w', hw', χ', hχ', hχ'₁, hc, hx, hy⟩ :=
    exists_isSmoothCylinder_frameConleyZehnderIndex_eq hX hω hH hX' hH' x y w hχ hχ₁
  rw [← hx, ← hy]
  exact cylinderConleyZehnderIndex_sub_cylinderConleyZehnderIndex hX hω hH hX' hH' x y β hv hw' hχ'
    hχ'₁ hux hwx hβx huy hwy (hβy.trans (by rw [hc]))

/-- **The gradings at the two ends of a continuous cylinder with a symplectic frame.** Let `x`, `y`
be periodic solutions of the Hamiltonians `H` and `H'` in the class `c`, `β` a capping of `x`, `w` a
continuous cylinder from the loop of `x` to the loop of `y`, and `χ` a symplectic frame along `w` on
the unit square, continuous into the tangent bundle, with a finite-dimensional symplectic model,
periodic on every loop. Then the grading of `⟨x, β⟩` minus that of
`⟨y, β.trans (CylinderClass.mk w)⟩` is `round CZ_y - round CZ_x`, where `CZ_x` and `CZ_y` are the
Conley–Zehnder indices of the linearized flows along `x` and `y` read in the frames `t ↦ χ (0, t)`
and `t ↦ χ (1, t)`. -/
theorem grading_sub_grading_of_homotopy {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c})
    (y : {y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H' t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop y) = c})
    (β : CylinderClass (R.point c) (periodicSolutionLoop x.val))
    (w : ContinuousMap.Homotopy (periodicSolutionLoop x.val) (periodicSolutionLoop y.val))
    {χ : ∀ z : unitInterval × unitInterval,
      W ≃L[ℝ] TangentSpace I (w (z.1, ((z.2 : ℝ) : AddCircle (1 : ℝ))))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun z : unitInterval × unitInterval ↦ w (z.1, ((z.2 : ℝ) : AddCircle (1 : ℝ)))) χ)
    (hχ₁ : ∀ (s : unitInterval) e, χ (s, 1) e = χ (s, 0) e) :
    grading hX hω hH (⟨x, β⟩ : LoopCappedOrbit R H c) -
        grading hX' hω hH' (⟨y, β.trans (CylinderClass.mk w)⟩ : LoopCappedOrbit R H' c) =
      round (frameConleyZehnderIndex hX' hω hH' ω₀ y.val
          ((hχ.comp (Continuous.prodMk_right 1)).congr fun _ ↦ (w.apply_one _).symm)) -
        round (frameConleyZehnderIndex hX hω hH ω₀ x.val
          ((hχ.comp (Continuous.prodMk_right 0)).congr fun _ ↦ (w.apply_zero _).symm)) := by
  obtain ⟨v, hv, w', hw', χ', hχ', hχ'₁, hc, hx, hy⟩ :=
    exists_isSmoothCylinder_frameConleyZehnderIndex_eq hX hω hH hX' hH' x.val y.val w hχ hχ₁
  rw [← hx, ← hy, ← hc]
  exact grading_sub_grading hX hω hH hX' hH' x y β hv hw' hχ' hχ'₁

end SymplecticGeometry.Floer.LoopCappedOrbit

end
