/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Trans
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.CylinderTrans
import TauCeti.Geometry.Symplectic.WittExtension

/-!
# The gradings at the two ends of a smooth cylinder with a symplectic frame

Let `x` and `y` be one-periodic solutions of `X_{H_t} = ω.hamiltonianVectorField (-H_t)` whose
loops lie in the class `c`, `β` a capping of `x` by a class of cylinders from the reference loop
`R.point c`, and `v` a smooth cylinder from the loop of `x` to the loop of `y`
(`TauCeti.IsSmoothCylinder`), which is a cylinder `w` on `[0, 1] × ℝ`. Let `χ` be a symplectic
frame of the tangent bundle along `v` on the unit square, with any finite-dimensional symplectic
model `(W, ω₀)`, periodic on every loop: `χ (s, 1) = χ (s, 0)`. Write `CZ_x` and `CZ_y` for the
Conley–Zehnder indices (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex`) of the linearized flows
along `x` and `y`, read in the frames `t ↦ χ (0, t)` and `t ↦ χ (1, t)` of the two ends.

This file shows that the indices of `x` and `y` through cylinders from their loops to the reference
loop (`SymplecticGeometry.Floer.LoopCappedOrbit.cylinderConleyZehnderIndex`) that represent the
reversed cappings `β.symm` and `(β.trans (CylinderClass.mk w)).symm` are `CZ_x + 2 m` and
`CZ_y + 2 m` for one integer `m`. So the difference of the two indices is `CZ_y - CZ_x`, and the
gradings of the capped solutions `⟨x, β⟩` and `⟨y, β.trans (CylinderClass.mk w)⟩` differ by
`round CZ_y - round CZ_x`, with the grading `n - round (CZ)`.

The proof takes for the cylinder of `y` the reversed `v` followed by the cylinder `u_x` of `x`, and
a frame `χ_x` of `u_x` extending the frame of the reference loop. The index of `y` through the
glued cylinder is its index through the reversed `v` with the reference frame `χ_x (0, ·)` along
the loop of `x` (`TauCeti.IsSmoothCylinder.conleyZehnderIndex_trans_of_isCylinderFrame`). Moving
that reference frame to `χ (0, ·)` adds twice the Maslov index `m` of the change of frame from
`χ (0, ·)` to `χ_x (0, ·)` (`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_add_maslovIndex`),
and the index through the reversed `v` with the reversed `χ` as frame is `CZ_y`. The same change
of frame along the loop of `x` turns the index of `x` through `u_x`, read in `χ_x (0, ·)`, into
`CZ_x + 2 m` (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_add_maslovIndex`).

## Main results

* `TauCeti.IsSmoothSeamedCylinder.isSymplecticFrame_apply_one`: a frame along a seamed cylinder
  restricts to a frame along its final path.

In the namespace `SymplecticGeometry.Floer.LoopCappedOrbit`:

* `cylinderConleyZehnderIndex_eq_of_mk_eq`: the index of a solution through a cylinder depends
  only on the class of the cylinder.
* `exists_cylinderConleyZehnderIndex_eq_add`: the two indices are `CZ_x` and `CZ_y` shifted by
  the same even integer.
* `cylinderConleyZehnderIndex_sub_cylinderConleyZehnderIndex`: the difference of the two indices
  is `CZ_y - CZ_x`.
* `grading_sub_grading`: the difference of the gradings is `round CZ_y - round CZ_x`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1 (the Conley–Zehnder index in a
  trivialization along the reference loop extended over the capping)
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.2 (the grading of capped orbits)
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ω₀ : SymplecticForm W}
  {f : M → M} {γ γ₀ : ℝ → M} {u : ℝ × ℝ → M}

/-- A symplectic frame along a seamed cylinder to `γ₀` on the unit square restricts, along the
edge `s = 1` where the cylinder runs along `γ₀`, to a symplectic frame along `γ₀`. -/
theorem IsSmoothSeamedCylinder.isSymplecticFrame_apply_one
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    (hχ : SmoothTwoForm.IsSymplecticFrame σ ω₀
      (fun z : unitInterval × unitInterval ↦ u (z.1, z.2)) χ) :
    SmoothTwoForm.IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) fun t ↦ χ (1, t) :=
  (hχ.comp ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)).congr fun t ↦ by
    simpa using (hu.apply_one t t.property).symm

end TauCeti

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

/-- **The index through a cylinder depends only on its class.** Two smooth cylinders `u`, `u'`
from the loop of a periodic solution `x` to the reference loop `R.point c` whose restrictions to
the unit square represent the same class give the same Conley–Zehnder index of `x`. -/
theorem cylinderConleyZehnderIndex_eq_of_mk_eq
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1) {u u' : ℝ × ℝ → M}
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) u)
    (hu' : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) u')
    {w w' : ContinuousMap.Homotopy (periodicSolutionLoop x) (R.point c)}
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t))
    (hww' : CylinderClass.mk w = CylinderClass.mk w') :
    cylinderConleyZehnderIndex R hX hω hH x hu' = cylinderConleyZehnderIndex R hX hω hH x hu := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨hω.isNondegenerate.two_mul_finrank_euclideanSpace (x.val 0)⟩
  rw [cylinderConleyZehnderIndex_eq_sub_of_mk hX hω hH
    (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) x hu hu' hw hw'
    (CylinderClass.symm_symm (CylinderClass.mk w)).symm
    (hww'.symm.trans (CylinderClass.symm_symm (CylinderClass.mk w)).symm)]
  simp

/-- The two indices of `exists_cylinderConleyZehnderIndex_eq_add`, for the cylinder of `y` glued
from the reversed `v` and the cylinder `ux` of `x`, and a frame `χ` with the model of the
reference frames. -/
private theorem exists_cylinderConleyZehnderIndex_eq_add_aux
    (x y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1) {v ux : ℝ × ℝ → M}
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
        SmoothTwoForm.frameConleyZehnderIndex
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))))
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ)
          ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe x)).comp
              (continuous_subtypeVal.prodMap continuous_id))
          (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
            (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
            (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe x) t) + 2 * m ∧
      cylinderConleyZehnderIndex R hX hω hH y (hv'.trans hux huv) =
        SmoothTwoForm.frameConleyZehnderIndex
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))))
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ)
          ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe y)).comp
              (continuous_subtypeVal.prodMap continuous_id))
          (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
            (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
            (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe y) t) + 2 * m := by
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
  · rw [cylinderConleyZehnderIndex_def, hux.conleyZehnderIndex_eq hω.isNondegenerate
      (R.isSymplecticFrame c) (R.frame_zero c) hχx,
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
    rw [cylinderConleyZehnderIndex_def, hv'.conleyZehnderIndex_trans_of_isCylinderFrame
      hω.isNondegenerate hux huv (R.isSymplecticFrame c) (R.frame_zero c) hχx,
      hv'.conleyZehnderIndex_eq_add_maslovIndex hω.isNondegenerate hA hA₁ hB hB₁,
      hv'.conleyZehnderIndex_eq hω.isNondegenerate hA hA₁ hχ']
    congr 1
    exact SmoothTwoForm.frameConleyZehnderIndex_reparam _ _ _ continuous_id rfl rfl _ _ _
      (fun t e ↦ by rw [unitInterval.symm_zero]; rfl) fun _ _ ↦ rfl

/-- **The indices at the two ends of a smooth cylinder with a symplectic frame.** Let `x`, `y` be
periodic solutions, `β` a capping of `x`, `v` a smooth cylinder from the loop of `x` to the loop
of `y` that is the cylinder `w` on `[0, 1] × ℝ`, and `χ` a symplectic frame along `v` on the unit
square, with a finite-dimensional symplectic model `(W, ω₀)`, periodic on every loop. Then there
is an integer `m` such that the Conley–Zehnder index of `x` through every smooth cylinder to the
reference loop representing `β.symm` is `CZ_x + 2 m`, and that of `y` through every smooth
cylinder to the reference loop representing `(β.trans (CylinderClass.mk w)).symm` is
`CZ_y + 2 m`, where `CZ_x` and `CZ_y` are the indices of the linearized flows along `x` and `y`
read in the frames `t ↦ χ (0, t)` and `t ↦ χ (1, t)`. -/
theorem exists_cylinderConleyZehnderIndex_eq_add {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    (x y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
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
          SmoothTwoForm.frameConleyZehnderIndex ω₀
            ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ)
            ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
              (hasMFDerivAt_periodicSolutionLoop_coe x)).comp
                (continuous_subtypeVal.prodMap continuous_id))
            (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
              (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
              (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
              (hasMFDerivAt_periodicSolutionLoop_coe x) t) + 2 * m) ∧
      (∀ {uy : ℝ × ℝ → M} (huy : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop y t)
          (fun t : ℝ ↦ R.point c t) uy)
          {wy : ContinuousMap.Homotopy (periodicSolutionLoop y) (R.point c)},
          (∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → wy (s, t) = uy (s, t)) →
          CylinderClass.mk wy = (β.trans (CylinderClass.mk w)).symm →
        cylinderConleyZehnderIndex R hX hω hH y huy =
          SmoothTwoForm.frameConleyZehnderIndex ω₀
            ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ)
            ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
              (hasMFDerivAt_periodicSolutionLoop_coe y)).comp
                (continuous_subtypeVal.prodMap continuous_id))
            (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
              (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
              (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
              (hasMFDerivAt_periodicSolutionLoop_coe y) t) + 2 * m) := by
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
  obtain ⟨m, hmx, hmy⟩ := exists_cylinderConleyZehnderIndex_eq_add_aux hX hω hH x y hv hv' hux
    huv (hχ.trans e.toContinuousLinearEquiv he') fun s a ↦ hχ₁ s _
  refine ⟨m, fun hux' wx' hwx' hβx' ↦ ?_, fun huy wy' hwy' hβy' ↦ ?_⟩
  · rw [cylinderConleyZehnderIndex_eq_of_mk_eq hX hω hH x hux hux' (fun s t _ ↦ hwx s t) hwx'
      (hβx.trans hβx'.symm), hmx]
    exact congrArg (· + _) (SmoothTwoForm.frameConleyZehnderIndex_trans
      ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ) _ he' _ _)
  · rw [cylinderConleyZehnderIndex_eq_of_mk_eq hX hω hH y (hv'.trans hux huv) huy
      (fun s t _ ↦ hwy s t) hwy' (hβy.trans hβy'.symm), hmy]
    exact congrArg (· + _) (SmoothTwoForm.frameConleyZehnderIndex_trans
      ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ) _ he' _ _)

/-- **The difference of the indices at the two ends of a smooth cylinder with a symplectic
frame.** In the setting of `exists_cylinderConleyZehnderIndex_eq_add`, let `ux`, `uy` be smooth
cylinders from the loops of `x` and `y` to the reference loop representing `β.symm` and
`(β.trans (CylinderClass.mk w)).symm`. Then the index of `y` through `uy` minus that of `x`
through `ux` is `CZ_y - CZ_x`, the difference of the indices of the linearized flows along `y`
and `x` read in the frames `t ↦ χ (1, t)` and `t ↦ χ (0, t)`. -/
theorem cylinderConleyZehnderIndex_sub_cylinderConleyZehnderIndex {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    (x y : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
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
    cylinderConleyZehnderIndex R hX hω hH y huy - cylinderConleyZehnderIndex R hX hω hH x hux =
      SmoothTwoForm.frameConleyZehnderIndex ω₀
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ)
          ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe y)).comp
              (continuous_subtypeVal.prodMap continuous_id))
          (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
            (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
            (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe y) t) -
        SmoothTwoForm.frameConleyZehnderIndex ω₀
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ)
          ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe x)).comp
              (continuous_subtypeVal.prodMap continuous_id))
          (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
            (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
            (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe x) t) := by
  obtain ⟨m, hmx, hmy⟩ := exists_cylinderConleyZehnderIndex_eq_add hX hω hH x y β hv hw hχ hχ₁
  rw [hmx hux hwx hβx, hmy huy hwy hβy]
  ring

/-- **The gradings at the two ends of a smooth cylinder with a symplectic frame.** Let `x`, `y` be
periodic solutions in the class `c`, `β` a capping of `x`, `v` a smooth cylinder from the loop of
`x` to the loop of `y` that is the cylinder `w` on `[0, 1] × ℝ`, and `χ` a symplectic frame along
`v` on the unit square, with a finite-dimensional symplectic model, periodic on every loop. Then
the grading of `⟨x, β⟩` minus that of `⟨y, β.trans (CylinderClass.mk w)⟩` is
`round CZ_y - round CZ_x`, where `CZ_x` and `CZ_y` are the Conley–Zehnder indices of the
linearized flows along `x` and `y` read in the frames `t ↦ χ (0, t)` and `t ↦ χ (1, t)`. -/
theorem grading_sub_grading {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    (x y : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c})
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
        grading hX hω hH (⟨y, β.trans (CylinderClass.mk w)⟩ : LoopCappedOrbit R H c) =
      round (SmoothTwoForm.frameConleyZehnderIndex ω₀
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_one hχ)
          ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe y.val)).comp
              (continuous_subtypeVal.prodMap continuous_id))
          (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
            (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
            (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe y.val) t)) -
        round (SmoothTwoForm.frameConleyZehnderIndex ω₀
          ((isSmoothSeamedCylinder_id_iff.2 hv).isSymplecticFrame_apply_zero hχ)
          ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe x.val)).comp
              (continuous_subtypeVal.prodMap continuous_id))
          (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
            (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
            (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe x.val) t)) := by
  obtain ⟨m, hmx, hmy⟩ :=
    exists_cylinderConleyZehnderIndex_eq_add hX hω hH x.val y.val β hv hw hχ hχ₁
  obtain ⟨ux, wx, hux, hwx, hβx⟩ := CylinderClass.exists_isSmoothCylinder
    (contMDiff_periodicSolutionLoop_coe hX x.val) (R.contMDiff_point_coe c) β.symm
  obtain ⟨uy, wy, huy, hwy, hβy⟩ := CylinderClass.exists_isSmoothCylinder
    (contMDiff_periodicSolutionLoop_coe hX y.val) (R.contMDiff_point_coe c)
    (β.trans (CylinderClass.mk w)).symm
  rw [grading_mk hX hω hH x β hux (fun s t _ ↦ hwx s t) hβx,
    grading_mk hX hω hH y _ huy (fun s t _ ↦ hwy s t) hβy, hmx hux (fun s t _ ↦ hwx s t) hβx,
    hmy huy (fun s t _ ↦ hwy s t) hβy, ← Int.cast_ofNat, ← Int.cast_mul, round_add_intCast,
    round_add_intCast]
  ring

end SymplecticGeometry.Floer.LoopCappedOrbit

end
