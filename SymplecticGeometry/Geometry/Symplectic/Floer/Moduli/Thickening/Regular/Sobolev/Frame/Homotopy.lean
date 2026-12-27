/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.AsymptoticCylinder
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Symplectic

/-!
# A symplectic frame along a cylinder closed up by its orbits

Let `x` be a thickened Floer trajectory and `i` one of its cylinders. Its map, closed up at its two
ends by the periodic orbits there, traces the homotopy `x.cylinderHomotopy i`
(`SymplecticGeometry.Floer.PreTrajectory.cylinderHomotopy`, defined with the pre-trajectories) from
the loop `x.loop i.castSucc` to the loop `x.loop i.succ`, whose class is the class
`x.cylinderClass i` of the cylinder (`PreTrajectory.mk_cylinderHomotopy`).

A frame `Φ : x.CylinderFrame i F`, normalized to a symplectic frame by
`CylinderFrame.symplecticNormalization` and closed up by its limit frames at the two ends through
`SymplecticGeometry.asymptoticLoopMap`, gives a frame `Φ.homotopyFrame e` along this homotopy on
the square, of the form that
`SymplecticGeometry.Floer.LoopCappedOrbit.grading_sub_grading_of_homotopy` takes: it is a
symplectic frame for `Im ⟪·, ·⟫` (`CylinderFrame.isSymplecticFrame_homotopyFrame`), in
particular continuous into the tangent bundle, it takes the same values at `t = 0` and `t = 1`
(`CylinderFrame.homotopyFrame_one_right`), and it is the limit frame `Φ.limitFrameAtBot t` at
`(0, t)` and `Φ.limitFrameAtTop t` at `(1, t)`.

The continuity at the two closed ends is
`SymplecticGeometry.continuous_asymptoticLoopHomotopy_asymptoticLoopMap`: near the ends the
normalization is `Φ` itself, so it converges where `Φ` does
(`CylinderFrame.tendsto_symplecticNormalization`), and `Φ` converges there to its limit frames
(`CylinderFrame.tendstoLoopC1_limitFrameAtBot`, `CylinderFrame.tendstoLoopC1_limitFrameAtTop`).

## Main definitions and results

* `Floer.ThickenedTrajectory.CylinderFrame.homotopyFrame`: the symplectic frame along the
  homotopy `x.cylinderHomotopy i` built from a frame along the cylinder.
* `CylinderFrame.isSymplecticFrame_homotopyFrame`, `CylinderFrame.homotopyFrame_one_right`,
  `CylinderFrame.homotopyFrame_zero_left`, `CylinderFrame.homotopyFrame_one_left`: it is a
  symplectic frame, periodic on each loop, and the limit frames at the two ends.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.1
-/

public noncomputable section

open TauCeti Filter Set Topology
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
  {x : ThickenedTrajectory σ p q β h 𝔰 A} {i : Fin (x.domain.length + 1)}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

namespace CylinderFrame

variable (Φ : x.CylinderFrame i F) (e : OrthonormalBasis ι ℂ F)

/-- The limit frame of `Φ` at `-∞`, as a family of linear isomorphisms on `[0, 1]`. -/
private def limitEquivAtBot (t : unitInterval) : F ≃L[ℝ] E :=
  (Φ.isUnitaryLoopFrame_limitFrameAtBot.isInvertible t).toContinuousLinearEquiv

/-- The limit frame of `Φ` at `+∞`, as a family of linear isomorphisms on `[0, 1]`. -/
private def limitEquivAtTop (t : unitInterval) : F ≃L[ℝ] E :=
  (Φ.isUnitaryLoopFrame_limitFrameAtTop.isInvertible t).toContinuousLinearEquiv

private theorem limitEquivAtBot_apply (t : unitInterval) (v : F) :
    Φ.limitEquivAtBot t v = Φ.limitFrameAtBot t v :=
  (Φ.isUnitaryLoopFrame_limitFrameAtBot.isInvertible t).toContinuousLinearEquiv_apply v

private theorem limitEquivAtTop_apply (t : unitInterval) (v : F) :
    Φ.limitEquivAtTop t v = Φ.limitFrameAtTop t v :=
  (Φ.isUnitaryLoopFrame_limitFrameAtTop.isInvertible t).toContinuousLinearEquiv_apply v

/-- **The symplectic frame along the closed-up cylinder** built from a frame `Φ` along the
cylinder: the map of the square `SymplecticGeometry.asymptoticLoopMap` of the symplectic
normalization `Φ.symplecticNormalization e` and of the limit frames of `Φ`. At the point `(r, t)`
of the square it is the limit frame `Φ.limitFrameAtBot t` for `r = 0`, the limit frame
`Φ.limitFrameAtTop t` for `r = 1`, and the normalization at `(log (r / (1 - r)), t)` otherwise, a
linear isomorphism from `F` to the tangent space at the point `x.cylinderHomotopy i (r, t)`. -/
def homotopyFrame (z : unitInterval × unitInterval) :
    F ≃L[ℝ] TangentSpace I (x.cylinderHomotopy i (z.1, ((z.2 : ℝ) : AddCircle (1 : ℝ)))) :=
  asymptoticLoopMap (Φ.symplecticNormalization e) Φ.limitEquivAtBot Φ.limitEquivAtTop z

/-- The symplectic normalization of `Φ`, as a family of linear maps into the model space. -/
private def normalizationCLM (z : ℝ × ℝ) : F →L[ℝ] E :=
  (Φ.symplecticNormalization e z).toContinuousLinearMap

private theorem normalizationCLM_eq_comp :
    Φ.normalizationCLM e =
      (ContinuousLinearEquiv.toContinuousLinearMap : (F ≃L[ℝ] E) → F →L[ℝ] E) ∘
        Φ.symplecticNormalization e :=
  rfl

private theorem normalizationCLM_apply (z : ℝ × ℝ) (v : F) :
    Φ.normalizationCLM e z v = Φ.symplecticNormalization e z v :=
  rfl

/-- On each vector, the frame along the closed-up cylinder is `SymplecticGeometry.asymptoticLoopMap`
of the symplectic normalization of `Φ` and of its limit frames, as families of linear maps into
the model space, where the vectors of all the tangent spaces live. -/
private theorem homotopyFrame_apply (z : unitInterval × unitInterval) (v : F) :
    Φ.homotopyFrame e z v = asymptoticLoopMap (Φ.normalizationCLM e)
      (fun t : unitInterval ↦ Φ.limitFrameAtBot t) (fun t : unitInterval ↦ Φ.limitFrameAtTop t)
      z v := by
  have hB : ContinuousLinearEquiv.toContinuousLinearMap ∘ Φ.limitEquivAtBot =
      fun t : unitInterval ↦ Φ.limitFrameAtBot t :=
    funext fun t ↦ ContinuousLinearMap.ext (Φ.limitEquivAtBot_apply t)
  have hT : ContinuousLinearEquiv.toContinuousLinearMap ∘ Φ.limitEquivAtTop =
      fun t : unitInterval ↦ Φ.limitFrameAtTop t :=
    funext fun t ↦ ContinuousLinearMap.ext (Φ.limitEquivAtTop_apply t)
  rw [← hB, ← hT, normalizationCLM_eq_comp]
  refine Eq.trans ?_ (congrArg (fun A : F →L[ℝ] E ↦ A v)
    (apply_asymptoticLoopMap ContinuousLinearEquiv.toContinuousLinearMap z))
  rw [ContinuousLinearEquiv.coe_coe, homotopyFrame]
  -- The two sides differ only in the base point named in the type of the tangent space, `E`.
  rfl

/-- At `r = 0`, the frame along the closed-up cylinder is the limit frame of `Φ` at `-∞`. -/
theorem homotopyFrame_zero_left (t : unitInterval) (v : F) :
    Φ.homotopyFrame e (0, t) v = Φ.limitFrameAtBot t v := by
  rw [homotopyFrame_apply, asymptoticLoopMap_zero]

/-- At `r = 1`, the frame along the closed-up cylinder is the limit frame of `Φ` at `+∞`. -/
theorem homotopyFrame_one_left (t : unitInterval) (v : F) :
    Φ.homotopyFrame e (1, t) v = Φ.limitFrameAtTop t v := by
  rw [homotopyFrame_apply, asymptoticLoopMap_one]

/-- In the interior of the square, the frame along the closed-up cylinder is the symplectic
normalization of `Φ` at the height `log (r / (1 - r))`. -/
theorem homotopyFrame_of_mem_Ioo {r : unitInterval} (hr : (r : ℝ) ∈ Ioo 0 1) (t : unitInterval)
    (v : F) :
    Φ.homotopyFrame e (r, t) v = Φ.symplecticNormalization e (Real.log (r / (1 - r)), t) v := by
  rw [homotopyFrame_apply, asymptoticLoopMap_of_mem_Ioo hr, normalizationCLM_apply]

/-- The frame along the closed-up cylinder takes the same values at `t = 1` and at `t = 0`. -/
theorem homotopyFrame_one_right (r : unitInterval) (v : F) :
    Φ.homotopyFrame e (r, 1) v = Φ.homotopyFrame e (r, 0) v := by
  rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc (x := r)
      ⟨unitInterval.nonneg', unitInterval.le_one'⟩ with rfl | rfl | hr
  · have h := Φ.isUnitaryLoopFrame_limitFrameAtBot.apply_add_one 0
    rw [zero_add] at h
    rw [homotopyFrame_zero_left, homotopyFrame_zero_left]
    exact congrArg (fun A : F →L[ℝ] E ↦ A v) h
  · have h := Φ.isUnitaryLoopFrame_limitFrameAtTop.apply_add_one 0
    rw [zero_add] at h
    rw [homotopyFrame_one_left, homotopyFrame_one_left]
    exact congrArg (fun A : F →L[ℝ] E ↦ A v) h
  have h := Φ.symplecticNormalization_add_one e (Real.log (r / (1 - r))) 0
  rw [zero_add] at h
  rw [homotopyFrame_of_mem_Ioo _ _ hr, homotopyFrame_of_mem_Ioo _ _ hr]
  exact congrArg (fun A : F ≃L[ℝ] E ↦ A v) h

/-- **The frame along the closed-up cylinder is a symplectic frame** for `Im ⟪·, ·⟫`: it is
continuous into the tangent bundle, jointly in the point of the square and the vector, and it
carries `Im ⟪·, ·⟫` to `ω` at every point. -/
theorem isSymplecticFrame_homotopyFrame :
    SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F)
      (fun z : unitInterval × unitInterval ↦
        x.cylinderHomotopy i (z.1, ((z.2 : ℝ) : AddCircle (1 : ℝ))))
      (Φ.homotopyFrame e) := by
  have := Φ.finiteDimensional
  have hN := Φ.isSymplecticFrame_symplecticNormalization e
  have hB := Φ.isUnitaryLoopFrame_limitFrameAtBot
  have hT := Φ.isUnitaryLoopFrame_limitFrameAtTop
  have hγ₀ (t : unitInterval) : (x.loop i.castSucc).toLoop t = (x.orbit i.castSucc).2.val t := by
    rw [ContinuousMap.toLoop_apply, mul_one, x.loop_coe]
  have hγ₁ (t : unitInterval) : (x.loop i.succ).toLoop t = (x.orbit i.succ).2.val t := by
    rw [ContinuousMap.toLoop_apply, mul_one, x.loop_coe]
  -- The base point, read through `TauCeti.asymptoticLoopHomotopy`.
  set f₀ := asymptoticLoopHomotopy (x.continuous_cylinderMap i)
    (fun s ↦ (x.cylinderMap_one i s).symm) (x.tendsto_cylinderMap_atBot i)
    (x.tendsto_cylinderMap_atTop i) with hf₀
  have hf₀' (z : unitInterval × unitInterval) :
      f₀ z = asymptoticLoopMap (x.cylinderMap i) (x.loop i.castSucc).toLoop
        (x.loop i.succ).toLoop z := by
    rw [hf₀, asymptoticLoopHomotopy_eq_asymptoticLoopMap]
  refine SmoothTwoForm.IsSymplecticFrame.congr (f := f₀) ⟨?_, fun z v w ↦ ?_⟩
    fun z ↦ (PreTrajectory.cylinderHomotopy_apply_coe _ _ _ _).trans (hf₀' z).symm
  · have hc := continuous_asymptoticLoopHomotopy_asymptoticLoopMap (I := I)
      (φ := Φ.normalizationCLM e)
      (ψ₀ := fun t ↦ Φ.limitFrameAtBot t) (ψ₁ := fun t ↦ Φ.limitFrameAtTop t)
      (x.continuous_cylinderMap i) (fun s ↦ (x.cylinderMap_one i s).symm)
      (x.tendsto_cylinderMap_atBot i) (x.tendsto_cylinderMap_atTop i) hN.continuous
      (fun s ↦ by
        have h := Φ.symplecticNormalization_add_one e s 0
        rw [zero_add] at h
        exact congrArg ContinuousLinearEquiv.toContinuousLinearMap h.symm)
      ((hB.isSymplecticFrame.continuous.comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).congr
        fun q ↦ (congrArg (fun y : E ↦ (⟨_, y⟩ : TangentBundle I M))
          ((hB.isInvertible q.1).toContinuousLinearEquiv_apply q.2)).trans
          (congrArg (fun a : M ↦ (⟨a, Φ.limitFrameAtBot q.1 q.2⟩ : TangentBundle I M))
            (hγ₀ q.1).symm))
      ((hT.isSymplecticFrame.continuous.comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).congr
        fun q ↦ (congrArg (fun y : E ↦ (⟨_, y⟩ : TangentBundle I M))
          ((hT.isInvertible q.1).toContinuousLinearEquiv_apply q.2)).trans
          (congrArg (fun a : M ↦ (⟨a, Φ.limitFrameAtTop q.1 q.2⟩ : TangentBundle I M))
            (hγ₁ q.1).symm))
      (fun v t ↦ by
        rw [hγ₀]
        exact Φ.tendsto_symplecticNormalization e
          tendsto_abs_atBot_atTop
          hB.continuous Φ.tendstoLoopC1_limitFrameAtBot v t)
      (fun v t ↦ by
        rw [hγ₁]
        exact Φ.tendsto_symplecticNormalization e
          tendsto_abs_atTop_atTop
          hT.continuous Φ.tendstoLoopC1_limitFrameAtTop v t)
    exact hc.congr fun q ↦ congrArg (fun y : E ↦ (⟨f₀ q.1, y⟩ : TangentBundle I M))
      (Φ.homotopyFrame_apply e q.1 q.2).symm
  · have key : ω.eval₂ (asymptoticLoopMap (x.cylinderMap i) (x.loop i.castSucc).toLoop
        (x.loop i.succ).toLoop z)
        (asymptoticLoopMap (Φ.normalizationCLM e)
          (fun t ↦ Φ.limitFrameAtBot t) (fun t ↦ Φ.limitFrameAtTop t) z v)
        (asymptoticLoopMap (Φ.normalizationCLM e)
          (fun t ↦ Φ.limitFrameAtBot t) (fun t ↦ Φ.limitFrameAtTop t) z w) =
          imInnerSymplecticForm F v w := by
      obtain ⟨r, t⟩ := z
      rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc (x := r)
          ⟨unitInterval.nonneg', unitInterval.le_one'⟩ with rfl | rfl | hr
      · simp only [asymptoticLoopMap_zero]
        exact (ω.eval₂_congr_basePoint ((asymptoticLoopMap_zero t).trans (hγ₀ t)) _ _).trans
          (hB.eval₂_apply_apply t v w)
      · simp only [asymptoticLoopMap_one]
        exact (ω.eval₂_congr_basePoint ((asymptoticLoopMap_one t).trans (hγ₁ t)) _ _).trans
          (hT.eval₂_apply_apply t v w)
      simp only [asymptoticLoopMap_of_mem_Ioo hr, normalizationCLM_apply]
      exact (ω.eval₂_congr_basePoint (asymptoticLoopMap_of_mem_Ioo hr t) _ _).trans
        (hN.apply_apply _ v w)
    rw [← homotopyFrame_apply, ← homotopyFrame_apply] at key
    exact (ω.eval₂_congr_basePoint (hf₀' z) _ _).trans key

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
