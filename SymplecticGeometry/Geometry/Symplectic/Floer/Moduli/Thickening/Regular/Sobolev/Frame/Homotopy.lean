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

Let `x` be a thickened Floer trajectory and `i` one of its cylinders. Its map, read on the square
through `TauCeti.asymptoticLoopHomotopy` and closed up at `r = 0` and `r = 1` by the periodic
orbits of its two ends, is a free homotopy of loops; read on the circle `AddCircle 1`, it is the
homotopy `x.cylinderHomotopy i` from the loop `x.loop i.castSucc` to the loop `x.loop i.succ`.
Its class is the class `x.cylinderClass i` of the cylinder, by definition
(`PreTrajectory.mk_cylinderHomotopy`).

A frame `Φ : x.CylinderFrame i F`, normalized to a symplectic frame by
`CylinderFrame.symplecticNormalization` and closed up by its limit frames at the two ends, gives a
frame `Φ.homotopyFrame e` along this homotopy on the square, of the form that
`SymplecticGeometry.Floer.LoopCappedOrbit.grading_sub_grading_of_homotopy` takes: it is a
symplectic frame for `Im ⟪·, ·⟫` (`CylinderFrame.isSymplecticFrame_homotopyFrame`), in
particular continuous into the tangent bundle, it takes the same values at `t = 0` and `t = 1`
(`CylinderFrame.homotopyFrame_one_right`), and it is the limit frame `Φ.limitFrameAtBot t` at
`(0, t)` and `Φ.limitFrameAtTop t` at `(1, t)`.

The continuity at the two closed ends is
`SymplecticGeometry.continuous_asymptoticLoopHomotopy_asymptoticLoopMap`: near the ends the
normalization is `Φ` itself (`CylinderFrame.eventually_symplecticNormalization_eq_toEquiv`), and
`Φ` converges there to its limit frames (`CylinderFrame.tendstoLoopC1_limitFrameAtBot`,
`CylinderFrame.tendstoLoopC1_limitFrameAtTop`).

## Main definitions and results

* `Floer.PreTrajectory.cylinderHomotopy`: the free homotopy of loops traced by a cylinder, closed
  up by its orbits; `PreTrajectory.mk_cylinderHomotopy`: its class is the class of the cylinder.
* `Floer.ThickenedTrajectory.CylinderFrame.homotopyFrame`: the symplectic frame along it built from
  a frame along the cylinder.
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

namespace PreTrajectory

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (x : PreTrajectory σ γx γy β) (i : Fin (x.domain.length + 1))

/-- **The free homotopy of loops traced by a cylinder, closed up by its orbits**: Tau Ceti's
`TauCeti.asymptoticLoopHomotopy` of the map of the cylinder `i`, which runs through the loop of
the cylinder at the height `log (r / (1 - r))` at the time `r ∈ (0, 1)`, read as a homotopy of
maps from the circle `AddCircle 1`, from the loop `x.loop i.castSucc` to the loop
`x.loop i.succ`. -/
def cylinderHomotopy : ContinuousMap.Homotopy (x.loop i.castSucc) (x.loop i.succ) :=
  ((asymptoticLoopHomotopy (x.continuous_cylinderMap i) (fun s ↦ (x.cylinderMap_one i s).symm)
    (x.tendsto_cylinderMap_atBot i) (x.tendsto_cylinderMap_atTop i)).toAddCircleHomotopy 1).cast
    (x.loop i.castSucc).toAddCircle_toLoop (x.loop i.succ).toAddCircle_toLoop

theorem cylinderHomotopy_def :
    x.cylinderHomotopy i =
      ((asymptoticLoopHomotopy (x.continuous_cylinderMap i)
        (fun s ↦ (x.cylinderMap_one i s).symm) (x.tendsto_cylinderMap_atBot i)
        (x.tendsto_cylinderMap_atTop i)).toAddCircleHomotopy 1).cast
        (x.loop i.castSucc).toAddCircle_toLoop (x.loop i.succ).toAddCircle_toLoop :=
  (rfl)

/-- **The class of the closed-up cylinder is the class of the cylinder.** -/
@[simp]
theorem mk_cylinderHomotopy : CylinderClass.mk (x.cylinderHomotopy i) = x.cylinderClass i := by
  rw [cylinderHomotopy_def, cylinderClass_def, CylinderClass.ofAsymptotic_def]

/-- At the time `r` and the point `t ∈ [0, 1]` of the circle, the closed-up cylinder is the orbit
of the negative end at `t` for `r = 0`, that of the positive end for `r = 1`, and the map of the
cylinder at `(log (r / (1 - r)), t)` otherwise (`SymplecticGeometry.asymptoticLoopMap`). -/
theorem cylinderHomotopy_apply_coe (r t : unitInterval) :
    x.cylinderHomotopy i (r, ((t : ℝ) : AddCircle (1 : ℝ))) =
      asymptoticLoopMap (x.cylinderMap i) (x.loop i.castSucc).toLoop (x.loop i.succ).toLoop
        (r, t) := by
  rw [cylinderHomotopy_def, ContinuousMap.Homotopy.cast_apply, ← mul_one (t : ℝ),
    ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_mul,
    asymptoticLoopHomotopy_eq_asymptoticLoopMap]

end PreTrajectory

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
cylinder: at the point `(r, t)` of the square, the limit frame `Φ.limitFrameAtBot t` for
`r = 0`, the limit frame `Φ.limitFrameAtTop t` for `r = 1`, and the symplectic normalization
`Φ.symplecticNormalization e` at `(log (r / (1 - r)), t)` otherwise, a linear isomorphism from
`F` to the tangent space at the point `x.cylinderHomotopy i (r, t)`. -/
def homotopyFrame (z : unitInterval × unitInterval) :
    F ≃L[ℝ] TangentSpace I (x.cylinderHomotopy i (z.1, ((z.2 : ℝ) : AddCircle (1 : ℝ)))) :=
  if (z.1 : ℝ) = 0 then Φ.limitEquivAtBot z.2 else if (z.1 : ℝ) = 1 then Φ.limitEquivAtTop z.2
    else Φ.symplecticNormalization e (Real.log (z.1 / (1 - z.1)), z.2)

/-- At `r = 0`, the frame along the closed-up cylinder is the limit frame of `Φ` at `-∞`. -/
theorem homotopyFrame_zero_left (t : unitInterval) (v : F) :
    Φ.homotopyFrame e (0, t) v = Φ.limitFrameAtBot t v := by
  simp only [homotopyFrame, Set.Icc.coe_zero, ↓reduceIte]
  exact Φ.limitEquivAtBot_apply t v

/-- At `r = 1`, the frame along the closed-up cylinder is the limit frame of `Φ` at `+∞`. -/
theorem homotopyFrame_one_left (t : unitInterval) (v : F) :
    Φ.homotopyFrame e (1, t) v = Φ.limitFrameAtTop t v := by
  simp only [homotopyFrame, Set.Icc.coe_one, one_ne_zero, ↓reduceIte]
  exact Φ.limitEquivAtTop_apply t v

/-- In the interior of the square, the frame along the closed-up cylinder is the symplectic
normalization of `Φ` at the height `log (r / (1 - r))`. -/
theorem homotopyFrame_of_mem_Ioo {r : unitInterval} (hr : (r : ℝ) ∈ Ioo 0 1) (t : unitInterval)
    (v : F) :
    Φ.homotopyFrame e (r, t) v = Φ.symplecticNormalization e (Real.log (r / (1 - r)), t) v := by
  simp only [homotopyFrame, hr.1.ne', hr.2.ne, ↓reduceIte]
  -- The two sides differ only in the base point named in the type of the tangent space, `E`.
  rfl

/-- The frame along the closed-up cylinder takes the same values at `t = 1` and at `t = 0`. -/
theorem homotopyFrame_one_right (r : unitInterval) (v : F) :
    Φ.homotopyFrame e (r, 1) v = Φ.homotopyFrame e (r, 0) v := by
  by_cases h₀ : (r : ℝ) = 0
  · obtain rfl : r = 0 := Subtype.ext h₀
    have h := Φ.isUnitaryLoopFrame_limitFrameAtBot.apply_add_one 0
    rw [zero_add] at h
    rw [homotopyFrame_zero_left, homotopyFrame_zero_left]
    exact congrArg (fun A : F →L[ℝ] E ↦ A v) h
  by_cases h₁ : (r : ℝ) = 1
  · obtain rfl : r = 1 := Subtype.ext h₁
    have h := Φ.isUnitaryLoopFrame_limitFrameAtTop.apply_add_one 0
    rw [zero_add] at h
    rw [homotopyFrame_one_left, homotopyFrame_one_left]
    exact congrArg (fun A : F →L[ℝ] E ↦ A v) h
  have hr : (r : ℝ) ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne r.property.1 (Ne.symm h₀), lt_of_le_of_ne r.property.2 h₁⟩
  have h := Φ.symplecticNormalization_add_one e (Real.log (r / (1 - r))) 0
  rw [zero_add] at h
  rw [homotopyFrame_of_mem_Ioo _ _ hr, homotopyFrame_of_mem_Ioo _ _ hr]
  exact congrArg (fun A : F ≃L[ℝ] E ↦ A v) h

/-- On each vector, the symplectic normalization of `Φ` converges in the tangent bundle, jointly
with the angular coordinate, to every continuous family to which `Φ` converges in `C¹` along a
filter on which `|s|` tends to infinity. -/
private theorem tendsto_symplecticNormalization {l : Filter ℝ} (hl : ∀ R, ∀ᶠ s in l, R ≤ |s|)
    {γ : ℝ → M} {ψ : ℝ → F →L[ℝ] E}
    (hψ : ∀ v, Continuous fun t ↦ (⟨γ t, ψ t v⟩ : TangentBundle I M))
    (h : ∀ v : F, TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z v⟩ : TangentBundle I M))
      (fun t ↦ ⟨γ t, ψ t v⟩) l) (v : F) (t : ℝ) :
    Tendsto (fun z ↦ (⟨x.cylinderMap i z, Φ.symplecticNormalization e z v⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t) (𝓝 ⟨γ t, ψ t v⟩) := by
  obtain ⟨R₀, hR₀⟩ := (Φ.eventually_symplecticNormalization_eq_toEquiv e).exists
  refine ((h v).tendsto (hψ v).continuousAt).congr' ?_
  filter_upwards [prod_mem_prod (hl R₀) univ_mem] with z hz
  rw [hR₀ z hz.1]
  exact congrArg (fun y : E ↦ (⟨x.cylinderMap i z, y⟩ : TangentBundle I M))
    (Φ.toEquiv_apply z v).symm

/-- The symplectic normalization of `Φ`, as a family of linear maps into the model space. -/
private def normalizationCLM (z : ℝ × ℝ) : F →L[ℝ] E :=
  (Φ.symplecticNormalization e z).toContinuousLinearMap

private theorem normalizationCLM_apply (z : ℝ × ℝ) (v : F) :
    Φ.normalizationCLM e z v = Φ.symplecticNormalization e z v :=
  rfl

/-- The frame along the closed-up cylinder is `SymplecticGeometry.asymptoticLoopMap` of the
symplectic normalization of `Φ` and of its limit frames, on each vector. -/
private theorem asymptoticLoopMap_apply_eq_homotopyFrame (z : unitInterval × unitInterval)
    (v : F) :
    asymptoticLoopMap (Φ.normalizationCLM e)
      (fun t ↦ Φ.limitFrameAtBot t) (fun t ↦ Φ.limitFrameAtTop t) z v =
      Φ.homotopyFrame e z v := by
  obtain ⟨r, t⟩ := z
  by_cases h₀ : (r : ℝ) = 0
  · obtain rfl : r = 0 := Subtype.ext h₀
    rw [asymptoticLoopMap_zero, homotopyFrame_zero_left]
  by_cases h₁ : (r : ℝ) = 1
  · obtain rfl : r = 1 := Subtype.ext h₁
    rw [asymptoticLoopMap_one, homotopyFrame_one_left]
  have hr : (r : ℝ) ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne r.property.1 (Ne.symm h₀), lt_of_le_of_ne r.property.2 h₁⟩
  rw [asymptoticLoopMap_of_mem_Ioo hr, homotopyFrame_of_mem_Ioo _ _ hr]
  exact Φ.normalizationCLM_apply e _ v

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
          (fun R ↦ (eventually_le_atBot (-|R|)).mono fun s hs ↦
            (le_abs_self R).trans ((le_neg.mp hs).trans (neg_le_abs s)))
          hB.continuous Φ.tendstoLoopC1_limitFrameAtBot v t)
      (fun v t ↦ by
        rw [hγ₁]
        exact Φ.tendsto_symplecticNormalization e
          (fun R ↦ (eventually_ge_atTop |R|).mono fun s hs ↦
            (le_abs_self R).trans (hs.trans (le_abs_self s)))
          hT.continuous Φ.tendstoLoopC1_limitFrameAtTop v t)
    exact hc.congr fun q ↦ congrArg (fun y : E ↦ (⟨f₀ q.1, y⟩ : TangentBundle I M))
      (Φ.asymptoticLoopMap_apply_eq_homotopyFrame e q.1 q.2)
  · have key : ω.eval₂ (asymptoticLoopMap (x.cylinderMap i) (x.loop i.castSucc).toLoop
        (x.loop i.succ).toLoop z)
        (asymptoticLoopMap (Φ.normalizationCLM e) (fun t ↦ Φ.limitFrameAtBot t)
          (fun t ↦ Φ.limitFrameAtTop t) z v)
        (asymptoticLoopMap (Φ.normalizationCLM e) (fun t ↦ Φ.limitFrameAtBot t)
          (fun t ↦ Φ.limitFrameAtTop t) z w) = imInnerSymplecticForm F v w := by
      obtain ⟨r, t⟩ := z
      by_cases h₀ : (r : ℝ) = 0
      · obtain rfl : r = 0 := Subtype.ext h₀
        simp only [asymptoticLoopMap_zero]
        exact (ω.eval₂_congr_basePoint ((asymptoticLoopMap_zero t).trans (hγ₀ t)) _ _).trans
          (hB.eval₂_apply_apply t v w)
      by_cases h₁ : (r : ℝ) = 1
      · obtain rfl : r = 1 := Subtype.ext h₁
        simp only [asymptoticLoopMap_one]
        exact (ω.eval₂_congr_basePoint ((asymptoticLoopMap_one t).trans (hγ₁ t)) _ _).trans
          (hT.eval₂_apply_apply t v w)
      have hr : (r : ℝ) ∈ Ioo 0 1 :=
        ⟨lt_of_le_of_ne r.property.1 (Ne.symm h₀), lt_of_le_of_ne r.property.2 h₁⟩
      simp only [asymptoticLoopMap_of_mem_Ioo hr, normalizationCLM_apply]
      exact (ω.eval₂_congr_basePoint (asymptoticLoopMap_of_mem_Ioo hr t) _ _).trans
        (hN.apply_apply _ v w)
    rw [asymptoticLoopMap_apply_eq_homotopyFrame, asymptoticLoopMap_apply_eq_homotopyFrame] at key
    exact (ω.eval₂_congr_basePoint (hf₀' z) _ _).trans key

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
