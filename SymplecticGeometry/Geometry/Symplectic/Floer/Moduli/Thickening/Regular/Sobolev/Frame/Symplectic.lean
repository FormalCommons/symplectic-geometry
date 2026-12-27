/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.TameSymplecticNormalization

/-!
# The symplectic normalization of a frame along a cylinder

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
`x`, and `e` an orthonormal basis of `F`. At each point `z = (s, t)` the frame is complex linear
for the structure `σ.J ((x.flowLine i).curve s)` of the flow line, which `ω` tames (`σ.tames`),
but it carries `Im ⟪·, ·⟫` to `ω` only near the ends. This file defines its symplectic
normalization `Φ.symplecticNormalization e`: at each point, the normalization
`TauCeti.SmoothTwoForm.Tames.symplecticNormalizationAt` of `Φ z` for that tame structure.

It is a symplectic frame along the whole cylinder map for `Im ⟪·, ·⟫`, continuous into the tangent
bundle (`TauCeti.SmoothTwoForm.isSymplecticFrame_symplecticNormalizationAt`, fed with the joint
smoothness `CylinderFrame.contMDiff_totalSpace_mk_toEquiv_apply` of `Φ` in the point and the
vector), it has period one in `t` since `Φ` has and the
structure depends on `s` only, and it is `Φ` itself wherever `Φ` already carries `Im ⟪·, ·⟫` to
`ω` (`TauCeti.SmoothTwoForm.Tames.symplecticNormalizationAt_eq_self`), in particular on
`R ≤ |s|` for every `R` large enough (`CylinderFrame.eventually_isSymplecticFrame`).

## Main definitions and results

* `Floer.ThickenedTrajectory.CylinderFrame.symplecticNormalization`: the symplectic
  normalization of a frame along the cylinder.
* `CylinderFrame.isSymplecticFrame_symplecticNormalization`: it is a symplectic frame along the
  cylinder map.
* `CylinderFrame.symplecticNormalization_add_one`: it has period one in `t`.
* `CylinderFrame.symplecticNormalization_eq_toEquiv`: it is the frame at the points where the
  frame is symplectic; `CylinderFrame.eventually_symplecticNormalization_eq_toEquiv`: so it is
  the frame on `R ≤ |s|` for every `R` large enough.
* `CylinderFrame.tendsto_symplecticNormalization`: it converges on each vector wherever the frame
  converges in `C¹` along a filter on which `|s|` tends to infinity.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5: forms that tame a complex structure.
-/

public noncomputable section

open TauCeti Filter Topology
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

/-- **The symplectic normalization of a frame along a cylinder.** Its value at `z = (s, t)` is the
symplectic normalization `Tames.symplecticNormalizationAt`, for the orthonormal basis `e`, of
`Φ z`, for the structure `σ.J ((x.flowLine i).curve s)` of the flow line, which `ω` tames, at the
point `x.cylinderMap i z`. -/
def symplecticNormalization (z : ℝ × ℝ) : F ≃L[ℝ] TangentSpace I (x.cylinderMap i z) :=
  haveI := Module.Finite.of_basis e.toBasis
  (σ.tames ((x.flowLine i).curve z.1)).symplecticNormalizationAt e (x.cylinderMap i z)
    (Φ.toEquiv z) (Φ.toEquiv_apply_I_smul z)

/-- The value of the symplectic normalization of a frame at a point. -/
theorem symplecticNormalization_def (z : ℝ × ℝ) :
    haveI := Module.Finite.of_basis e.toBasis
    Φ.symplecticNormalization e z =
      (σ.tames ((x.flowLine i).curve z.1)).symplecticNormalizationAt e (x.cylinderMap i z)
        (Φ.toEquiv z) (Φ.toEquiv_apply_I_smul z) :=
  (rfl)

/-- **The symplectic normalization of a frame is a symplectic frame** along the whole cylinder
map, for the symplectic form `Im ⟪·, ·⟫` of `F`: it is continuous into the tangent bundle, jointly
in the point and the vector, and carries `Im ⟪·, ·⟫` to `ω` at every point. -/
theorem isSymplecticFrame_symplecticNormalization :
    SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F) (x.cylinderMap i)
      (Φ.symplecticNormalization e) := by
  have := Module.Finite.of_basis e.toBasis
  exact SmoothTwoForm.isSymplecticFrame_symplecticNormalizationAt σ.tames e
    (q := fun z ↦ (x.flowLine i).curve z.1) (Φ := Φ.toEquiv) Φ.toEquiv_apply_I_smul
    Φ.contMDiff_totalSpace_mk_toEquiv_apply.continuous

/-- The symplectic normalization of a frame has period one in `t`. -/
theorem symplecticNormalization_add_one (s t : ℝ) :
    Φ.symplecticNormalization e (s, t + 1) = Φ.symplecticNormalization e (s, t) := by
  simp only [symplecticNormalization_def]
  congr 1
  · exact x.cylinderMap_add_one i s t
  · exact Φ.toEquiv_add_one s t
  · exact proof_irrel_heq _ _

/-- **The symplectic normalization of a frame is the frame where the frame is symplectic**: at a
point `z` where `Φ.toEquiv z` carries `Im ⟪·, ·⟫` to `ω`, the normalization at `z` is
`Φ.toEquiv z`. -/
theorem symplecticNormalization_eq_toEquiv {z : ℝ × ℝ}
    (hz : ∀ v w, ω.eval₂ (x.cylinderMap i z) (Φ.toEquiv z v) (Φ.toEquiv z w) =
      imInnerSymplecticForm F v w) :
    Φ.symplecticNormalization e z = Φ.toEquiv z := by
  have := Module.Finite.of_basis e.toBasis
  rw [symplecticNormalization_def]
  exact SmoothTwoForm.Tames.symplecticNormalizationAt_eq_self _ e _ hz

/-- **The symplectic normalization of a frame is the frame near the ends**: for every `R` large
enough, it is the frame at every point with `R ≤ |s|`. -/
theorem eventually_symplecticNormalization_eq_toEquiv :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, R ≤ |z.1| → Φ.symplecticNormalization e z = Φ.toEquiv z := by
  filter_upwards [Φ.eventually_isSymplecticFrame] with R hR z hz
  exact Φ.symplecticNormalization_eq_toEquiv e (hR.apply_apply ⟨z, hz⟩)

/-- **The symplectic normalization of a frame converges where the frame converges in `C¹`**: on
each vector, it converges in the tangent bundle, jointly with the angular coordinate, to every
continuous family to which `Φ` converges in `C¹` along a filter on which `|s|` tends to
infinity. -/
theorem tendsto_symplecticNormalization {l : Filter ℝ} (hl : Tendsto (fun s ↦ |s|) l atTop)
    {γ : ℝ → M} {ψ : ℝ → F →L[ℝ] E}
    (hψ : ∀ v, Continuous fun t ↦ (⟨γ t, ψ t v⟩ : TangentBundle I M))
    (h : ∀ v : F, TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z v⟩ : TangentBundle I M))
      (fun t ↦ ⟨γ t, ψ t v⟩) l) (v : F) (t : ℝ) :
    Tendsto (fun z ↦ (⟨x.cylinderMap i z, Φ.symplecticNormalization e z v⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t) (𝓝 ⟨γ t, ψ t v⟩) := by
  obtain ⟨R₀, hR₀⟩ := (Φ.eventually_symplecticNormalization_eq_toEquiv e).exists
  refine ((h v).tendsto (hψ v).continuousAt).congr' ?_
  filter_upwards [prod_mem_prod (hl.eventually_ge_atTop R₀) univ_mem] with z hz
  rw [hR₀ z hz.1]
  exact congrArg (fun y : E ↦ (⟨x.cylinderMap i z, y⟩ : TangentBundle I M))
    (Φ.toEquiv_apply z v).symm

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
