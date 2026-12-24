/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderStructureTerm
import Mathlib.Analysis.Calculus.Deriv.Add
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Trivialization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderChartContinuity
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FlowHamiltonianDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FlowStructureDeriv
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# The cylinder linearization: the frozen structure and Hamiltonian, and their motion

Let `v` be a variation of a thickened Floer trajectory `x`, `i` a cylinder of its domain and `z`
a point of it, and `γ τ = v.u τ (x.domain.cylinderPoint i z)`. The thickened operator
`x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z` on the cylinder uses the structure
`J_τ` and the Hamiltonian `H_τ` of the flow line `v.flowLine τ i`, which move with `τ`. Freezing
them at those of `x.flowLine i` gives the family
`x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z (regular terms at τ)`. At `τ = 0` both
families are the thickened operator of `x`, which vanishes, so their linearizations along `γ`
need no connection. This file splits the linearization of the first into that of the second and
an explicit term:

* `Floer.ThickenedTrajectory.Variation.hasDerivAt_trivializationAt_cylinderOperator_sub`: read
  in the trivialization of the tangent bundle at `γ 0`, the moving family minus the frozen one
  has at `τ = 0` the derivative `Floer.ThickenedTrajectory.Variation.cylinderStructureTerm`, the
  term of the motion of the structure and the Hamiltonian;
* `Floer.ThickenedTrajectory.Variation.sectionLinearization_cylinderOperator_sub`: so the
  linearization (`TauCeti.sectionLinearization` along `γ`, on the unit tangent vector of `ℝ` at
  `0`) of that difference is this term;
* `Floer.ThickenedTrajectory.Variation.cylinderLinearization_eq_sectionLinearization_add`: where
  the frozen family is differentiable at `0` in that trivialization,
  `x.cylinderLinearization w v i z` is its linearization plus this term.

## Proof

Read in the trivialization of the tangent bundle at `γ 0`, the difference is
`(J_τ - J_0)(γ τ) (W τ) - J_0 (γ τ) ((X_{H_τ} - X_{H_0})(γ τ))`, where
`W τ = ∂ₜ(v.u τ) - X_{H_τ}(γ τ) + S_τ (0, 1)` is the vector to which the structure is applied in
the thickened operator. The first factors `J_τ - J_0` and `X_{H_τ} - X_{H_0}`, taken at the moving
point `γ τ`, vanish at `τ = 0`, and their derivatives there are those of `J_τ` and `X_{H_τ}` at
the fixed point `γ 0` (`MDifferentiableAt.hasDerivAt_sub_comp_prodMk`), by their joint smoothness
(`Floer.ThickenedTrajectory.Variation.contMDiffAt_inCoordinates_toEndomorphism_J_flowLine`,
`Floer.ThickenedTrajectory.Variation.contMDiff_hamiltonianVectorField_flowLine`). The vector `W τ`
and the structure `J_0 (γ τ)` are continuous at `τ = 0` in these coordinates
(`Floer.JHSimplex.continuousAt_inCoordinates_toEndomorphism_J` and, in
`Floer.ThickenedTrajectory.Variation`,
`continuousAt_trivializationAt_curveVelocity_sub_hamiltonianVectorField_add_regCylinderTerm`), so
the zero-value product rule
`HasFDerivWithinAt.clm_apply_of_eq_zero` gives the derivative. This is the counterpart on the
cylinders of `Sobolev/SphereStructureSplit.lean`, and the computation of the partial derivative
in the parameter follows the proof of
`SymplecticGeometry.StableMap.sectionDeriv_eq_sectionDeriv_add_smul_mfderiv_comp`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.Manifold Filter Bundle
open scoped Manifold Topology

namespace MDifferentiableAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The derivative in the parameter of a difference of slices.** Let `Φ : ℝ × M → F` be
differentiable at `(t₀, γ t₀)` and the curve `γ` differentiable at `t₀`. If the slice
`τ ↦ Φ (τ, γ t₀)` has derivative `d` at `t₀`, then so does `τ ↦ Φ (τ, γ τ) - Φ (t₀, γ τ)`: the
derivatives in the point of the two terms cancel. -/
theorem hasDerivAt_sub_comp_prodMk {Φ : ℝ × M → F} {γ : ℝ → M} {t₀ : ℝ} {d : F}
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ, F) Φ (t₀, γ t₀))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t₀) (hd : HasDerivAt (fun τ ↦ Φ (τ, γ t₀)) d t₀) :
    HasDerivAt (fun τ ↦ Φ (τ, γ τ) - Φ (t₀, γ τ)) d t₀ := by
  have hΦ₂ : MDifferentiableAt I 𝓘(ℝ, F) (fun q ↦ Φ (t₀, q)) (γ t₀) :=
    hΦ.comp (γ t₀) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  -- The two partial derivatives, as maps `ℝ →L[ℝ] F` rather than into tangent spaces, so that
  -- the operations on them are those of `ℝ →L[ℝ] F`.
  set Dp : ℝ →L[ℝ] F :=
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun a ↦ Φ (a, γ t₀)) t₀).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) id t₀)
  set Dq : ℝ →L[ℝ] F := (mfderiv I 𝓘(ℝ, F) (fun q ↦ Φ (t₀, q)) (γ t₀)).comp (mfderiv 𝓘(ℝ) I γ t₀)
  have h₁ : HasFDerivAt (fun τ ↦ Φ (τ, γ τ)) (Dp + Dq) t₀ := hasMFDerivAt_iff_hasFDerivAt.1
    (hΦ.hasMFDerivAt_comp_prodMk (f := id) mdifferentiableAt_id.hasMFDerivAt hγ.hasMFDerivAt)
  have h₂ : HasFDerivAt (fun τ ↦ Φ (t₀, γ τ)) Dq t₀ :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hΦ₂.hasMFDerivAt.comp t₀ hγ.hasMFDerivAt)
  refine ((h₁.sub h₂).congr_fderiv (add_sub_cancel_right Dp Dq)).hasDerivAt.congr_deriv ?_
  refine (hd.hasFDerivAt.mfderiv_apply _).trans ?_
  rw [mfderiv_id]
  exact one_smul ℝ d

end MDifferentiableAt

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory.Variation

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A} (v : x.Variation)
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The motion of the structure and the Hamiltonian, read in a trivialization.** Let `v` be a
variation of `x`, `i` a cylinder of its domain, `z` a point of it and
`γ τ = v.u τ (x.domain.cylinderPoint i z)`. The fibre coordinate, in the trivialization of the
tangent bundle of `M` at `γ 0`, of the thickened operator
`x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z` minus the operator
`x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z` of the same regular terms, in which
the structure and the Hamiltonian are frozen at those of `x.flowLine i`, has at `τ = 0` the
derivative `v.cylinderStructureTerm w i z`. -/
theorem hasDerivAt_trivializationAt_cylinderOperator_sub (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    HasDerivAt (fun τ ↦ (trivializationAt E (TangentSpace I) (v.u 0 (x.domain.cylinderPoint i z))
        ⟨v.u τ (x.domain.cylinderPoint i z),
          x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z -
            x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z fun α ↦
              x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
                i z⟩).2)
      (v.cylinderStructureTerm w i z : E) 0 := by
  rw [← v.flowLine_zero]
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).mdifferentiableAt (by simp)
  set e := trivializationAt E (TangentSpace I) (γ 0) with he_def
  -- The structure and the Hamiltonian vector field of the flow line at `τ`.
  set Jt : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y :=
    fun τ y ↦ (σ.J ((v.flowLine τ i).curve z.1)).toEndomorphism y
  set Xt : ℝ → ∀ y : M, TangentSpace I y :=
    fun τ y ↦ ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine τ i) z) y
  -- The structure in the tangent coordinates at `γ 0`, jointly in the parameter and the point.
  set ΦJ : ℝ × M → E →L[ℝ] E := fun p ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
    (TangentSpace I) (γ 0) p.2 (γ 0) p.2 (Jt p.1 p.2)
  have hΦJ : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) ΦJ (0, γ 0) :=
    (v.contMDiffAt_inCoordinates_toEndomorphism_J_flowLine i z.1 (γ 0) 0
      (mem_extChartAt_source _)).mdifferentiableAt (by simp)
  have hK : HasDerivAt (fun τ ↦ ΦJ (τ, γ τ) - ΦJ (0, γ τ))
      (σ.flowStructureDeriv z.1 (γ 0) (x.flowLine i 0) (deriv v.c 0 i)) 0 := by
    refine hΦJ.hasDerivAt_sub_comp_prodMk hγ ?_
    simp only [ΦJ, inCoordinates_tangentSpace_self]
    exact v.hasDerivAt_toEndomorphism_J_flowLine i z.1 (γ 0)
  -- The Hamiltonian vector field in the trivialization at `γ 0`, jointly.
  set ΦX : ℝ × M → E := fun p ↦ (e ⟨p.2, Xt p.1 p.2⟩).2
  have hΦX : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ, E) ΦX (0, γ 0) :=
    ((contMDiffAt_totalSpace_iff.1 ((v.contMDiff_hamiltonianVectorField_flowLine i z.1 z.2)
      (0, γ 0))).2).mdifferentiableAt (by simp)
  have hY : HasDerivAt (fun τ ↦ ΦX (τ, γ τ) - ΦX (0, γ τ))
      (σ.flowHamiltonianVectorFieldDeriv z.1 z.2 (γ 0) (x.flowLine i 0) (deriv v.c 0 i)) 0 := by
    refine hΦX.hasDerivAt_sub_comp_prodMk hγ ?_
    simp only [ΦX, e, TangentBundle.trivializationAt_apply_self_snd]
    exact v.hasDerivAt_hamiltonianVectorField_flowLine i z.1 z.2 (γ 0)
  -- The vector to which the structure is applied, and the sum of the regular terms.
  set S : ∀ τ, (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (γ τ) := fun τ ↦
    ∑ α, x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z
  set W : ∀ τ, TangentSpace I (γ τ) := fun τ ↦
    curveVelocity I (fun t ↦ v.u τ (x.domain.cylinderPoint i (z.1, t))) z.2 - Xt τ (γ τ) +
      S τ (0, 1)
  -- The difference of the two families.
  have hdiff (τ : ℝ) : x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z -
      x.domain.cylinderOperatorOfTerms σ (v.u τ) (v.flowLine 0) i z (fun α ↦
        x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z) =
      (Jt τ (γ τ) - Jt 0 (γ τ)) (W τ) - Jt 0 (γ τ) (Xt τ (γ τ) - Xt 0 (γ τ)) := by
    simp only [cylinderOperator_def, TrajectoryDomain.cylinderOperatorOfTerms_def,
      SmoothTwoForm.floerOperator_def, W, S, Jt, Xt, γ, sub_apply,
      map_sub,
      map_add]
    abel
  have he : γ 0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ 0)
  have hbase : ∀ᶠ τ in 𝓝 (0 : ℝ), γ τ ∈ e.baseSet :=
    hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  -- The readings in the trivialization at `γ 0`.
  set Wc : ℝ → E := fun τ ↦ (e ⟨γ τ, W τ⟩).2
  have hW : ContinuousAt Wc 0 :=
    v.continuousAt_trivializationAt_curveVelocity_sub_hamiltonianVectorField_add_regCylinderTerm
      w i z
  set J0c : ℝ → E →L[ℝ] E := fun τ ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
    (TangentSpace I) (γ 0) (γ τ) (γ 0) (γ τ) (Jt 0 (γ τ))
  have hJ0 : ContinuousAt J0c 0 :=
    σ.continuousAt_inCoordinates_toEndomorphism_J (c := fun _ ↦ (v.flowLine 0 i).curve z.1)
      (γ := γ) continuousAt_const hγ.continuousAt
  set Kc : ℝ → E →L[ℝ] E := fun τ ↦ ΦJ (τ, γ τ) - ΦJ (0, γ τ)
  set Yc : ℝ → E := fun τ ↦ ΦX (τ, γ τ) - ΦX (0, γ τ)
  -- The difference of the two families, read in the trivialization at `γ 0`.
  have hread : (fun τ ↦ (e ⟨γ τ, x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z -
      x.domain.cylinderOperatorOfTerms σ (v.u τ) (v.flowLine 0) i z (fun α ↦
        x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z)⟩).2)
      =ᶠ[𝓝 0] fun τ ↦ Kc τ (Wc τ) - J0c τ (Yc τ) := by
    filter_upwards [ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt
        (F₁ := E) (F₂ := E) hγ.continuousAt hγ.continuousAt (fun τ ↦ Jt τ (γ τ)) W,
      ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt
        (F₁ := E) (F₂ := E) hγ.continuousAt hγ.continuousAt (fun τ ↦ Jt 0 (γ τ)) W,
      ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt
        (F₁ := E) (F₂ := E) hγ.continuousAt hγ.continuousAt (fun τ ↦ Jt 0 (γ τ))
        (fun τ ↦ Xt τ (γ τ) - Xt 0 (γ τ)), hbase] with τ h₁ h₂ h₃ hτ
    rw [← he_def] at h₁ h₂ h₃
    simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hτ] at h₁ h₂ h₃ ⊢
    rw [hdiff τ, sub_apply, map_sub, map_sub, ← h₁, ← h₂, ← h₃, map_sub]
    simp only [Kc, Yc, ΦJ, ΦX, Wc, J0c, sub_apply, ← e.continuousLinearMapAt_apply_of_mem ℝ hτ]
  -- The zero-value product rule for each of the two products.
  have hP₁ : HasDerivAt (fun τ ↦ Kc τ (Wc τ))
      (σ.flowStructureDeriv z.1 (γ 0) (x.flowLine i 0) (deriv v.c 0 i) (Wc 0)) 0 := by
    have hc : ContinuousAt (fun τ ↦ ContinuousLinearMap.apply ℝ E (Wc τ)) 0 :=
      (ContinuousLinearMap.apply ℝ E).continuous.continuousAt.comp hW
    have h := hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.clm_apply_of_eq_zero (s := univ)
      hc.continuousWithinAt hK.hasFDerivAt.hasFDerivWithinAt (sub_self _))
    exact h.hasDerivAt.congr_deriv (by simp)
  have hP₂ : HasDerivAt (fun τ ↦ J0c τ (Yc τ))
      (J0c 0 (σ.flowHamiltonianVectorFieldDeriv z.1 z.2 (γ 0) (x.flowLine i 0) (deriv v.c 0 i)))
      0 := by
    have h := hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.clm_apply_of_eq_zero (s := univ)
      hJ0.continuousWithinAt hY.hasFDerivAt.hasFDerivWithinAt (sub_self _))
    exact h.hasDerivAt.congr_deriv (by simp)
  have hR := (hP₁.sub hP₂).congr_of_eventuallyEq hread
  refine hR.congr_deriv ?_
  -- At `τ = 0`, the readings at `γ 0` are the vector and the structure themselves.
  have hWc : Wc 0 = W 0 := TangentBundle.trivializationAt_apply_self_snd (γ 0) (W 0)
  have hJc : J0c 0 = Jt 0 (γ 0) := inCoordinates_tangentSpace_self (γ 0) (γ 0) (Jt 0 (γ 0))
  rw [hWc, hJc, cylinderStructureTerm_def]
  simp only [W, S, Jt, Xt, γ, v.e_zero, v.flowLine_zero]
  -- The value of `v.u 0` is `x.u`; it also occurs in the types of the tangent spaces, so it is
  -- generalized before the substitution.
  have h0 : v.u 0 = x.u := v.u_zero
  generalize v.u 0 = u₀ at h0 ⊢
  subst h0
  -- The two sides differ only in the type ascriptions of their tangent spaces, both `E`.
  rfl

/-- **The motion of the structure and the Hamiltonian in the cylinder linearization.** Let `v` be
a variation of `x`, `i` a cylinder of its domain, `z` a point of it and
`γ τ = v.u τ (x.domain.cylinderPoint i z)`. The family
`τ ↦ x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z`, whose linearization along `γ` is
`x.cylinderLinearization w v i z`, minus the family
`τ ↦ x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z` of the same regular terms, in
which the structure and the Hamiltonian are frozen at those of `x.flowLine i`, vanishes at
`τ = 0`. Its linearization along `γ` (`TauCeti.sectionLinearization`, on the unit tangent vector
of `ℝ` at `0`) is `v.cylinderStructureTerm w i z`. -/
theorem sectionLinearization_cylinderOperator_sub (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    sectionLinearization 𝓘(ℝ) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
        (fun τ ↦ x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z -
          x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z fun α ↦
            x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z)
        0 (1 : ℝ) =
      v.cylinderStructureTerm w i z := by
  have hγ : ContinuousAt (fun τ ↦ v.u τ (x.domain.cylinderPoint i z)) 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).continuous.continuousAt
  set e := trivializationAt E (TangentSpace I) (v.u 0 (x.domain.cylinderPoint i z))
  have he : v.u 0 (x.domain.cylinderPoint i z) ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' _
  have hd := v.hasDerivAt_trivializationAt_cylinderOperator_sub w i z
  -- At `τ = 0` both families are the thickened operator of `x`.
  have hzero : x.cylinderOperator w (v.u 0) (v.e 0) (v.flowLine 0) i z -
      x.domain.cylinderOperatorOfTerms σ (v.u 0) x.flowLine i z (fun α ↦
        x.regCylinderTerm w α (v.e 0 α) (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) i z) =
        0 := by
    rw [← v.flowLine_zero, cylinderOperator_def, sub_self]
  have hL := snd_trivialization_sectionLinearization_apply hγ he
    hd.differentiableAt.mdifferentiableAt hzero (1 : ℝ)
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv, ← e.continuousLinearMapAt_apply_of_mem ℝ he,
    Manifold.continuousLinearMapAt_trivializationAt_self] at hL
  rw [hL]
  -- The derivative of a function of `ℝ` on `1` is its derivative as a vector; the tangent spaces
  -- hide this from `simp`.
  exact (ContinuousLinearMap.toSpanSingleton_apply ℝ (_ : E) 1).trans (one_smul ℝ _)

/-- **The cylinder linearization is the frozen-structure derivative plus the motion of the
structure and the Hamiltonian.** Let `v` be a variation of `x`, `i` a cylinder of its domain, `z` a
point of it and `γ τ = v.u τ (x.domain.cylinderPoint i z)`. If the family
`τ ↦ x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z` of the regular terms of `v.e τ`,
`v.u τ` and `v.flowLine τ`, whose structure and Hamiltonian are those of `x.flowLine i`, is
differentiable at `0` in the trivialization of the tangent bundle at `γ 0`, then
`x.cylinderLinearization w v i z` is its linearization along `γ`
(`TauCeti.sectionLinearization`, on the unit tangent vector of `ℝ` at `0`) plus
`v.cylinderStructureTerm w i z`. Both families vanish at `τ = 0`, so both linearizations are
intrinsic. -/
theorem cylinderLinearization_eq_sectionLinearization_add (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ)
    (hd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun τ ↦ (trivializationAt E (TangentSpace I)
      (v.u 0 (x.domain.cylinderPoint i z)) ⟨v.u τ (x.domain.cylinderPoint i z),
        x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z fun α ↦
          x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
            i z⟩).2) 0) :
    x.cylinderLinearization w v i z =
      -- The linearization is typed on the tangent space at the point of `v.u 0`, the term on that
      -- at the point of `x.u`; both are `E`, and the type of the sum is given.
      HAdd.hAdd (α := TangentSpace I (x.u (x.domain.cylinderPoint i z)))
        (β := TangentSpace I (x.u (x.domain.cylinderPoint i z)))
        (sectionLinearization 𝓘(ℝ) (F := E) (E := fun y : M ↦ TangentSpace I y)
          (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
          (fun τ ↦ x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z fun α ↦
            x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z)
          0 (1 : ℝ))
        (v.cylinderStructureTerm w i z) := by
  have hγ : ContinuousAt (fun τ ↦ v.u τ (x.domain.cylinderPoint i z)) 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).continuous.continuousAt
  have hsub := (v.hasDerivAt_trivializationAt_cylinderOperator_sub w i z).differentiableAt
  rw [cylinderLinearization_def, ← v.sectionLinearization_cylinderOperator_sub w i z]
  -- The moving family is the frozen one plus the difference.
  have hsplit : (fun τ ↦ x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z) = fun τ ↦
      x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z (fun α ↦
          x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z) +
        (x.cylinderOperator w (v.u τ) (v.e τ) (v.flowLine τ) i z -
          x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z fun α ↦
            x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z) :=
    funext fun τ ↦ (add_sub_cancel _ _).symm
  rw [hsplit, sectionLinearization_add hγ hd hsub.mdifferentiableAt]
  exact add_apply _ _ _
end ThickenedTrajectory.Variation

end Floer

end SymplecticGeometry

end
