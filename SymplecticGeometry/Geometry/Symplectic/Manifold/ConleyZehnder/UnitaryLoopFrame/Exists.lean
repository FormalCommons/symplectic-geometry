/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Basic
public import SymplecticGeometry.Geometry.Symplectic.Darboux.Loop
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.Flow.LinearizedFlowAlong
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.PeriodicOrbitFrame
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Symplectic.Floer.Sobolev.UnitaryFrame
import TauCeti.Geometry.Symplectic.SymplecticTransport

/-!
# Loops of unitary frames along periodic Hamiltonian orbits

Let `ω` be a closed two-form on a manifold `M`, compatible with an almost complex structure `J`,
and `γ` a one-periodic solution of a one-periodic family of smooth Hamiltonian vector fields of
`ω`. This file shows that a loop of unitary frames along `γ`
(`SymplecticGeometry.IsUnitaryLoopFrame`) exists, from any complex inner product space `F` of the
right real dimension. The orbit need not be nondegenerate.

The construction has three steps.

1. `TauCeti.SmoothTwoForm.exists_contDiff_symplecticFrame_linearizedFlowAlong_add_one` gives a
   smooth family `Ψ t : F → T_(γ 0) M` such that, with `Φ t = dφ_{0,t}(γ 0)` the linearized
   flow, the frames `φ t = Φ t ∘ Ψ t` along `γ` are symplectic and of period one.
2. These frames are smooth into the tangent bundle
   (`TauCeti.contMDiff_totalSpaceMk_linearizedFlowAlong_prod`).
3. The structures `K t = φ t⁻¹ ∘ J (γ t) ∘ φ t` on `F`, transported from `J (γ t)` along `φ t⁻¹`
   (`TauCeti.AlmostComplexStructure.transport`), are compatible with `Im ⟪·, ·⟫`
   (`TauCeti.SymplecticForm.Compatible.transport`) and smooth in `t`, since `Φ t⁻¹ ∘ J (γ t) ∘ Φ t`
   is (`TauCeti.contDiff_linearizedFlowAlong_symm_comp`).
   Tau Ceti's `TauCeti.SymplecticForm.exists_unitaryFrame` gives unitary frames `U (K t)`, smooth
   in `K t`, and `ψ t = φ t ∘ U (K t)` is the loop of unitary frames.

## Main results

* `SymplecticGeometry.exists_isUnitaryLoopFrame`: a loop of unitary frames exists along every
  one-periodic orbit of a one-periodic family of smooth Hamiltonian vector fields, for a closed
  two-form compatible with the almost complex structure.
* `SymplecticGeometry.exists_isUnitaryLoopFrame_isDarbouxLoopChart`: for a symplectic form and
  a smooth Hamiltonian of period one, such a loop `ψ` together with a periodic family of Darboux
  charts along the orbit (`SymplecticGeometry.IsDarbouxLoopChart`) whose derivative at `0` is
  `ψ`, by `TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (unitary trivializations
  along periodic orbits).
-/

public section

open TauCeti Function Bundle
open scoped Manifold

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SmoothTwoForm I M} {X : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M}

/-- Step 3, first half: for a symplectic frame `φ t = Φ t ∘ Ψ t` along `γ` of period one, with `Ψ`
smooth, the structures `K t = φ t⁻¹ ∘ J (γ t) ∘ φ t` on `F` are compatible with `Im ⟪·, ·⟫`,
smooth in the time and of period one. -/
private theorem exists_compatible_conj_frame {J : SmoothAlmostComplexStructure I M}
    (hJ : ω.Compatible J)
    (hX1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (hγp : Periodic γ 1) {Ψ φ : ℝ → F →L[ℝ] E} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΨi : ∀ t, (Ψ t).IsInvertible) (hφi : ∀ t, (φ t).IsInvertible)
    (hφ : ∀ t v, φ t v = linearizedFlowAlong hX1 hγ t (Ψ t v)) (hφper : Periodic φ 1)
    (hφω : ∀ t v w, ω.eval₂ (γ t) (φ t v) (φ t w) = (inner ℂ v w).im) :
    ∃ K : ℝ → AlmostComplexStructure F, (∀ t, (imInnerSymplecticForm F).Compatible (K t)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ (K t).toLinearMap.toContinuousLinearMap) ∧ Periodic K 1 ∧
      ∀ t v, φ t (K t v) = J (γ t) (φ t v) := by
  set Φ := linearizedFlowAlong hX1 hγ
  have hφinj (t : ℝ) : Injective (φ t) := (hφi t).injective
  -- `J` along `γ`, read at `γ 0` through the linearized flow, is smooth in the time.
  have hγs : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ :=
    (Bundle.contMDiff_proj (IB := I) (F := E) (n := (⊤ : ℕ∞)) (TangentSpace I : M → Type _)).comp
      (contMDiff_totalSpaceMk_linearizedFlowAlong hX1 hγ le_top hX 0)
  let A : ℝ → E →L[ℝ] E := fun t ↦ ((Φ t).symm.toContinuousLinearMap ∘L
    (J.toEndomorphism (γ t) ∘L (Φ t).toContinuousLinearMap : E →L[ℝ] E) : E →L[ℝ] E)
  have hA : ContDiff ℝ (⊤ : ℕ∞) A :=
    contDiff_linearizedFlowAlong_symm_comp hX1 hγ (m := ⊤) (n := ⊤) le_top hX
      (ψ := fun t ↦ (J.toEndomorphism (γ t) ∘L (Φ t).toContinuousLinearMap : E →L[ℝ] E)) fun v ↦
      ContMDiff.clm_bundle_apply (b := γ) (ϕ := fun t ↦ J.toEndomorphism (γ t))
        (v := fun t ↦ Φ t v) (J.toEndomorphism.contMDiff.comp hγs)
        (contMDiff_totalSpaceMk_linearizedFlowAlong hX1 hγ le_top hX v)
  -- `A t` is the composite `Φ t⁻¹ ∘ J (γ t) ∘ Φ t`, whose maps are read between the tangent
  -- spaces at `γ 0` and `γ t`, both `E` by definition; `ContinuousLinearMap.comp_apply` does not
  -- see through that, so the composite is unfolded by the term below.
  have hAv (t : ℝ) (w : E) : Φ t (A t w) = J (γ t) (Φ t w) :=
    (Φ t).apply_symm_apply _
  -- The structures `K t = φ t⁻¹ ∘ J (γ t) ∘ φ t`, transported from `J (γ t)` along `φ t⁻¹`.
  let e (t : ℝ) : F ≃L[ℝ] TangentSpace I (γ t) := (hφi t).toContinuousLinearEquiv
  have he (t : ℝ) (v : F) : e t v = φ t v := (hφi t).toContinuousLinearEquiv_apply v
  let K : ℝ → AlmostComplexStructure F := fun t ↦
    (J.almostComplexStructureAt (γ t)).transport (e t).symm.toLinearEquiv
  have hφK (t : ℝ) (v : F) : φ t (K t v) = J (γ t) (φ t v) := by
    have hK : K t v = (e t).symm (J (γ t) (e t v)) :=
      (AlmostComplexStructure.transport_apply _ _ v).trans
        (congrArg (e t).symm (J.almostComplexStructureAt_apply (γ t) _))
    rw [hK, ← he]
    exact ((e t).apply_symm_apply _).trans (congrArg (J (γ t)) (he t v))
  refine ⟨K, fun t ↦ ?_, ?_, fun t ↦ ?_, hφK⟩
  · -- `φ t` carries `Im ⟪·, ·⟫` to `ω`, so `φ t⁻¹` carries `ω` at `γ t` to `Im ⟪·, ·⟫`.
    have hσ : SymplecticForm.IsSymplectomorphism (imInnerSymplecticForm F)
        (hJ.isNondegenerate.symplecticFormAt (γ t)) (e t).toLinearEquiv :=
      SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ by
        rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, imInnerSymplecticForm_apply]
        -- `e t` is applied through its underlying linear equivalence, which `he` does not match.
        exact (congrArg₂ (ω.eval₂ (γ t)) (he t v) (he t w)).trans (hφω t v w)
    rw [← SymplecticForm.isSymplectomorphism_iff_transport_eq.1 hσ.symm]
    exact (hJ.compatibleAt (γ t)).transport _
  · -- `K t = Ψ t⁻¹ ∘ A t ∘ Ψ t`.
    have h : (fun t ↦ (K t).toLinearMap.toContinuousLinearMap) =
        fun t ↦ (Ψ t).inverse ∘L A t ∘L Ψ t := by
      funext t
      ext v
      refine hφinj t ?_
      rw [LinearMap.coe_toContinuousLinearMap', hφK, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hφ t ((Ψ t).inverse _), (hΨi t).self_apply_inverse, hAv,
        hφ]
    rw [h]
    exact (hΨ.clm_inverse hΨi).clm_comp (hA.clm_comp hΨ)
  · ext v
    refine hφinj t ?_
    have h := hφK (t + 1) v
    rw [hφper t, hγp t] at h
    exact h.trans (hφK t v).symm

/-- **Loops of unitary frames along periodic Hamiltonian orbits.** Let `ω` be a closed two-form
on a boundaryless manifold `M` modelled on a finite-dimensional space `E`, compatible with a
smooth almost complex structure `J`. Let `X_t` be a one-periodic family of vector fields, smooth
jointly in the time and the point, where each `X_t` is the Hamiltonian vector field of `ω` for a
`C²` function `G_t`, and `γ` a one-periodic solution of `X`. Then for every finite-dimensional
complex inner product space `F` of the real dimension of `E`, there is a loop of unitary frames
`ψ t : F → T_(γ t) M` along `γ`. The orbit need not be nondegenerate. -/
theorem exists_isUnitaryLoopFrame (hω : ω.IsClosed) {J : SmoothAlmostComplexStructure I M}
    (hJ : ω.Compatible J) {G : ℝ → M → ℝ} (hXG : ∀ t, ω.IsHamiltonianVectorField (G t) (X t))
    (hG : ∀ t, ContMDiff I 𝓘(ℝ) 2 (G t)) (hper : Periodic X 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hγ : γ ∈ periodicSolutions X 1) (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ ψ : ℝ → F →L[ℝ] E, IsUnitaryLoopFrame ω J γ ψ := by
  obtain ⟨hγd, hγp⟩ := mem_periodicSolutions.1 hγ
  have hX1 := hX.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hγ1 : γ 1 = γ 0 := by simpa using hγp 0
  -- Step 1: `Ψ`, whose transport `Φ t ∘ Ψ t` is a symplectic frame of period one.
  obtain ⟨Ψ, hΨ, hΨi, hΨω, hΨP⟩ :=
    SmoothTwoForm.exists_contDiff_symplecticFrame_linearizedFlowAlong_add_one hω
      hJ.isNondegenerate hXG hG hper hX1 (hX.of_le (by simp)) hγd hγ1 hF
  set Φ := linearizedFlowAlong hX1 hγd
  -- The symplectic frame `φ t = Φ t ∘ Ψ t` along `γ`.
  let φ : ℝ → F →L[ℝ] E := fun t ↦ ((Φ t).toContinuousLinearMap ∘L Ψ t : F →L[ℝ] E)
  have hφ (t : ℝ) (v : F) : φ t v = Φ t (Ψ t v) := rfl
  have hφi (t : ℝ) : (φ t).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv_comp.2 (hΨi t)
  have hφper (t : ℝ) : φ (t + 1) = φ t := by
    ext v
    rw [hφ, hφ, hΨP]
  have hφω (t : ℝ) (v w : F) : ω.eval₂ (γ t) (φ t v) (φ t w) = (inner ℂ v w).im := by
    rw [hφ, hφ]
    exact hΨω t v w
  obtain ⟨K, hKc, hKs, hKper, hφK⟩ :=
    exists_compatible_conj_frame hJ hX1 hX hγd hγp hΨ hΨi hφi hφ hφper hφω
  -- Step 3, second half: unitary frames `U (K t)` of the structures `K t`, smooth in `K t`.
  obtain ⟨U, hUs, hU⟩ :=
    SymplecticForm.exists_unitaryFrame (imInnerSymplecticForm F) imInnerSymplecticForm_apply
  have hΘ : ContDiff ℝ (⊤ : ℕ∞) fun t ↦ Ψ t ∘L U (K t) := hΨ.clm_comp (hUs hKs hKc)
  have he (t : ℝ) (v : F) :
      ((hφi t).comp (hU _ (hKc t)).1).toContinuousLinearEquiv v = φ t (U (K t) v) :=
    ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv_apply _ v
  refine ⟨fun t ↦ φ t ∘L U (K t),
    { isInvertible := fun t ↦ (hφi t).comp (hU _ (hKc t)).1
      periodic := fun t ↦ by simp only [hφper, hKper t]
      contMDiff := fun v ↦ ?_
      apply_I_smul := fun t v ↦ ?_
      isSymplecticFrame := ⟨?_, fun t v w ↦ ?_⟩ }⟩
  · -- `Φ t ∘ Θ t` for the smooth family `Θ t = Ψ t ∘ U (K t)`.
    have h := contMDiff_totalSpaceMk_linearizedFlowAlong_prod hX1 hγd (m := ⊤) (n := ⊤) le_top hX
    have h' : ContMDiff 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        fun t ↦ (⟨γ t, Φ t ((Ψ t ∘L U (K t)) v)⟩ : TangentBundle I M) :=
      h.comp (contMDiff_id.prodMk (hΘ.clm_apply contDiff_const).contMDiff)
    simpa only [ContinuousLinearMap.comp_apply, hφ] using h'
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← (hU _ (hKc t)).2.1, hφK]
  · refine ((continuous_linearizedFlowAlong hX1 hγd).comp (continuous_fst.prodMk
      ((hΘ.continuous.comp continuous_fst).clm_apply continuous_snd))).congr fun q ↦ ?_
    exact congrArg (TotalSpace.mk (γ q.1)) (he q.1 q.2).symm
  · refine (congrArg₂ (ω.eval₂ (γ t)) (he t v) (he t w)).trans ((hφω t _ _).trans ?_)
    exact (imInnerSymplecticForm_apply _ _).symm.trans
      (((hU _ (hKc t)).2.2 v w).trans (imInnerSymplecticForm_apply v w).symm)

/-- **A loop of unitary frames and Darboux charts along a periodic orbit.** Let `ω` be a
symplectic form on a σ-compact manifold `M`, `G` a smooth Hamiltonian of period one, `J₀` an almost
complex structure compatible with `ω`, and `γ` a periodic orbit of `X_G` of period one. Let `F`
be a finite-dimensional complex inner product space of the real dimension of `M`. Then there are
a loop of unitary frames `ψ` along `γ` and a periodic family `κ` of Darboux charts along `γ` on a
ball of radius `ρ` in `F`, symplectic from `Im ⟪·, ·⟫` to `ω`, with `d κ_t (0) = ψ t`. -/
theorem exists_isUnitaryLoopFrame_isDarbouxLoopChart [SigmaCompactSpace M]
    (hω : ω.IsSymplectic) {G : ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry G))
    (hGper : Periodic G 1) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Compatible J₀)
    (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G t)) 1)
    (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ ψ : ℝ → F →L[ℝ] E, ∃ ρ κ, IsUnitaryLoopFrame ω J₀ γ.val ψ ∧
      IsDarbouxLoopChart (imInnerSymplecticForm F) ω γ.val ψ ρ κ := by
  obtain ⟨-, hγp⟩ := mem_periodicSolutions.1 γ.property
  obtain ⟨ψ, hψ⟩ := exists_isUnitaryLoopFrame hω.isClosed hJ₀
    (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (G t))
    (fun t ↦ (hG.curry_right).of_le (by simp)) (fun t ↦ by simp only [hGper t])
    (hω.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hG.of_le (by simp)))
    γ.property hF
  obtain ⟨ρ, κ, hκ⟩ :=
    hω.isClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq (imInnerSymplecticForm F)
      (γ := γ.val) (Φ := ψ) hγp hψ.periodic hψ.contMDiff
      (fun t ↦ (hψ.isInvertible t).bijective) hψ.eval₂_apply_apply
  exact ⟨ψ, ρ, κ, hψ, hκ⟩

end SymplecticGeometry

end
