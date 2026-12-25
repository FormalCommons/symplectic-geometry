/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Basic
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.Flow.LinearizedFlowAlong
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Symplectic.Floer.Sobolev.UnitaryFrame
import TauCeti.Geometry.Symplectic.Hamiltonian.LinearizedFlow
import TauCeti.Geometry.Symplectic.QuasiPeriodicFrame

/-!
# Loops of unitary frames along periodic Hamiltonian orbits

Let `ω` be a closed two-form on a manifold `M`, compatible with an almost complex structure `J`,
and `γ` a one-periodic solution of a one-periodic family of smooth Hamiltonian vector fields of
`ω`. This file shows that a loop of unitary frames along `γ`
(`SymplecticGeometry.IsUnitaryLoopFrame`) exists, from any complex inner product space `F` of the
right real dimension. The orbit need not be nondegenerate.

The construction has three steps.

1. The derivative `P` of the time-one map at `γ 0` preserves `ω` at `γ 0`, so Tau Ceti's
   `TauCeti.SymplecticForm.exists_contDiff_frame_comp_add_one` gives a smooth family of
   symplectic frames `Ψ t : F → T_(γ 0) M` with `P ∘ Ψ (t + 1) = Ψ t`.
2. Transported along `γ` by the linearized flow `Φ t = dφ_{0,t}(γ 0)`, which preserves `ω`
   (`TauCeti.SmoothTwoForm.eval₂_linearizedFlowAlong`) and satisfies `Φ (t + 1) = Φ t ∘ P`
   (`TauCeti.linearizedFlowAlong_add_period_apply`), the frames `φ t = Φ t ∘ Ψ t` along `γ` are
   symplectic, of period one, and smooth into the tangent bundle
   (`TauCeti.contMDiff_totalSpaceMk_linearizedFlowAlong_prod`).
3. The structures `K t = φ t⁻¹ ∘ J (γ t) ∘ φ t` on `F` are compatible with `Im ⟪·, ·⟫` and smooth
   in `t`, since `Φ t⁻¹ ∘ J (γ t) ∘ Φ t` is (`TauCeti.contDiff_linearizedFlowAlong_symm_comp`).
   Tau Ceti's `TauCeti.SymplecticForm.exists_unitaryFrame` gives unitary frames `U (K t)`, smooth
   in `K t`, and `ψ t = φ t ∘ U (K t)` is the loop of unitary frames.

## Main results

* `SymplecticGeometry.exists_isUnitaryLoopFrame`: a loop of unitary frames exists along every
  one-periodic orbit of a one-periodic family of smooth Hamiltonian vector fields, for a closed
  two-form compatible with the almost complex structure.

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

/-- Steps 1 and 2: a smooth family `Ψ t` of frames at `γ 0` whose transport `Φ t ∘ Ψ t` by the
linearized flow is a symplectic frame along `γ` of period one. -/
private theorem exists_contDiff_frame_linearizedFlowAlong (hω : ω.IsClosed)
    (hωn : ω.IsNondegenerate) {G : ℝ → M → ℝ} (hXG : ∀ t, ω.IsHamiltonianVectorField (G t) (X t))
    (hG : ∀ t, ContMDiff I 𝓘(ℝ) 2 (G t)) (hper : Periodic X 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hXs : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (hγ1 : γ 1 = γ 0) (hF : Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ Ψ : ℝ → F →L[ℝ] E, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ (∀ t, (Ψ t).IsInvertible) ∧
      (∀ t v w, ω.eval₂ (γ t) (linearizedFlowAlong hX hγ t (Ψ t v))
        (linearizedFlowAlong hX hγ t (Ψ t w)) = (inner ℂ v w).im) ∧
      ∀ t v, linearizedFlowAlong hX hγ (t + 1) (Ψ (t + 1) v) =
        linearizedFlowAlong hX hγ t (Ψ t v) := by
  let σ : SymplecticForm E := hωn.symplecticFormAt (γ 0)
  have hΦω (t : ℝ) (a b : E) :
      ω.eval₂ (γ t) (linearizedFlowAlong hX hγ t a) (linearizedFlowAlong hX hγ t b) = σ a b :=
    (SmoothTwoForm.eval₂_linearizedFlowAlong hω hXG hG hXs hγ t a b).trans
      (hωn.symplecticFormAt_apply (γ 0) a b).symm
  let P : E →L[ℝ] E := mfderiv I I (timeDependentFlowOf X 0 1) (γ 0)
  have hΦP (t : ℝ) (v : E) :
      linearizedFlowAlong hX hγ (t + 1) v = linearizedFlowAlong hX hγ t (P v) :=
    linearizedFlowAlong_add_period_apply hX hγ hper hγ1 t v
  have hP (u v : E) : σ (P u) (P v) = σ u v := by
    have hΦ1 (w : E) : linearizedFlowAlong hX hγ 1 w = P w := linearizedFlowAlong_apply hX hγ 1 w
    have h := hΦω 1 u v
    rw [hΦ1, hΦ1, hγ1] at h
    exact (hωn.symplecticFormAt_apply (γ 0) (P u) (P v)).trans h
  obtain ⟨Ψ, hΨ, hΨi, hΨσ, hΨP⟩ := σ.exists_contDiff_frame_comp_add_one hF P hP
  refine ⟨Ψ, hΨ, hΨi, fun t v w ↦ by rw [hΦω, hΨσ], fun t v ↦ ?_⟩
  rw [hΦP, ← ContinuousLinearMap.comp_apply P, hΨP]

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
  -- The structures `K t = φ t⁻¹ ∘ J (γ t) ∘ φ t`.
  let L : ℝ → F →L[ℝ] F := fun t ↦
    ((φ t).inverse ∘L (J.toEndomorphism (γ t) : E →L[ℝ] E) ∘L φ t : F →L[ℝ] F)
  have hφL (t : ℝ) (v : F) : φ t (L t v) = J (γ t) (φ t v) :=
    (hφi t).self_apply_inverse _
  have hL (t : ℝ) (v : F) : L t (L t v) = -v := by
    refine hφinj t ?_
    rw [hφL, hφL]
    exact (J.apply_apply (γ t) (φ t v)).trans (map_neg (φ t) v).symm
  let K : ℝ → AlmostComplexStructure F := fun t ↦ .ofLinearMap (L t) (hL t)
  have hφK (t : ℝ) (v : F) : φ t (K t v) = J (γ t) (φ t v) := by
    rw [AlmostComplexStructure.ofLinearMap_apply, hφL]
  refine ⟨K, fun t ↦ ?_, ?_, fun t ↦ ?_, hφK⟩
  · -- `φ t` carries `K t` to `J (γ t)` and `Im ⟪·, ·⟫` to `ω`.
    refine .of_tames (((imInnerSymplecticForm F).invariant_iff _).2 fun v w ↦ ?_) fun v hv ↦ ?_
    · rw [imInnerSymplecticForm_apply, imInnerSymplecticForm_apply, ← hφω, ← hφω, hφK, hφK]
      exact hJ.invariant.apply (γ t) _ _
    · rw [imInnerSymplecticForm_apply, ← hφω, hφK]
      exact SmoothTwoForm.tames_iff.1 hJ.tames (γ t) (φ t v) fun h ↦
        hv (hφinj t (h.trans (map_zero _).symm))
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
  obtain ⟨Ψ, hΨ, hΨi, hΨω, hΨP⟩ := exists_contDiff_frame_linearizedFlowAlong hω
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

end SymplecticGeometry

end
