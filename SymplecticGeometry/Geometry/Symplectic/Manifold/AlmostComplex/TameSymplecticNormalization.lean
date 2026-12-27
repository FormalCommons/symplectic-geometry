/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.TameSymplecticNormalization
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-!
# Symplectic frames along a map from complex frames of tame structures

Let `ω` be a smooth two-form on `M` that tames a smooth almost complex structure `J`, and let `F`
be a finite-dimensional complex inner product space with an orthonormal basis `e` indexed by a
finite linearly ordered type. For a point `x` and a real-linear isomorphism
`Φ : F ≃L[ℝ] T_x M` with `Φ (i • v) = J_x (Φ v)`, this file defines the symplectic normalization
`Ψ = Tames.symplecticNormalizationAt h e x Φ hΦ` of `Φ` at `x`: the linear construction
`TauCeti.SymplecticForm.Tames.symplecticNormalization`
(`SymplecticGeometry/LinearAlgebra/Symplectic/TameSymplecticNormalization.lean`) for the tame pair
`(ω_x, J_x)`. It carries the symplectic form `Im ⟪·, ·⟫` of `F` to `ω_x`, and it is `Φ` when `Φ`
already does so.

For a family of tame structures `J p`, maps `q : X → P` and `u : X → M` from a topological space
`X`, and frames `Φ x : F ≃L[ℝ] T_{u x} M` that are complex linear for `J (q x)` at `u x`, the
normalizations `Ψ x` are continuous into the tangent bundle as soon as the `Φ x` are; so they form
a symplectic frame along `u` in the sense of Tau Ceti's `TauCeti.SmoothTwoForm.IsSymplecticFrame`.
No continuity of the structures is assumed: complex linearity of `Φ x` determines `J (q x)` at
`u x` from `Φ x`.

The continuity is read on `F`, through the frames themselves, as in Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_of_frame`. Pulled back
along `Φ x`, the structure `J (q x)` at `u x` is multiplication by `i` and the frame is the
identity of `F`, while the form `ω_{u x}` becomes `ω_{u x} (Φ x ·) (Φ x ·)`, which depends
continuously on `x` by Tau Ceti's `TauCeti.IsSmoothForm.continuous_apply`. The symplectic
normalization commutes with this pull-back
(`TauCeti.SymplecticForm.Tames.symplecticNormalization_transport`), so `Ψ x` is `Φ x` composed
with the normalization of the pulled-back data on `F`, which is continuous in `x`
(`TauCeti.SymplecticForm.continuous_symplecticNormalization`). The file sits next to
`TameUnitaryNormalization.lean` in this folder, which treats the unitary normalization.

## Main definitions and results

* `TauCeti.SmoothTwoForm.Tames.symplecticNormalizationAt`: the symplectic normalization of a
  complex frame of `T_x M`.
* `TauCeti.SmoothTwoForm.Tames.eval₂_symplecticNormalizationAt`: it carries `Im ⟪·, ·⟫` to `ω_x`.
* `TauCeti.SmoothTwoForm.Tames.symplecticNormalizationAt_eq_self`: it is `Φ` when `Φ` already
  carries `Im ⟪·, ·⟫` to `ω_x`.
* `TauCeti.SmoothTwoForm.continuous_symplecticNormalizationAt`: for a family of tame structures,
  the normalizations of a continuous family of complex frames along a map are continuous into the
  tangent bundle.
* `TauCeti.SmoothTwoForm.isSymplecticFrame_symplecticNormalizationAt`: they form a symplectic
  frame along the map for `Im ⟪·, ·⟫`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5: forms that tame a complex structure.
-/

public section

namespace TauCeti.SmoothTwoForm.Tames

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The **symplectic normalization** at `x` of a real-linear isomorphism
`Φ : F ≃L[ℝ] T_x M` with `Φ (i • v) = J_x (Φ v)`, for a tame pair `(ω, J)` and an orthonormal
basis `e` of `F`: the linear construction
`TauCeti.SymplecticForm.Tames.symplecticNormalization` for the tame pair `(ω_x, J_x)`. -/
noncomputable def symplecticNormalizationAt (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ : F ≃L[ℝ] TangentSpace I x) (hΦ : ∀ v, Φ (Complex.I • v) = J x (Φ v)) :
    F ≃L[ℝ] TangentSpace I x :=
  (h.isNondegenerate.tames_iff.1 h x).symplecticNormalization e Φ fun v ↦
    (hΦ v).trans (J.almostComplexStructureAt_apply x (Φ v)).symm

/-- `Tames.symplecticNormalizationAt` is the symplectic normalization of the tame linear pair at
the point. -/
lemma symplecticNormalizationAt_def (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ : F ≃L[ℝ] TangentSpace I x) (hΦ : ∀ v, Φ (Complex.I • v) = J x (Φ v)) :
    h.symplecticNormalizationAt e x Φ hΦ =
      (h.isNondegenerate.tames_iff.1 h x).symplecticNormalization e Φ fun v ↦
        (hΦ v).trans (J.almostComplexStructureAt_apply x (Φ v)).symm :=
  (rfl)

/-- **The symplectic normalization at `x` is symplectic**: it carries the symplectic form
`Im ⟪·, ·⟫` of `F` to `ω_x`. -/
theorem eval₂_symplecticNormalizationAt (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) (x : M)
    (Φ : F ≃L[ℝ] TangentSpace I x) (hΦ : ∀ v, Φ (Complex.I • v) = J x (Φ v)) (v w : F) :
    ω.eval₂ x (h.symplecticNormalizationAt e x Φ hΦ v) (h.symplecticNormalizationAt e x Φ hΦ w) =
      imInnerSymplecticForm F v w := by
  rw [imInnerSymplecticForm_apply, ← SymplecticForm.Tames.apply_symplecticNormalization_apply
    (h.isNondegenerate.tames_iff.1 h x) e Φ, symplecticNormalizationAt_def,
    IsNondegenerate.symplecticFormAt_apply]

/-- **The symplectic normalization at `x` of a symplectic frame is itself**: if `Φ` already carries
`Im ⟪·, ·⟫` to `ω_x`, its symplectic normalization at `x` is `Φ`. -/
theorem symplecticNormalizationAt_eq_self (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F) {x : M}
    {Φ : F ≃L[ℝ] TangentSpace I x} (hΦ : ∀ v, Φ (Complex.I • v) = J x (Φ v))
    (hω : ∀ v w, ω.eval₂ x (Φ v) (Φ w) = imInnerSymplecticForm F v w) :
    h.symplecticNormalizationAt e x Φ hΦ = Φ :=
  SymplecticForm.Tames.symplecticNormalization_eq_self _ e _ fun v w ↦ by
    rw [IsNondegenerate.symplecticFormAt_apply]
    exact hω v w

end TauCeti.SmoothTwoForm.Tames

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {P : Type*} {J : P → SmoothAlmostComplexStructure I M}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {X : Type*} [TopologicalSpace X] {q : X → P} {u : X → M}

/-- **Continuity of the symplectic normalizations along a map.** Let `J p` be smooth almost
complex structures, depending on a parameter `p`, each tamed by `ω`, and let
`Φ x : F ≃L[ℝ] T_{u x} M` be real-linear isomorphisms with `Φ x (i • v) = J (q x) (u x) (Φ x v)`.
If the `Φ x` are jointly continuous into the tangent bundle, then so are their symplectic
normalizations `Tames.symplecticNormalizationAt` for `J (q x)` at `u x`. -/
theorem continuous_symplecticNormalizationAt (hτ : ∀ p, ω.Tames (J p))
    (e : OrthonormalBasis ι ℂ F) {Φ : ∀ x, F ≃L[ℝ] TangentSpace I (u x)}
    (hΦ : ∀ x v, Φ x (Complex.I • v) = J (q x) (u x) (Φ x v))
    (hΦc : Continuous fun z : X × F ↦ (⟨u z.1, Φ z.1 z.2⟩ : TangentBundle I M)) :
    Continuous fun z : X × F ↦ (⟨u z.1,
      (hτ (q z.1)).symplecticNormalizationAt e (u z.1) (Φ z.1) (hΦ z.1) z.2⟩ :
        TangentBundle I M) := by
  have hu : Continuous u :=
    (FiberBundle.continuous_proj E _).comp
      (hΦc.comp (continuous_id.prodMk (continuous_const (y := (0 : F)))))
  -- The tame pairs at `u x`, pulled back to `F` along `Φ x`: the structure becomes
  -- multiplication by `i`, and the frame the identity.
  let hL (x : X) := (hτ (q x)).isNondegenerate.tames_iff.1 (hτ (q x)) (u x)
  have hE (x : X) := (hL x).transport (Φ x).symm.toLinearEquiv
  have hΦF (x : X) (v : F) : ((Φ x).trans (Φ x).symm) (Complex.I • v) =
      ((J (q x)).almostComplexStructureAt (u x)).transport (Φ x).symm.toLinearEquiv
        (((Φ x).trans (Φ x).symm) v) := by
    simpa using (Φ x).eq_symm_apply.2 (hΦ x v)
  have key (x : X) := (hL x).symplecticNormalization_transport e (Φ x).symm (Φ x)
    (fun v ↦ (hΦ x v).trans ((J (q x)).almostComplexStructureAt_apply (u x) (Φ x v)).symm) (hΦF x)
  have hωc : Continuous fun x ↦ (((hτ (q x)).isNondegenerate.symplecticFormAt
      (u x)).transport (Φ x).symm.toLinearEquiv).toBilinForm.toContinuousBilinearMap := by
    refine continuous_clm_apply.2 fun a ↦ continuous_clm_apply.2 fun b ↦ ?_
    refine ((ω.isSmoothForm.of_le (by simp)).continuous_apply
      (v := fun x ↦ ![Φ x a, Φ x b]) hu fun j ↦ ?_).congr fun x ↦ ?_
    · fin_cases j
      exacts [hΦc.comp (Continuous.prodMk_left a), hΦc.comp (Continuous.prodMk_left b)]
    · simp [SmoothBundleForm.eval₂_apply]
  have hJc : Continuous fun x ↦ (((J (q x)).almostComplexStructureAt (u x)).transport
      (Φ x).symm.toLinearEquiv).toLinearMap.toContinuousLinearMap :=
    (continuous_const (y := Complex.I • ContinuousLinearMap.id ℝ F)).congr fun x ↦ by
      ext v
      simp [← hΦ]
  have hN := SymplecticForm.continuous_symplecticNormalization hE e hωc hJc hΦF
    ((continuous_const (y := ContinuousLinearMap.id ℝ F)).congr fun x ↦ by ext; simp)
  refine (hΦc.comp (continuous_fst.prodMk ((hN.comp continuous_fst).clm_apply
    continuous_snd))).congr fun z ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, key,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
    Tames.symplecticNormalizationAt_def]

/-- **The symplectic normalizations form a symplectic frame along the map.** Under the hypotheses
of `TauCeti.SmoothTwoForm.continuous_symplecticNormalizationAt`, the symplectic normalizations
`Tames.symplecticNormalizationAt` of the `Φ x`, for `J (q x)` at `u x`, form a symplectic frame
along `u` for the symplectic form `Im ⟪·, ·⟫` of `F`. -/
theorem isSymplecticFrame_symplecticNormalizationAt (hτ : ∀ p, ω.Tames (J p))
    (e : OrthonormalBasis ι ℂ F) {Φ : ∀ x, F ≃L[ℝ] TangentSpace I (u x)}
    (hΦ : ∀ x v, Φ x (Complex.I • v) = J (q x) (u x) (Φ x v))
    (hΦc : Continuous fun z : X × F ↦ (⟨u z.1, Φ z.1 z.2⟩ : TangentBundle I M)) :
    IsSymplecticFrame ω (imInnerSymplecticForm F) u fun x ↦
      (hτ (q x)).symplecticNormalizationAt e (u x) (Φ x) (hΦ x) :=
  ⟨continuous_symplecticNormalizationAt hτ e hΦ hΦc, fun x ↦
    (hτ (q x)).eval₂_symplecticNormalizationAt e (u x) (Φ x) (hΦ x)⟩

end TauCeti.SmoothTwoForm

end
