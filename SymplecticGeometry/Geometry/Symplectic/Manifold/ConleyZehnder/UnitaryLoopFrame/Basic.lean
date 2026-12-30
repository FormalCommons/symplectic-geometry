/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Loops of unitary frames

For a manifold `M` with a two-form `ω` and an almost complex structure `J`, and a loop
`γ : ℝ → M` of period one, a loop of unitary frames along `γ` identifies a complex inner product
space `F` with the tangent spaces along `γ`, smoothly in the time, so that multiplication by
`Complex.I` becomes `J` and the symplectic form `Im ⟪·, ·⟫` of `F` becomes `ω`. Such loops arise
as the limits at the ends of frames along Floer cylinders.

## Main definitions

* `SymplecticGeometry.IsUnitaryLoopFrame ω J γ ψ`: the family `ψ t : F → T_(γ t) M` is a loop of
  unitary frames along `γ`. The condition on `ω` is Tau Ceti's
  `TauCeti.SmoothTwoForm.IsSymplecticFrame`.

## Main results

* `SymplecticGeometry.IsUnitaryLoopFrame.finrank_eq`: the space `F` of a loop of unitary frames
  has the real dimension of the model space `E`.
* `SymplecticGeometry.IsUnitaryLoopFrame.finiteDimensional`: the space `F` of a loop of unitary
  frames is finite-dimensional over `ℝ` when the model space `E` is.
* `SymplecticGeometry.IsUnitaryLoopFrame.transport_symm_apply_eq_I_smul`: the structure `J (γ t)`,
  carried to `F` by `ψ t`, is multiplication by `Complex.I`.
* `SymplecticGeometry.IsUnitaryLoopFrame.comp_neg`: a loop of unitary frames reflected in time is
  one along the reflected loop.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (unitary trivializations
  along periodic orbits).
-/

public section

open TauCeti
open scoped Manifold

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **A loop of unitary frames** along a map `γ : ℝ → M`, for a two-form `ω` and an almost
complex structure `J`: a family of invertible real-linear maps `ψ t : F → T_(γ t) M`, from a
complex inner product space `F`, of period one, smooth into the tangent bundle on each vector,
carrying multiplication by `Complex.I` to `J` and the symplectic form `Im ⟪·, ·⟫` of `F` to `ω`. -/
structure IsUnitaryLoopFrame (ω : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (γ : ℝ → M) (ψ : ℝ → F →L[ℝ] E) : Prop where
  /-- The frame is invertible at every time. -/
  isInvertible (t : ℝ) : (ψ t).IsInvertible
  /-- The frame has period one. -/
  periodic : Function.Periodic ψ 1
  /-- The frame is smooth into the tangent bundle on each vector. -/
  contMDiff (v : F) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞) fun t ↦ (⟨γ t, ψ t v⟩ : TangentBundle I M)
  /-- The frame carries multiplication by `Complex.I` to `J`. -/
  apply_I_smul (t : ℝ) (v : F) : ψ t (Complex.I • v) = J (γ t) (ψ t v)
  /-- The frame carries `Im ⟪·, ·⟫` to `ω`. -/
  isSymplecticFrame : SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F) γ
    fun t ↦ (isInvertible t).toContinuousLinearEquiv

namespace IsUnitaryLoopFrame

variable {ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {γ : ℝ → M}
  {ψ : ℝ → F →L[ℝ] E}

/-- A loop of unitary frames is continuous into the tangent bundle on each vector. -/
theorem continuous (h : IsUnitaryLoopFrame ω J γ ψ) (v : F) :
    Continuous fun t ↦ (⟨γ t, ψ t v⟩ : TangentBundle I M) :=
  (h.contMDiff v).continuous

/-- A loop of unitary frames has period one at every time. -/
theorem apply_add_one (h : IsUnitaryLoopFrame ω J γ ψ) (t : ℝ) : ψ (t + 1) = ψ t :=
  h.periodic t

/-- The space `F` of a loop of unitary frames has the real dimension of the model space `E`:
`ψ 0` is a real-linear isomorphism between them. -/
theorem finrank_eq (h : IsUnitaryLoopFrame ω J γ ψ) : Module.finrank ℝ F = Module.finrank ℝ E :=
  (h.isInvertible 0).toContinuousLinearEquiv.toLinearEquiv.finrank_eq

/-- The space `F` of a loop of unitary frames is finite-dimensional over `ℝ` when the model
space `E` is: `ψ 0` is a real-linear isomorphism between them. -/
theorem finiteDimensional [FiniteDimensional ℝ E] (h : IsUnitaryLoopFrame ω J γ ψ) :
    FiniteDimensional ℝ F :=
  (h.isInvertible 0).toContinuousLinearEquiv.symm.toLinearEquiv.finiteDimensional

/-- A loop of unitary frames carries `Im ⟪·, ·⟫` to `ω`, read through `ψ t` itself:
`ω (γ t) (ψ t v) (ψ t w) = Im ⟪v, w⟫`. -/
theorem eval₂_apply_apply (h : IsUnitaryLoopFrame ω J γ ψ) (t : ℝ) (v w : F) :
    ω.eval₂ (γ t) (ψ t v) (ψ t w) = imInnerSymplecticForm F v w :=
  (congrArg₂ (ω.eval₂ (γ t)) ((h.isInvertible t).toContinuousLinearEquiv_apply v)
    ((h.isInvertible t).toContinuousLinearEquiv_apply w)).symm.trans
    (h.isSymplecticFrame.apply_apply t v w)

/-- A loop of unitary frames reads `J (γ t)` as multiplication by `Complex.I`: transporting the
structure `J x`, at `x = γ t`, to `F` along an equivalence `e : F ≃ T_x M` that agrees with
`ψ t` gives `v ↦ Complex.I • v`. -/
theorem transport_symm_apply_eq_I_smul (h : IsUnitaryLoopFrame ω J γ ψ) {t : ℝ} {x : M}
    (hx : γ t = x) (e : F ≃L[ℝ] TangentSpace I x) (he : ∀ v, e v = ψ t v) (v : F) :
    (J.almostComplexStructureAt x).transport e.toLinearEquiv.symm v = Complex.I • v := by
  subst hx
  rw [AlmostComplexStructure.transport_symm_apply, J.almostComplexStructureAt_apply,
    LinearEquiv.symm_apply_eq, ContinuousLinearEquiv.coe_toLinearEquiv, he, he, h.apply_I_smul]

/-- The reflection of a loop of unitary frames in time: if `ψ` is a loop of unitary frames along
`γ`, then `t ↦ ψ (-t)` is one along `t ↦ γ (-t)`. -/
theorem comp_neg (h : IsUnitaryLoopFrame ω J γ ψ) :
    IsUnitaryLoopFrame ω J (fun t ↦ γ (-t)) fun t ↦ ψ (-t) where
  isInvertible t := h.isInvertible (-t)
  periodic t := by simp only [neg_add', h.periodic.sub_eq]
  contMDiff v := (h.contMDiff v).comp contDiff_neg.contMDiff
  apply_I_smul t v := h.apply_I_smul (-t) v
  isSymplecticFrame := h.isSymplecticFrame.comp continuous_neg

end IsUnitaryLoopFrame

end SymplecticGeometry

end
