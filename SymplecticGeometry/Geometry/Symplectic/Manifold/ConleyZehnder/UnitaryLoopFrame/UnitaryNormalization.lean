/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.TameUnitaryNormalization
public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ContinuousLinearMapAt

/-!
# Loops of unitary frames from the unitary normalization

Let `J` be a smooth almost complex structure compatible with a two-form `ω`, and `Φ₀ t` a loop of
complex frames along a loop `γ`: invertible real-linear maps `F → T_(γ t) M`, of period one,
smooth into the tangent bundle on each vector, and carrying multiplication by `Complex.I` to `J`.
This file shows that their unitary normalizations
`TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt` form a loop of unitary frames along `γ`
(`SymplecticGeometry.IsUnitaryLoopFrame`): they are smooth by
`TauCeti.SmoothTwoForm.contMDiffOn_unitaryNormalizationAt`, and they carry `Im ⟪·, ·⟫` to `ω`
since `J` preserves `ω`
(`TauCeti.SmoothTwoForm.isSymplecticFrame_unitaryNormalizationAt`).

## Main results

* `SymplecticGeometry.isUnitaryLoopFrame_unitaryNormalizationAt`: the unitary normalization of a
  loop of complex frames is a loop of unitary frames.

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


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

/-- **The unitary normalization of a loop of complex frames is a loop of unitary frames.** Let
`J` be a smooth almost complex structure compatible with `ω`, and `Φ₀ t : F → T_(γ t) M` a family
of invertible real-linear maps along `γ`, of period one together with `γ`, smooth into the
tangent bundle on each vector, and carrying multiplication by `Complex.I` to `J`. Then the unitary
normalizations `Tames.unitaryNormalizationAt` of the `Φ₀ t`, for an orthonormal basis `e` of `F`,
form a loop of unitary frames along `γ`. -/
theorem isUnitaryLoopFrame_unitaryNormalizationAt {ω : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : ω.Compatible J) (e : OrthonormalBasis ι ℂ F)
    {γ : ℝ → M} {Φ₀ : ℝ → F →L[ℝ] E} (hinv : ∀ t, (Φ₀ t).IsInvertible)
    (hγ : Function.Periodic γ 1) (hper : Function.Periodic Φ₀ 1)
    (hsm : ∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
      fun t ↦ (⟨γ t, Φ₀ t v⟩ : TangentBundle I M))
    (hI : ∀ t v, Φ₀ t (Complex.I • v) = J (γ t) (Φ₀ t v)) :
    IsUnitaryLoopFrame ω J γ fun t ↦ hJ.tames.unitaryNormalizationAt e (γ t) (Φ₀ t) := by
  have := Module.Finite.of_basis e.toBasis
  have hγs : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ := (Bundle.contMDiff_proj (TangentSpace I)).comp (hsm 0)
  have hsm' (v : F) : ContMDiff 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
      fun t ↦ (⟨γ t, hJ.tames.unitaryNormalizationAt e (γ t) (Φ₀ t) v⟩ : TangentBundle I M) := by
    rw [← contMDiffOn_univ]
    exact SmoothTwoForm.contMDiffOn_unitaryNormalizationAt (J := fun _ : Unit ↦ J)
      (q := fun _ ↦ ()) (fun _ ↦ hJ.tames) e
      (J.toEndomorphism.contMDiff.comp hγs).contMDiffOn (fun w ↦ (hsm w).contMDiffOn)
      (fun t _ ↦ (hinv t).bijective.1) (fun t _ ↦ hI t) v
  exact
    { isInvertible := fun t ↦ hJ.tames.isInvertible_unitaryNormalizationAt e (hinv t) (hI t)
      periodic := fun t ↦ by simp only [hγ t, hper t]
      contMDiff := hsm'
      apply_I_smul := fun t v ↦ hJ.tames.unitaryNormalizationAt_I_smul e _ _ v
      isSymplecticFrame := SmoothTwoForm.isSymplecticFrame_unitaryNormalizationAt
        (J := fun _ : Unit ↦ J) (p := fun _ ↦ ()) (fun _ ↦ hJ.tames) e hinv (fun t ↦ hI t)
        (fun _ ↦ hJ.invariant)
        (Bundle.contMDiff_totalSpace_mk_apply_of_contMDiff (IB := I) (F := E)
          (V := TangentSpace I) (G := F) (f := γ)
          (L := fun t ↦ hJ.tames.unitaryNormalizationAt e (γ t) (Φ₀ t)) hsm').continuous }


end SymplecticGeometry

end
