/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hermitian
public import TauCeti.Geometry.Symplectic.TameMetric
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import SymplecticGeometry.LinearAlgebra.Symplectic.Compatible

/-!
# The Hermitian product of a tame complex structure

Suppose that `ω`, a symplectic form on the real module `V`, tames a complex structure `J`. Tau
Ceti gives the `J`-invariant inner product `ω(v, J w) + ω(w, J v)` of such a pair
(`TauCeti.SymplecticForm.Tames.innerProductCore`), and, for a compatible pair only, the Hermitian
product `ω(v, J w) + i ω(v, w)` of the complex vector space `(V, J)`
(`TauCeti.SymplecticForm.Compatible.hermitianCore`). This file gives the Hermitian product of a
tame pair.

The `J`-invariant part `ω̃(v, w) = (ω(v, w) + ω(J v, J w)) / 2` of `ω` satisfies
`ω̃(v, J v) = ω(v, J v)`, so it is again a symplectic form that tames `J`, and it is compatible
with `J`. The Hermitian product of `(ω, J)` is then the Hermitian product of the compatible pair
`(ω̃, J)`. Its real part `(ω(v, J w) + ω(w, J v)) / 2` is half of Tau Ceti's inner product, and its
imaginary part is `ω̃`, which is `ω` when `J` is compatible with `ω`. Tau Ceti builds the same form
`ω(v, w) + ω(J v, J w)`, without the factor `1 / 2`, inside the proof of
`TauCeti.AlmostComplexStructure.exists_compatible`; the proofs here that `ω̃` is symplectic and
compatible with `J` follow that proof.

## Main definitions and results

* `TauCeti.SymplecticForm.Tames.invariantPart`: the `J`-invariant part of a taming form, and
  `TauCeti.SymplecticForm.Tames.compatible_invariantPart`: it is compatible with `J`.
* `TauCeti.SymplecticForm.Tames.hermitianCore`: the Hermitian product of a tame pair, as an
  `InnerProductSpace.Core ℂ V` for the complex structure `J.complexModule`, with
  `TauCeti.SymplecticForm.Tames.hermitianCore_inner` its formula in `ω` and `J`.
* `TauCeti.SymplecticForm.Tames.re_hermitianCore_inner`: its real part is half of the inner
  product of `TauCeti.SymplecticForm.Tames.innerProductCore`.
* `TauCeti.SymplecticForm.Tames.hermitianCore_inner_transport_apply`: a real-linear isomorphism
  `T : V ≃ₗ[ℝ] W` carries the Hermitian product of `(ω, J)` to that of the transported pair
  `(ω.transport T, J.transport T)`.
* `TauCeti.SymplecticForm.Compatible.im_tames_hermitianCore_inner` and
  `TauCeti.SymplecticForm.Compatible.tames_hermitianCore`: for a compatible pair its imaginary
  part is `ω`, and it is Tau Ceti's `TauCeti.SymplecticForm.Compatible.hermitianCore`.
* `TauCeti.SymplecticForm.Compatible.hermitianCore_inner_apply_apply_eq_inner`: for a compatible
  pair, a real-linear map from a complex inner product space `F` that intertwines `i` with `J`
  and carries `Im ⟪·, ·⟫_ℂ` to `ω` carries the inner product of `F` to Tau Ceti's Hermitian
  product.
* `TauCeti.SymplecticForm.invariant_of_apply_apply_eq_imInnerSymplecticForm`: `ω` is
  `J`-invariant when a surjective real-linear map from `F` intertwines `i` with `J` and carries
  `Im ⟪·, ·⟫_ℂ` to `ω`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5, (2.5.23): the metric `(ω(v, J w) + ω(w, J v)) / 2` of a tame pair.
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}
  {J : AlmostComplexStructure V}

namespace Tames

/-- The `J`-invariant part `(ω(v, w) + ω(J v, J w)) / 2` of a form `ω` that tames `J`. It is a
symplectic form, since its value `ω(v, J v)` on `(v, J v)` is positive for `v ≠ 0`. -/
noncomputable def invariantPart (h : ω.Tames J) : SymplecticForm V :=
  ofTames (J := J) ((1 / 2 : ℝ) • (ω.toBilinForm + ω.pullback J))
    (by
      intro v
      simp [ω.isAlt.self_eq_zero v, ω.isAlt.self_eq_zero (J v)])
    (fun v hv ↦ by
      have hneg := ω.isAlt.neg_eq (J v) v
      have := h v hv
      simp only [LinearMap.smul_apply, LinearMap.add_apply, pullback_apply,
        AlmostComplexStructure.apply_apply, map_neg, smul_eq_mul] at hneg this ⊢
      linarith)

/-- The bilinear form of the `J`-invariant part of a taming form `ω` is half the sum of `ω` and
its pullback by `J`. -/
@[simp]
theorem toBilinForm_invariantPart (h : ω.Tames J) :
    h.invariantPart.toBilinForm = (1 / 2 : ℝ) • (ω.toBilinForm + ω.pullback J) :=
  ofTames_toBilinForm _ _

/-- The value of the `J`-invariant part of a taming form. -/
lemma invariantPart_apply (h : ω.Tames J) (v w : V) :
    h.invariantPart v w = (ω v w + ω (J v) (J w)) / 2 := by
  have e : h.invariantPart v w = ((1 / 2 : ℝ) • (ω.toBilinForm + ω.pullback J)) v w :=
    ofTames_apply _ _ v w
  simp only [e, LinearMap.smul_apply, LinearMap.add_apply, pullback_apply, smul_eq_mul]
  ring

/-- The `J`-invariant part of a taming form, against `J` in its second argument, is half the
symmetric part `ω(v, J w) + ω(w, J v)` of the metric `ω(·, J ·)`. -/
lemma invariantPart_apply_apply (h : ω.Tames J) (v w : V) :
    h.invariantPart v (J w) = (ω v (J w) + ω w (J v)) / 2 := by
  have e₁ := ω.apply_neg (J v) w
  have e₂ := ω.neg_eq (J v) w
  rw [invariantPart_apply, AlmostComplexStructure.apply_apply]
  linarith

/-- The `J`-invariant part of a taming form agrees with it on the pairs `(v, J v)`. -/
lemma invariantPart_apply_apply_self (h : ω.Tames J) (v : V) :
    h.invariantPart v (J v) = ω v (J v) := by
  rw [invariantPart_apply_apply]
  ring

/-- The `J`-invariant part of a taming form is compatible with `J`. -/
theorem compatible_invariantPart (h : ω.Tames J) : h.invariantPart.Compatible J := by
  refine .of_tames (invariant_of_isSymm_associatedBilinForm ⟨fun v w ↦ ?_⟩) fun v hv ↦ ?_
  · simp only [associatedBilinForm_apply, invariantPart_apply_apply]
    ring
  · rw [invariantPart_apply_apply_self]
    exact h v hv

/-- A `J`-invariant form that tames `J` is its own `J`-invariant part. -/
theorem invariantPart_eq_self (h : ω.Tames J) (hinv : ω.Invariant J) : h.invariantPart = ω :=
  toBilinForm_injective (LinearMap.ext₂ fun v w ↦ by simp [hinv.apply]; ring)

/-- The Hermitian product of a pair `(ω, J)` such that `ω` tames `J`, as an
`InnerProductSpace.Core ℂ V` for the complex structure `J.complexModule`: it is conjugate
symmetric, conjugate linear in its first argument, complex linear in its second, and positive
definite. It is the Hermitian product `Compatible.hermitianCore` of the compatible pair formed by
`J` and the `J`-invariant part of `ω`. -/
@[instance_reducible]
noncomputable def hermitianCore (h : ω.Tames J) :
    letI := J.complexModule
    InnerProductSpace.Core ℂ V :=
  h.compatible_invariantPart.hermitianCore

/-- `Tames.hermitianCore` is `Compatible.hermitianCore` for the `J`-invariant part of `ω`. -/
lemma hermitianCore_def (h : ω.Tames J) :
    h.hermitianCore = h.compatible_invariantPart.hermitianCore :=
  (rfl)

/-- **The Hermitian product of a tame pair**, in terms of `ω` and `J`: it is
`(ω(v, J w) + ω(w, J v)) / 2 + i (ω(v, w) + ω(J v, J w)) / 2`. -/
@[simp]
lemma hermitianCore_inner (h : ω.Tames J) (v w : V) :
    letI := J.complexModule
    @inner ℂ V h.hermitianCore.toInner v w =
      (((ω v (J w) + ω w (J v)) / 2 : ℝ) : ℂ) +
        Complex.I * (((ω v w + ω (J v) (J w)) / 2 : ℝ) : ℂ) := by
  rw [hermitianCore_def, Compatible.hermitianCore_inner, invariantPart_apply_apply,
    invariantPart_apply]

/-- The real part of the Hermitian product of a tame pair is half of the `J`-invariant inner
product `Tames.innerProductCore`. -/
lemma re_hermitianCore_inner (h : ω.Tames J) (v w : V) :
    letI := J.complexModule
    (@inner ℂ V h.hermitianCore.toInner v w).re =
      @inner ℝ V h.innerProductCore.toInner v w / 2 := by
  rw [hermitianCore_inner, innerProductCore_inner]
  simp

/-- The imaginary part of the Hermitian product of a tame pair is the `J`-invariant part of
`ω`. -/
lemma im_hermitianCore_inner (h : ω.Tames J) (v w : V) :
    letI := J.complexModule
    (@inner ℂ V h.hermitianCore.toInner v w).im = h.invariantPart v w := by
  rw [hermitianCore_inner, invariantPart_apply]
  simp

/-- The Hermitian product of a tame pair is `ω(v, J v)` on the diagonal. -/
lemma hermitianCore_inner_self (h : ω.Tames J) (v : V) :
    letI := J.complexModule
    @inner ℂ V h.hermitianCore.toInner v v = (ω v (J v) : ℂ) := by
  rw [hermitianCore_def, Compatible.hermitianCore_inner, invariantPart_apply_apply_self,
    h.invariantPart.self_eq_zero]
  simp

/-- A real-linear isomorphism `T : V ≃ₗ[ℝ] W` carries the Hermitian product of the tame pair
`(ω, J)` to that of the transported pair `(ω.transport T, J.transport T)`. -/
lemma hermitianCore_inner_transport_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (h : ω.Tames J) (T : V ≃ₗ[ℝ] W) (v w : V) :
    letI := (J.transport T).complexModule
    letI := J.complexModule
    @inner ℂ W (h.transport T).hermitianCore.toInner (T v) (T w) =
      @inner ℂ V h.hermitianCore.toInner v w := by
  rw [hermitianCore_inner, hermitianCore_inner]
  simp

end Tames

namespace Compatible

/-- For a compatible pair, the Hermitian product of the tame pair is Tau Ceti's Hermitian product
`Compatible.hermitianCore`. -/
theorem tames_hermitianCore (h : ω.Compatible J) : h.tames.hermitianCore = h.hermitianCore := by
  rw [Tames.hermitianCore_def]
  congr 1
  exact h.tames.invariantPart_eq_self h.invariant

/-- For a compatible pair, the imaginary part of the Hermitian product of the tame pair is
`ω`. -/
lemma im_tames_hermitianCore_inner (h : ω.Compatible J) (v w : V) :
    letI := J.complexModule
    (@inner ℂ V h.tames.hermitianCore.toInner v w).im = ω v w := by
  rw [Tames.im_hermitianCore_inner, h.tames.invariantPart_eq_self h.invariant]

/-- If `Φ₀ : F → V` intertwines multiplication by `i` with `J` and carries the symplectic form
`Im ⟪·, ·⟫_ℂ` of `F` to `ω`, for a compatible pair `(ω, J)`, then it carries the inner product of
`F` to the Hermitian product `ω(·, J ·) + i ω` of `(ω, J)`. -/
theorem hermitianCore_inner_apply_apply_eq_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (hc : ω.Compatible J) {Φ₀ : F →ₗ[ℝ] V}
    (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J (Φ₀ v))
    (hω : ∀ u v, ω (Φ₀ u) (Φ₀ v) = imInnerSymplecticForm F u v) (u v : F) :
    letI := J.complexModule
    @inner ℂ V hc.hermitianCore.toInner (Φ₀ u) (Φ₀ v) = inner ℂ u v := by
  rw [hermitianCore_inner, ← hΦ₀, hω, hω, imInnerSymplecticForm_apply,
    imInnerSymplecticForm_apply, inner_smul_right]
  apply Complex.ext <;> simp

end Compatible

/-- If a surjective real-linear map `Φ₀ : F → V` intertwines multiplication by `i` with `J` and
carries the symplectic form `Im ⟪·, ·⟫_ℂ` of `F` to `ω`, then `ω` is `J`-invariant. -/
theorem invariant_of_apply_apply_eq_imInnerSymplecticForm {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {Φ₀ : F →ₗ[ℝ] V} (hsurj : Function.Surjective Φ₀)
    (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J (Φ₀ v))
    (hω : ∀ u v, ω (Φ₀ u) (Φ₀ v) = imInnerSymplecticForm F u v) : ω.Invariant J :=
  (ω.invariant_iff J).2 fun x y ↦ by
    obtain ⟨u, rfl⟩ := hsurj x
    obtain ⟨v, rfl⟩ := hsurj y
    rw [← hΦ₀, ← hΦ₀, hω, hω]
    simpa only [AlmostComplexStructure.ofComplexModule_apply] using
      imInnerSymplecticForm_compatible.invariant_apply u v

end TauCeti.SymplecticForm

end
