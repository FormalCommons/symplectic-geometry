/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hermitian
public import TauCeti.Geometry.Symplectic.TameMetric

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
* `TauCeti.SymplecticForm.Compatible.im_hermitianCore_inner` and
  `TauCeti.SymplecticForm.Compatible.tames_hermitianCore`: for a compatible pair its imaginary
  part is `ω`, and it is Tau Ceti's `TauCeti.SymplecticForm.Compatible.hermitianCore`.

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
  refine .of_tames ((invariant_iff _ _).2 fun v w ↦ ?_) fun v hv ↦ ?_
  · have e₁ := ω.apply_neg (-v) w
    have e₂ := ω.neg_eq (-v) w
    have e₃ := ω.apply_neg w v
    have e₄ := ω.neg_eq w v
    rw [invariantPart_apply, invariantPart_apply, AlmostComplexStructure.apply_apply,
      AlmostComplexStructure.apply_apply]
    linarith
  · rw [invariantPart_apply_apply_self]
    exact h v hv

/-- A `J`-invariant form that tames `J` is its own `J`-invariant part. -/
theorem invariantPart_eq_self (h : ω.Tames J) (hinv : ω.Invariant J) : h.invariantPart = ω := by
  refine toBilinForm_injective (LinearMap.ext₂ fun v w ↦ ?_)
  -- The coercion of a symplectic form to a function is its `toBilinForm`.
  change h.invariantPart v w = ω v w
  rw [invariantPart_apply, hinv.apply]
  ring

/-- The Hermitian product of a pair `(ω, J)` such that `ω` tames `J`, as an
`InnerProductSpace.Core ℂ V` for the complex structure `J.complexModule`: it is conjugate
symmetric, conjugate linear in its first argument, complex linear in its second, and positive
definite. It is the Hermitian product `Compatible.hermitianCore` of the compatible pair formed by
`J` and the `J`-invariant part of `ω`. -/
@[irreducible]
noncomputable def hermitianCore (h : ω.Tames J) :
    letI := J.complexModule
    InnerProductSpace.Core ℂ V :=
  h.compatible_invariantPart.hermitianCore

/-- `Tames.hermitianCore` is `Compatible.hermitianCore` for the `J`-invariant part of `ω`. -/
lemma hermitianCore_def (h : ω.Tames J) :
    h.hermitianCore = h.compatible_invariantPart.hermitianCore := by
  rw [hermitianCore]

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

end Tames

namespace Compatible

/-- For a compatible pair, the Hermitian product of the tame pair is Tau Ceti's Hermitian product
`Compatible.hermitianCore`. -/
theorem tames_hermitianCore (h : ω.Compatible J) : h.tames.hermitianCore = h.hermitianCore := by
  have key : ∀ {ω₁ ω₂ : SymplecticForm V} (h₁ : ω₁.Compatible J) (h₂ : ω₂.Compatible J),
      ω₁ = ω₂ → h₁.hermitianCore = h₂.hermitianCore := by
    rintro _ _ _ _ rfl
    rfl
  rw [Tames.hermitianCore_def]
  exact key _ _ (h.tames.invariantPart_eq_self h.invariant)

/-- For a compatible pair, the imaginary part of the Hermitian product of the tame pair is
`ω`. -/
lemma im_hermitianCore_inner (h : ω.Compatible J) (v w : V) :
    letI := J.complexModule
    (@inner ℂ V h.tames.hermitianCore.toInner v w).im = ω v w := by
  rw [Tames.im_hermitianCore_inner, h.tames.invariantPart_eq_self h.invariant]

end Compatible

end TauCeti.SymplecticForm

end
