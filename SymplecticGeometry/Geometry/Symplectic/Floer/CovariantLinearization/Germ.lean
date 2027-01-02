/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
import all TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# The Floer linearization at a point depends only on germs

Tau Ceti's covariant linearization `D_u ξ` of the Floer operator
(`TauCeti.SmoothTwoForm.floerLinearization`) at a point `z` of the `(s, t)`-plane is built from
the covariant derivatives of `ξ` along the two coordinate curves through `z`, the velocity of `u`
along the `t`-curve, and the values of `u`, `ξ` and the Floer data at `z`. So it depends only on
the germs of `u` and `ξ` at `z`. Tau Ceti's `floerLinearization_congr_of_eventuallyEq` and
`floerFrameCoeff_congr` let the field or the frame change near `z` but keep the map `u` fixed.
This file lets the map change too. The field `ξ` lives over `u` and `ξ'` over `u'`, so the two
are compared through `HEq`, pointwise near `z`; the values of the two linearizations at `z` are
then `HEq` too. For frames `Φ` along `u` and `Φ'` along `u'`, the zeroth-order coefficients
`TauCeti.SmoothTwoForm.floerFrameCoeff` lie in `F →L[ℝ] F` for both, and are equal.

## Proof

The argument follows Tau Ceti's `floerLinearization_congr_of_eventuallyEq`, which keeps the map
fixed. The covariant derivatives along the coordinate curves agree by Tau Ceti's
`CovariantDerivative.alongCurve_congr_heq`, the velocities by
`Filter.EventuallyEq.curveVelocity_eq`, and the remaining terms are evaluated at `u z = u' z`.
For the frame coefficient, the argument is that of Tau Ceti's `floerFrameCoeff_congr`, on the
vectors of the basis `Module.finBasis ℝ F`; it unfolds `floerFrameCoeff`, whose body Tau Ceti does
not expose, hence the `import all` of its file.

## Main results

* `TauCeti.SmoothTwoForm.floerLinearization_heq_of_eventuallyEq`: `D_u ξ` and `D_{u'} ξ'` agree
  at `z`, as `HEq`, when `u`, `u'` and `ξ`, `ξ'` agree near `z`.
* `TauCeti.SmoothTwoForm.floerFrameCoeff_eq_of_eventuallyEq`: the zeroth-order coefficients in
  frames `Φ` along `u` and `Φ'` along `u'` agree at `z` when `u`, `u'` and `Φ`, `Φ'` agree near
  `z`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1.
-/

public section

open Bundle CovariantDerivative Filter TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
  (Ks Kt : ℝ × ℝ → M → ℝ)

/-- **The linearization at a point depends only on the germs of the map and the field.** Let
`u` and `u'` agree near `z`, and let the fields `ξ` along `u` and `ξ'` along `u'` agree near `z`,
as `HEq` since they lie over the points `u w` and `u' w`. Then `D_u ξ` and `D_{u'} ξ'` agree at
`z`, as `HEq`. -/
theorem floerLinearization_heq_of_eventuallyEq {u u' : ℝ × ℝ → M}
    {ξ : ∀ w, TangentSpace I (u w)} {ξ' : ∀ w, TangentSpace I (u' w)} {z : ℝ × ℝ}
    (hu : u =ᶠ[𝓝 z] u') (hξ : ∀ᶠ w in 𝓝 z, HEq (ξ w) (ξ' w)) :
    HEq (ω.floerLinearization cov J Ks Kt u ξ z) (ω.floerLinearization cov J Ks Kt u' ξ' z) := by
  have hs : Tendsto (fun s : ℝ ↦ (s, z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
  have ht : Tendsto (fun t : ℝ ↦ (z.1, t)) (𝓝 z.2) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  have hA := alongCurve_congr_heq cov (fun s ↦ ξ (s, z.2)) (δ := fun s ↦ u' (s, z.2))
    (W := fun s ↦ ξ' (s, z.2)) (hs.eventually hu) (hs.eventually hξ)
  have hB := alongCurve_congr_heq cov (fun t ↦ ξ (z.1, t)) (δ := fun t ↦ u' (z.1, t))
    (W := fun t ↦ ξ' (z.1, t)) (ht.eventually hu) (ht.eventually hξ)
  have hc : curveVelocity I (fun t ↦ u (z.1, t)) z.2 = curveVelocity I (fun t ↦ u' (z.1, t)) z.2 :=
    Filter.EventuallyEq.curveVelocity_eq (ht.eventually hu)
  -- All the terms are read at the point `u z = u' z`.
  have key {x x' : M} (h : x = x') {A B v c : TangentSpace I x}
      {A' B' v' c' : TangentSpace I x'} (hA : HEq A A') (hB : HEq B B') (hv : HEq v v')
      (hc : HEq c c') :
      HEq (A - cov (ω.hamiltonianVectorField (Ks z)) x v +
          cov.hom cov (J z) x v (c - ω.hamiltonianVectorField (Kt z) x) +
          J z x (B - cov (ω.hamiltonianVectorField (Kt z)) x v))
        (A' - cov (ω.hamiltonianVectorField (Ks z)) x' v' +
          cov.hom cov (J z) x' v' (c' - ω.hamiltonianVectorField (Kt z) x') +
          J z x' (B' - cov (ω.hamiltonianVectorField (Kt z)) x' v')) := by
    subst h
    cases hA
    cases hB
    cases hv
    cases hc
    rfl
  rw [floerLinearization_def, floerLinearization_def]
  exact key hu.eq_of_nhds hA hB hξ.self_of_nhds (heq_of_eq hc)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The coefficient in a frame at a point depends only on the germs of the map and the frame.**
Let `u` and `u'` agree near `z`, and let the frames `Φ` along `u` and `Φ'` along `u'` agree near
`z`, as `HEq` since they take values over the points `u w` and `u' w`. Then the zeroth-order
coefficients of the linearizations in the two frames are equal at `z`. -/
theorem floerFrameCoeff_eq_of_eventuallyEq {u u' : ℝ × ℝ → M}
    {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)} {Φ' : ∀ w, F →L[ℝ] TangentSpace I (u' w)}
    {z : ℝ × ℝ} (hu : u =ᶠ[𝓝 z] u') (hΦ : ∀ᶠ w in 𝓝 z, HEq (Φ w) (Φ' w)) :
    ω.floerFrameCoeff cov J Ks Kt u Φ z = ω.floerFrameCoeff cov J Ks Kt u' Φ' z := by
  -- Frames over equal points agree on each vector, and so do their inverses.
  have happly {x x' : M} (h : x = x') {f : F →L[ℝ] TangentSpace I x}
      {f' : F →L[ℝ] TangentSpace I x'} (hf : HEq f f') (a : F) : HEq (f a) (f' a) := by
    subst h
    cases hf
    rfl
  have hinv {x x' : M} (h : x = x') {f : F →L[ℝ] TangentSpace I x}
      {f' : F →L[ℝ] TangentSpace I x'} (hf : HEq f f') {D : TangentSpace I x}
      {D' : TangentSpace I x'} (hD : HEq D D') : f.inverse D = f'.inverse D' := by
    subst h
    cases hf
    cases hD
    rfl
  have h (a : F) : (Φ z).inverse (ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w a) z) =
      (Φ' z).inverse (ω.floerLinearization cov J Ks Kt u' (fun w ↦ Φ' w a) z) :=
    hinv hu.eq_of_nhds hΦ.self_of_nhds
      (ω.floerLinearization_heq_of_eventuallyEq cov J Ks Kt hu
        ((hu.and hΦ).mono fun w hw ↦ happly hw.1 hw.2 a))
  simp only [floerFrameCoeff, h]

end TauCeti.SmoothTwoForm

end
