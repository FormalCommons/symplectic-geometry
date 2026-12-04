/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The Liouville field of a sum that changes only to second order

Let `M` be a complex manifold, `J` its complex structure, and for a smooth real function `f` let
`ω_f = d(-df ∘ J)` and `X_f = dCLiouvilleField f` its Liouville field. This file shows that
adding to `φ₁` a weighted sum `∑ ρᵢ qᵢ` of corrections `qᵢ` that vanish to first order at `x`,
when `x` lies in the closed support of `ρᵢ`, keeps strict plurisubharmonicity and the Liouville
field at `x`, as soon as each `φ₁ + qᵢ` with `ρᵢ(x) > 0`, and `φ₁` itself where the weights sum
to less than `1`, have them.

At `x` the sum has the differential of `φ₁`, by `mvfderiv_mul_eq_zero_of_mem_tsupport_imp`, and
its Levi form is `(1 - ∑ ρᵢ(x)) L_φ₁ + ∑ ρᵢ(x) L_(φ₁ + qᵢ)`, by
`TauCeti.manifoldLeviForm_mul_of_mem_tsupport_imp` for each term. A convex combination of
positive Levi forms is positive. The identity `ω_f(v, J w) = 4 Re L_f(v, w)`
(`mextDerivₗ_covectorComplexStructure_apply_toEndomorphism`) and its consequence
`4 Re L_f(X_f, w) = df(w)` (`four_mul_re_manifoldLeviForm_dCLiouvilleField`) for the pieces then
give `ω(v, J w) = dφ₁(w)` for the sum, so that `dCLiouvilleField_eq_of_forall` gives its field.

This is the step of the proof of Cieliebak–Eliashberg, Lemma 8.7, that glues local Stein germs
with a partition of unity.

## Main results

* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_add_sum_mul_and_dCLiouvilleField_eq`:
  the sum `φ₁ + ∑ ρᵢ qᵢ` is strictly plurisubharmonic at `x` with Liouville field `v`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 8.7
-/

public section

noncomputable section

open Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **The Liouville field of a sum that changes only to second order.** Let `ρᵢ` be smooth
weights with `ρᵢ(x) ≥ 0` and `∑ ρᵢ(x) ≤ 1`, and `qᵢ` smooth functions that vanish with their
differentials at `x` whenever `x` lies in the closed support (`tsupport`) of `ρᵢ`. Suppose that
`φ₁ + qᵢ`, for each `i` with `ρᵢ(x) > 0`, and `φ₁` itself if `∑ ρᵢ(x) < 1`, are strictly
plurisubharmonic at `x` with Liouville field `v` there. Then so is `φ₁ + ∑ ρᵢ qᵢ`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_add_sum_mul_and_dCLiouvilleField_eq
    {α : Type*} {s : Finset α} {φ₁ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {ρ q : α → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {x : M} {v : TangentSpace 𝓘(ℝ, E) x}
    (hρ : ∀ i ∈ s, 0 ≤ ρ i x) (hρ1 : ∑ i ∈ s, ρ i x ≤ 1)
    (hq : ∀ i ∈ s, x ∈ tsupport (ρ i) → q i x = 0 ∧ mvfderiv 𝓘(ℝ, E) (q i) x = 0)
    (h₁ : ∑ i ∈ s, ρ i x < 1 →
      IsManifoldStrictlyPlurisubharmonicAt E φ₁ x ∧ dCLiouvilleField φ₁ x = v)
    (hi : ∀ i ∈ s, 0 < ρ i x →
      IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + q i) x ∧ dCLiouvilleField (φ₁ + q i) x = v) :
    IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + ∑ i ∈ s, ρ i * q i) x ∧
      dCLiouvilleField (φ₁ + ∑ i ∈ s, ρ i * q i) x = v := by
  have hC (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x :=
    f.contMDiff.contMDiffAt.of_le (by simp)
  have hD (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x :=
    f.contMDiff.mdifferentiableAt (by simp)
  -- The Levi form of the sum is the convex combination of those of the pieces.
  have hre (a b : E) : (manifoldLeviForm E (φ₁ + ∑ i ∈ s, ρ i * q i) x a b).re =
      (1 - ∑ i ∈ s, ρ i x) * (manifoldLeviForm E φ₁ x a b).re +
        ∑ i ∈ s, ρ i x * (manifoldLeviForm E (φ₁ + q i) x a b).re := by
    rw [ContMDiffMap.coe_add, manifoldLeviForm_add (hC _) (hC _), ContMDiffMap.coe_sum,
      manifoldLeviForm_sum s fun i _ ↦ hC _,
      Finset.sum_congr rfl fun i hi ↦ by
        rw [ContMDiffMap.coe_mul, manifoldLeviForm_mul_of_mem_tsupport_imp (hC _) (hC _) (hq i hi)]]
    simp only [ContMDiffMap.coe_add, manifoldLeviForm_add (hC _) (hC _), LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, Complex.add_re,
      Complex.re_sum, smul_eq_mul,
      Complex.re_ofReal_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  -- The sum has the differential of `φ₁` at `x`, and so does each `φ₁ + qᵢ` with `ρᵢ(x) > 0`.
  have hd : mvfderiv 𝓘(ℝ, E) (φ₁ + ∑ i ∈ s, ρ i * q i) x = mvfderiv 𝓘(ℝ, E) φ₁ x := by
    rw [ContMDiffMap.coe_add, mvfderiv_add (hD _) (hD _), ContMDiffMap.coe_sum,
      Finset.sum_fn, mvfderiv_fun_sum fun i _ ↦ hD (ρ i * q i),
      Finset.sum_eq_zero fun i hi ↦ by
        rw [ContMDiffMap.coe_mul]
        exact mvfderiv_mul_eq_zero_of_mem_tsupport_imp (hD _) (hD _) (hq i hi), add_zero]
  have hdi (i : α) (hi : i ∈ s) (hpos : 0 < ρ i x) :
      mvfderiv 𝓘(ℝ, E) (φ₁ + q i) x = mvfderiv 𝓘(ℝ, E) φ₁ x := by
    rw [ContMDiffMap.coe_add, mvfderiv_add (hD _) (hD _),
      (hq i hi (subset_tsupport _ hpos.ne')).2, add_zero]
  -- A weighted term `c * a` is nonnegative when `a > 0` wherever `c > 0`.
  have hnn {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < c → 0 < a) : 0 ≤ c * a := by
    rcases hc.eq_or_lt with rfl | hc
    · simp
    · exact (mul_pos hc (ha hc)).le
  have hS : 0 ≤ 1 - ∑ i ∈ s, ρ i x := sub_nonneg.2 hρ1
  have hpsh : IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + ∑ i ∈ s, ρ i * q i) x := by
    rw [isManifoldStrictlyPlurisubharmonicAt_iff]
    intro a ha
    rw [hre]
    have h₁' : 0 < 1 - ∑ i ∈ s, ρ i x → 0 < (manifoldLeviForm E φ₁ x a a).re := fun h ↦
      isManifoldStrictlyPlurisubharmonicAt_iff.1 (h₁ (sub_pos.1 h)).1 a ha
    have hi' (i : α) (hi' : i ∈ s) : 0 < ρ i x → 0 < (manifoldLeviForm E (φ₁ + q i) x a a).re :=
      fun h ↦ isManifoldStrictlyPlurisubharmonicAt_iff.1 (hi i hi' h).1 a ha
    rcases hρ1.lt_or_eq with hlt | heq
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) (h₁' (sub_pos.2 hlt)))
        (Finset.sum_nonneg fun i hi ↦ hnn (hρ i hi) (hi' i hi))
    · -- The weights sum to `1`, so one of them is positive.
      obtain ⟨j, hj, hjpos⟩ : ∃ j ∈ s, 0 < ρ j x :=
        Finset.exists_lt_of_sum_lt (f := fun _ ↦ (0 : ℝ)) (by simp [heq])
      exact add_pos_of_nonneg_of_pos (hnn hS h₁')
        (Finset.sum_pos' (fun i hi ↦ hnn (hρ i hi) (hi' i hi))
          ⟨j, hj, mul_pos hjpos (hi' j hj hjpos)⟩)
  refine ⟨hpsh, dCLiouvilleField_eq_of_forall hpsh fun w ↦ ?_⟩
  -- A piece of positive weight with field `v` has `4 Re L(v, w) = dφ₁(w)`.
  have hw {c : ℝ} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hc : 0 ≤ c)
      (hf : 0 < c → IsManifoldStrictlyPlurisubharmonicAt E f x ∧ dCLiouvilleField f x = v ∧
        mvfderiv 𝓘(ℝ, E) f x = mvfderiv 𝓘(ℝ, E) φ₁ x) :
      c * (4 * (manifoldLeviForm E f x v w).re) = c * mvfderiv 𝓘(ℝ, E) φ₁ x w := by
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_mul, zero_mul]
    obtain ⟨hpshf, hvf, hdf⟩ := hf hc
    rw [← hvf, four_mul_re_manifoldLeviForm_dCLiouvilleField hpshf, hdf]
  rw [mextDerivₗ_covectorComplexStructure_apply_toEndomorphism, hre v w, hd, mul_add,
    Finset.mul_sum]
  simp_rw [← mul_assoc, mul_comm (4 : ℝ), mul_assoc]
  rw [hw hS fun h ↦ ⟨(h₁ (sub_pos.1 h)).1, (h₁ (sub_pos.1 h)).2, rfl⟩,
    Finset.sum_congr rfl fun i hs ↦ hw (hρ i hs) fun h ↦ ⟨(hi i hs h).1, (hi i hs h).2, hdi i hs h⟩,
    ← Finset.sum_mul]
  ring

end SymplecticGeometry

end
