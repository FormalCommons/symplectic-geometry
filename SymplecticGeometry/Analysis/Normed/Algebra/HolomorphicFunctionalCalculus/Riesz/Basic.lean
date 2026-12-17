/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Continuity

import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Naturality of Riesz idempotents, and eigenvectors in their range and kernel

For a continuous unital algebra homomorphism `φ` between complex Banach algebras, of any type
with an `AlgHomClass` instance, `φ` maps Tau Ceti's Riesz idempotent `rieszIdempotent a K` to
`rieszIdempotent (φ a) K'` whenever the clopen parts `K` and `K'` of the spectra agree on the
spectrum of `φ a` (`AlgHom.map_rieszIdempotent`). This follows from Tau Ceti's
`AlgHom.map_holomorphicCalculus`.

For an operator `T` on a complex Banach space and a clopen part `K` of its spectrum, an
eigenvector of `T` that the Riesz idempotent `rieszIdempotent T K` fixes has its eigenvalue in `K`
(`ContinuousLinearMap.mem_image_of_rieszIdempotent_apply_eq_self`). This follows from Tau Ceti's
`isUnit_sub_mul_rieszIdempotent_add_iff`. For the part `spectrumBallClopens T μ r` of the spectrum
inside a circle, an eigenvector in the range of the idempotent has its eigenvalue in the open disc
(`ContinuousLinearMap.eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_self`), and, when
the circle misses the spectrum, one in its kernel has its eigenvalue outside the closed disc
(`ContinuousLinearMap.eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_zero`).

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995, §I.5.3.
* J. B. Conway, *A Course in Functional Analysis*, second edition, VII.4.
-/

public section

open Metric Set TauCeti TopologicalSpace

namespace AlgHom

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormedRing B]
  [NormedAlgebra ℂ B] [CompleteSpace B]

/-- A continuous unital algebra homomorphism `φ` maps the Riesz idempotent of a clopen part `K`
of the spectrum of `a` to that of a clopen part `K'` of the spectrum of `φ a`, as soon as `K'` is
the trace of `K` on the spectrum of `φ a`. -/
theorem map_rieszIdempotent {F : Type*} [FunLike F A B] [AlgHomClass F ℂ A B] (φ : F)
    (hφ : Continuous φ) {a : A} (K : Clopens (spectrum ℂ a))
    (K' : Clopens (spectrum ℂ (φ a)))
    (hK : ∀ (x : ℂ) (hx : x ∈ spectrum ℂ (φ a)),
      (⟨x, hx⟩ : spectrum ℂ (φ a)) ∈ K' ↔
        (⟨x, AlgHom.spectrum_apply_subset φ a hx⟩ : spectrum ℂ a) ∈ K) :
    φ (rieszIdempotent a K) = rieszIdempotent (φ a) K' := by
  rw [rieszIdempotent_def, rieszIdempotent_def, map_holomorphicCalculus φ hφ,
    holomorphicGerms.eq_indicator_of_isIdempotentElem
      ((holomorphicGerms.isIdempotentElem_indicator K).map _) (K := K')]
  intro x hx
  rw [holomorphicGerms.eval_restrict, holomorphicGerms.eval_indicator_eq_one_iff, hK]

end AlgHom

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- If a vector `v` in the range of the Riesz idempotent of a clopen part `K` of the spectrum of
`T` is an eigenvector of `T` for the eigenvalue `μ`, then `μ` lies in `K`. -/
theorem mem_image_of_rieszIdempotent_apply_eq_self {T : E →L[ℂ] E}
    (K : Clopens (spectrum ℂ T)) {v : E} (hv : v ≠ 0) (hP : rieszIdempotent T K v = v) {μ : ℂ}
    (hT : T v = μ • v) : μ ∈ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ) := by
  by_contra hμ
  obtain ⟨u, hu⟩ := (isUnit_sub_mul_rieszIdempotent_add_iff T K μ).mpr hμ
  refine hv ?_
  have h0 : (↑u : E →L[ℂ] E) v = 0 := by
    rw [hu]
    simp [hP, hT, Algebra.algebraMap_eq_smul_one]
  have h1 := congrArg (↑u⁻¹ : E →L[ℂ] E) h0
  rwa [units_inv_apply_apply, map_zero] at h1

/-- No nonzero vector in the range of the Riesz idempotent of the part of the spectrum of `T`
inside the circle `sphere μ r` is an eigenvector of `T` for an eigenvalue `w` with
`r ≤ dist w μ`. -/
theorem eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_self {T : E →L[ℂ] E} {μ : ℂ}
    {r : ℝ} {v : E} (hP : rieszIdempotent T (spectrumBallClopens T μ r) v = v) {w : ℂ}
    (hw : r ≤ dist w μ) (hT : T v = w • v) : v = 0 := by
  by_cases h : Disjoint (sphere μ r) (spectrum ℂ T)
  · by_contra hv
    obtain ⟨z, hz, rfl⟩ := mem_image_of_rieszIdempotent_apply_eq_self _ hv hP hT
    exact (((mem_spectrumBallClopens h).1 hz).trans_le hw).false
  · simpa [spectrumBallClopens_eq_bot_of_not_disjoint h, eq_comm] using hP

/-- If the circle `sphere μ r` misses the spectrum of `T`, no nonzero vector in the kernel of the
Riesz idempotent of the part of the spectrum inside it is an eigenvector of `T` for an eigenvalue
`w` with `dist w μ ≤ r`. -/
theorem eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_zero {T : E →L[ℂ] E} {μ : ℂ}
    {r : ℝ} (h : Disjoint (sphere μ r) (spectrum ℂ T)) {v : E}
    (hP : rieszIdempotent T (spectrumBallClopens T μ r) v = 0) {w : ℂ} (hw : dist w μ ≤ r)
    (hT : T v = w • v) : v = 0 := by
  by_contra hv
  have hP' : rieszIdempotent T (spectrumBallClopens T μ r)ᶜ v = v := by
    rw [rieszIdempotent_compl]
    simp [hP]
  obtain ⟨z, hz, rfl⟩ := mem_image_of_rieszIdempotent_apply_eq_self _ hv hP' hT
  have hz' : ¬dist (z : ℂ) μ < r := by
    simpa [mem_spectrumBallClopens h] using hz
  exact disjoint_right.1 h z.property (mem_sphere.2 (le_antisymm hw (not_lt.mp hz')))

end ContinuousLinearMap

end
