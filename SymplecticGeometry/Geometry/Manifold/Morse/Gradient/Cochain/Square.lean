/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.Coboundary
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.Ends

/-!
# The Morse coboundary squares to zero

Let `f` be a Morse function of class `C³` on a compact boundaryless manifold `M` modelled on a
finite-dimensional real space `E`, and `g` a smooth Riemannian metric for which the negative
gradient of `f` is Morse–Smale. This file proves that the Morse coboundary
`SymplecticGeometry.morseCoboundary g hf R` of the cochains on the orientation lines of the
critical points squares to zero, and so does the unary operation
`SymplecticGeometry.morseUnaryAt g hf R`, and builds the two cochain complexes that they give.

The coefficient of `r` in `δ (δ c)` at `p`, for `ind p = ind r + 2`, is the sum over the critical
points `q` with `ind q = ind r + 1` and the pairs of rigid trajectories from `p` to `q` and from
`q` to `r` of the products of Mescher's signs. By
`SymplecticGeometry.mescherSign_eq_neg_one_pow_mul_weberSign` each such product is the product of
Weber's signs times a sign that depends only on `ind r` and the dimension `n`, and the sum of the
products of Weber's signs vanishes by
`SymplecticGeometry.IsMorseSmaleGradient.sum_weberSign_mul_weberSign_eq_zero`
(`Morse/Gradient/Cochain/Ends.lean`). The signs of `μ¹` in two consecutive degrees `k` and
`k + 1` multiply to `(-1) ^ n`, a constant, so `μ¹ ∘ μ¹` vanishes with `δ ∘ δ`.

## Main results

* `SymplecticGeometry.IsMorseSmaleGradient.sum_mescherSign_mul_mescherSign_eq_zero`: the sum of
  the products of Mescher's signs over the broken trajectories of index two vanishes.
* `SymplecticGeometry.IsMorseSmaleGradient.morseCoboundary_comp_morseCoboundary`: `δ ∘ δ = 0` on
  all cochains.
* `SymplecticGeometry.IsMorseSmaleGradient.morseCoboundaryAt_comp_morseCoboundaryAt`: the same
  from degree `k` to degree `k + 2`.
* `SymplecticGeometry.IsMorseSmaleGradient.morseUnaryAt_comp_morseUnaryAt`: `μ¹ ∘ μ¹ = 0`.
* `SymplecticGeometry.IsMorseSmaleGradient.morseCochainComplex` and
  `SymplecticGeometry.IsMorseSmaleGradient.morseUnaryCochainComplex`: the cochain complexes of the
  cochains of each degree with the graded coboundary and with the unary operation, graded by `ℕ`;
  they vanish above the dimension of `M`
  (`SymplecticGeometry.IsMorseSmaleGradient.isZero_morseCochainComplex_X_of_finrank_lt`).

## Implementation notes

The complexes are built, with their `_X` and `_d` lemmas and the vanishing above the dimension, as
Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex` is
(`TauCeti/Geometry/Manifold/Morse/Boundary/SignedCochainComplex.lean`), and
`SymplecticGeometry.IsMorseSmaleGradient.isZero_morseCochainComplex_X_of_finrank_lt` is proved
as `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isZero_signedMorseCochainComplex_X_of_finrank_lt`
is.

## References

* [S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures on Morse cochain
  complexes*, arXiv:1611.07916][Mescher2016], Appendix A.1 (the orientations and the count) and
  Theorem 5.26.
* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], Theorems 3.8, 3.9 and 3.11 and Proposition 4.4.
-/

public section

open Bundle Set TauCeti Module CategoryTheory Limits
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace IsMorseSmaleGradient

/-- **Mescher's signs cancel over the broken index-two trajectories.** Let the negative gradient of
a Morse function `f` (of class `C³`) for `g` be Morse–Smale, let `p` and `r` be critical points
with `ind p = ind r + 2`, and let `o s` be an orientation of the unstable tangent space at each
critical point `s`. Then the sum, over the critical points `q` with `ind q = ind r + 1`, the points
`u` of the middle-level slice of trajectories from `p` to `q` and the points `v` of that from `q`
to `r`, of `mescherSign (o p) (o q) u * mescherSign (o q) (o r) v` is zero. -/
theorem sum_mescherSign_mul_mescherSign_eq_zero (h : IsMorseSmaleGradient g f)
    (hmorse : IsMorse 𝓘(ℝ, E) f) {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}
    (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) (p r : criticalPoints 𝓘(ℝ, E) f)
    (o : (s : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf s) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f s)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 2) :
    ∑ᶠ q : {q : criticalPoints 𝓘(ℝ, E) f //
        manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1},
      ∑ᶠ u : negGradientTrajectorySlice g hf p q, ∑ᶠ v : negGradientTrajectorySlice g hf q r,
        mescherSign g hf
            (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
            (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.val.property)
            (o p) (o q.val) (by rw [hk, q.property])
            (negGradientTrajectorySlice_subset g hf _ _ u.property) *
          mescherSign g hf
            (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.val.property)
            (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints r.property)
            (o q.val) (o r) q.property
            (negGradientTrajectorySlice_subset g hf _ _ v.property) = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have := hmorse.finite_criticalPoints.to_subtype
  -- Every product of Mescher's signs is the product of Weber's signs times `ε`.
  set ε : ℤ := (-1) ^ ((manifoldMorseIndex 𝓘(ℝ, E) f r + 1) *
      (finrank ℝ E - (manifoldMorseIndex 𝓘(ℝ, E) f r + 1))) *
    (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f r * (finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f r))
  rw [← mul_zero ε, ← h.sum_weberSign_mul_weberSign_eq_zero hmorse rfl hf₃ p r o hk,
    mul_finsum]
  refine finsum_congr fun q ↦ ?_
  have hpq := h.finite_negGradientTrajectorySlice hf hmorse (p := p) (q := q)
    (by rw [hk, q.property])
  have hqr := h.finite_negGradientTrajectorySlice hf hmorse (p := q) (q := r) q.property
  have := hpq.to_subtype
  have := hqr.to_subtype
  rw [mul_finsum]
  refine finsum_congr fun u ↦ ?_
  rw [mul_finsum]
  refine finsum_congr fun v ↦ ?_
  have hq : ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q *
      (finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f q))) =
      (-1) ^ ((manifoldMorseIndex 𝓘(ℝ, E) f r + 1) *
        (finrank ℝ E - (manifoldMorseIndex 𝓘(ℝ, E) f r + 1))) := by
    rw [q.property]
  rw [mescherSign_eq_neg_one_pow_mul_weberSign, mescherSign_eq_neg_one_pow_mul_weberSign, hq]
  ring

end IsMorseSmaleGradient

section Coboundary

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {R : Type*} [Ring R]

variable (g hf) in
/-- The entry of the Morse coboundary, in orientations `o` chosen at the critical points, from `q`
to `p`: the sum of Mescher's signs of the rigid trajectories from `p` to `q` when
`ind p = ind q + 1`, and `0` otherwise. -/
private noncomputable def coboundaryEntry (hm : IsMorse 𝓘(ℝ, E) f)
    (o : (s : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf s) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f s)))
    (p q : criticalPoints 𝓘(ℝ, E) f) : ℤ :=
  if hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 then
    ∑ᶠ z : negGradientTrajectorySlice g hf p q,
      mescherSign g hf (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
        (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property) (o p) (o q) hpq
        (negGradientTrajectorySlice_subset g hf _ _ z.property)
  else 0

/-- The coboundary of `c`, evaluated at `o p`, is the sum over the critical points `q` of the
entries from `q` to `p` times `c q` evaluated at `o q`. -/
private theorem morseCoboundary_apply_apply (h : IsMorseSmaleGradient g f)
    (hm : IsMorse 𝓘(ℝ, E) f)
    (o : (s : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf s) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f s)))
    (c : morseCochains g hf R) (p : criticalPoints 𝓘(ℝ, E) f) :
    (morseCoboundary g hf R c p : _ → R) (o p) =
      ∑ᶠ q, coboundaryEntry g hf hm o p q • (c q : _ → R) (o q) := by
  classical
  have := hm.finite_criticalPoints.to_subtype
  let : Fintype (criticalPoints 𝓘(ℝ, E) f) := Fintype.ofFinite _
  rw [morseCoboundary_def, LinearMap.pi_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    Submodule.coe_sum, Finset.sum_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.proj_apply]
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have hS := h.finite_negGradientTrajectorySlice hf hm hpq
    have := hS.to_subtype
    let : Fintype (negGradientTrajectorySlice g hf p q) := Fintype.ofFinite _
    rw [coboundaryEntry, dite_eq_left hpq, finsum_mem_eq_finite_toFinset_sum _ hS,
      LinearMap.sum_apply,
      Submodule.coe_sum, Finset.sum_apply,
      Finset.sum_subtype (p := (· ∈ negGradientTrajectorySlice g hf p q)) _
        fun z ↦ hS.mem_toFinset, finsum_eq_sum_of_fintype, Finset.sum_smul]
    exact Finset.sum_congr rfl fun z _ ↦ trajectoryLineMap_apply hf _ _ _ _ _ _ _
  · rw [coboundaryEntry, dite_eq_right hpq, finsum_mem_trajectoryLineMap_of_ne hpq, zero_smul,
      LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]

/-- The entry from `q` to `p` vanishes unless `ind p = ind q + 1`. -/
private theorem coboundaryEntry_of_ne (hm : IsMorse 𝓘(ℝ, E) f)
    (o : (s : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf s) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f s)))
    {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    coboundaryEntry g hf hm o p q = 0 :=
  dite_eq_right hpq

/-- The entries of the coboundary compose to zero. -/
private theorem sum_coboundaryEntry_mul_coboundaryEntry (h : IsMorseSmaleGradient g f)
    (hm : IsMorse 𝓘(ℝ, E) f) (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f)
    (o : (s : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf s) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f s)))
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (p r : criticalPoints 𝓘(ℝ, E) f) :
    ∑ q, coboundaryEntry g hf hm o p q * coboundaryEntry g hf hm o q r = 0 := by
  classical
  by_cases hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 2
  · -- Only the critical points `q` with `ind q = ind r + 1` contribute.
    rw [← Finset.sum_filter_of_ne (p := fun q : criticalPoints 𝓘(ℝ, E) f ↦
        manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
        fun q _ hq ↦ by_contra fun hqr ↦ hq (by rw [coboundaryEntry_of_ne hm o hqr, mul_zero]),
      Finset.sum_subtype (p := fun q : criticalPoints 𝓘(ℝ, E) f ↦
        manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1) _ fun q ↦ by simp,
      ← finsum_eq_sum_of_fintype,
      ← h.sum_mescherSign_mul_mescherSign_eq_zero hm hf₃ p r o hk]
    refine finsum_congr fun q ↦ ?_
    rw [coboundaryEntry, dite_eq_left (by rw [hk, q.property]), coboundaryEntry,
      dite_eq_left q.property,
      finsum_mul]
    exact finsum_congr fun u ↦ mul_finsum _ _
  · refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
    · by_cases hqr : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1
      · exact (hk (by omega)).elim
      · rw [coboundaryEntry_of_ne hm o hqr, mul_zero]
    · rw [coboundaryEntry_of_ne hm o hpq, zero_mul]

namespace IsMorseSmaleGradient

/-- **The Morse coboundary squares to zero.** For a Morse function `f` of class `C³` whose
negative gradient for `g` is Morse–Smale, the coboundary of the Morse cochains composed with
itself is zero. -/
theorem morseCoboundary_comp_morseCoboundary (h : IsMorseSmaleGradient g f)
    (hm : IsMorse 𝓘(ℝ, E) f) (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) :
    morseCoboundary g hf R ∘ₗ morseCoboundary g hf R = 0 := by
  classical
  have := hm.finite_criticalPoints.to_subtype
  let : Fintype (criticalPoints 𝓘(ℝ, E) f) := Fintype.ofFinite _
  have hnd (s : criticalPoints 𝓘(ℝ, E) f) :=
    card_fin_manifoldMorseIndex_eq_finrank_unstableTangent (g := g) (hf := hf)
      (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints s.property)
  -- Evaluate at some orientations of the unstable tangent spaces.
  let o : (s : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf s) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f s)) :=
    fun s ↦ (Orientation.nonempty_of_card_eq_finrank (hnd s)).some
  refine LinearMap.ext fun c ↦ funext fun p ↦ orientationLine_ext (hnd p) (o p) ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply, morseCoboundary_apply_apply h hm o]
  simp_rw [morseCoboundary_apply_apply h hm o, finsum_eq_sum_of_fintype, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [← Finset.sum_smul, sum_coboundaryEntry_mul_coboundaryEntry h hm hf₃ o p r, zero_smul]

/-- **The graded Morse coboundary squares to zero.** For a Morse function `f` of class `C³` whose
negative gradient for `g` is Morse–Smale, the coboundary from degree `k` to degree `k + 1`
followed by that from degree `k + 1` to degree `k + 2` is zero.

This is the statement `δ² = 0` of [Mescher2016, Appendix A.1], and the dual of `∂² = 0` in
[Weber2006, Theorem 3.11]. Mescher takes `M` oriented and `f` smooth; here `M` need not be
oriented, and `f` is of class `C³`.

Milestone: *The integral Morse differential squares to zero* (`0BGT2`, `DW9XC@3`), the part
`δ_M² = 0`. -/
theorem morseCoboundaryAt_comp_morseCoboundaryAt (h : IsMorseSmaleGradient g f)
    (hm : IsMorse 𝓘(ℝ, E) f) (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) (k : ℕ) :
    morseCoboundaryAt g hf R (k + 1) ∘ₗ morseCoboundaryAt g hf R k = 0 :=
  LinearMap.ext fun c ↦ Subtype.ext <| by
    rw [LinearMap.comp_apply, coe_morseCoboundaryAt_apply, coe_morseCoboundaryAt_apply,
      ← LinearMap.comp_apply, h.morseCoboundary_comp_morseCoboundary hm hf₃, LinearMap.zero_apply,
      LinearMap.zero_apply, ZeroMemClass.coe_zero]

/-- **The unary operation squares to zero.** For a Morse function `f` of class `C³` whose negative
gradient for `g` is Morse–Smale, the unary operation from degree `k` to degree `k + 1` followed by
that from degree `k + 1` to degree `k + 2` is zero.

Milestone: *The integral Morse differential squares to zero* (`0BGT2`, `DW9XC@3`), the part
`(μ¹)² = 0`. -/
theorem morseUnaryAt_comp_morseUnaryAt (h : IsMorseSmaleGradient g f)
    (hm : IsMorse 𝓘(ℝ, E) f) (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) (k : ℕ) :
    morseUnaryAt g hf R (k + 1) ∘ₗ morseUnaryAt g hf R k = 0 := by
  rw [morseUnaryAt_def, morseUnaryAt_def, LinearMap.smul_comp, LinearMap.comp_smul,
    h.morseCoboundaryAt_comp_morseCoboundaryAt hm hf₃, smul_zero, smul_zero]

variable (hf R)

/-- **The Morse cochain complex.** For a Morse function `f` of class `C³` whose negative gradient
for `g` is Morse–Smale, the cochain complex, graded by `ℕ`, of the Morse cochains of degree `k`
with the graded Morse coboundary.

Milestone: *The integral Morse differential squares to zero* (`0BGT2`, `DW9XC@3`), the complex
of the coboundary `δ_M`. -/
-- The body is exposed so that the terms of the complex compute to the cochains of each degree,
-- which the statements of `morseCochainComplex_X` and `morseCochainComplex_d` need.
@[expose]
noncomputable def morseCochainComplex (h : IsMorseSmaleGradient g f) (hm : IsMorse 𝓘(ℝ, E) f)
    (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of R (morseCochainsAt g hf R k))
    (fun k ↦ ModuleCat.ofHom (morseCoboundaryAt g hf R k)) fun k ↦
      ModuleCat.hom_ext (by
        rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
          h.morseCoboundaryAt_comp_morseCoboundaryAt hm hf₃, ModuleCat.hom_zero])

/-- **The Morse cochain complex of the unary operation.** For a Morse function `f` of class `C³`
whose negative gradient for `g` is Morse–Smale, the cochain complex, graded by `ℕ`, of the Morse
cochains of degree `k` with the unary operation.

Milestone: *The integral Morse differential squares to zero* (`0BGT2`, `DW9XC@3`), the complex
of the unary operation `μ¹`. -/
-- The body is exposed for the statements of `morseUnaryCochainComplex_X` and
-- `morseUnaryCochainComplex_d`, as that of `morseCochainComplex` is.
@[expose]
noncomputable def morseUnaryCochainComplex (h : IsMorseSmaleGradient g f)
    (hm : IsMorse 𝓘(ℝ, E) f) (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of R (morseCochainsAt g hf R k))
    (fun k ↦ ModuleCat.ofHom (morseUnaryAt g hf R k)) fun k ↦
      ModuleCat.hom_ext (by
        rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
          h.morseUnaryAt_comp_morseUnaryAt hm hf₃, ModuleCat.hom_zero])

variable (h : IsMorseSmaleGradient g f) (hm : IsMorse 𝓘(ℝ, E) f)
  (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f)

/-- The term of the Morse cochain complex in degree `k` is the module of cochains of degree `k`. -/
@[simp]
theorem morseCochainComplex_X (k : ℕ) :
    (h.morseCochainComplex hf R hm hf₃).X k = ModuleCat.of R (morseCochainsAt g hf R k) :=
  (rfl)

/-- The differential of the Morse cochain complex from degree `k` to degree `k + 1` is the graded
Morse coboundary. -/
theorem morseCochainComplex_d (k : ℕ) :
    (h.morseCochainComplex hf R hm hf₃).d k (k + 1) =
      ModuleCat.ofHom (morseCoboundaryAt g hf R k) := by
  simp [morseCochainComplex]

/-- The term of the Morse cochain complex of the unary operation in degree `k` is the module of
cochains of degree `k`. -/
@[simp]
theorem morseUnaryCochainComplex_X (k : ℕ) :
    (h.morseUnaryCochainComplex hf R hm hf₃).X k = ModuleCat.of R (morseCochainsAt g hf R k) :=
  (rfl)

/-- The differential of the Morse cochain complex of the unary operation from degree `k` to degree
`k + 1` is the unary operation. -/
theorem morseUnaryCochainComplex_d (k : ℕ) :
    (h.morseUnaryCochainComplex hf R hm hf₃).d k (k + 1) =
      ModuleCat.ofHom (morseUnaryAt g hf R k) := by
  simp [morseUnaryCochainComplex]

/-- The Morse cochain complex vanishes above the dimension of `M`. -/
theorem isZero_morseCochainComplex_X_of_finrank_lt {k : ℕ} (hk : finrank ℝ E < k) :
    IsZero ((h.morseCochainComplex hf R hm hf₃).X k) := by
  rw [morseCochainComplex_X, ModuleCat.isZero_iff_subsingleton]
  exact subsingleton_morseCochainsAt hk

/-- The Morse cochain complex of the unary operation vanishes above the dimension of `M`. -/
theorem isZero_morseUnaryCochainComplex_X_of_finrank_lt {k : ℕ} (hk : finrank ℝ E < k) :
    IsZero ((h.morseUnaryCochainComplex hf R hm hf₃).X k) := by
  rw [morseUnaryCochainComplex_X, ModuleCat.isZero_iff_subsingleton]
  exact subsingleton_morseCochainsAt hk

end IsMorseSmaleGradient

end Coboundary

end SymplecticGeometry

end
