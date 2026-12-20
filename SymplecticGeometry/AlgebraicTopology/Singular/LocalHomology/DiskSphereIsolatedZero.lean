/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DiskSphereLocalIndex
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Regular zeros on the disc-boundary sphere are isolated

Let `S` be the unit sphere of `E = ℝᵐ⁺¹` and `G : E → ℝᵐ` a map differentiable at `w ∈ S`
with derivative `G'`. The point `w` is a *regular* zero of `G` on `S` when `G w = 0` and the
linear map `v ↦ (⟪w, v⟫, G' v)` from `E` to `ℝ × ℝᵐ` is injective, that is, when `G'` is
injective on the tangent space `wᗮ` of `S` at `w`. This file shows that such a zero is
isolated among the zeros of `G` on `S`, and removes the isolation hypothesis from the local
index formula `TauCeti.localIndex_diskBoundarySphereOrientation_eq_neg_one_pow_mul_sign_det`.

## Main results

* `SymplecticGeometry.det_finCases_inner_ne_zero_iff`: the matrix of `v ↦ (⟪w, v⟫, L v)` in
  the standard bases, `ℝ × ℝᵐ` being read as `ℝᵐ⁺¹` by `Fin.cons`, has nonzero determinant
  exactly when no nonzero `v` has `⟪w, v⟫ = 0` and `L v = 0`. The rows of `M` are expanded as
  in `SymplecticGeometry.det_finCases_inner_mul_det_finCons`, and Mathlib's
  `Matrix.exists_mulVec_eq_zero_iff` gives the equivalence.
* `HasFDerivAt.eventually_nhdsNE_norm_eq_imp_ne`: if `G` has derivative `G'` at a point `w` of
  a finite-dimensional real inner product space, and `G'` is injective on `wᗮ`, then `G z ≠ G w`
  for every `z ≠ w` near `w` with `‖z‖ = ‖w‖`. The proof applies Mathlib's
  `HasFDerivAt.eventually_ne` to `z ↦ (‖z‖ ^ 2, G z)`, whose derivative at `w` is injective.
* `TauCeti.localIndex_diskBoundarySphereOrientation_eq_neg_one_pow_mul_sign_det'`: the local
  index formula at a regular zero on the sphere, without assuming that the zero is isolated.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (local degrees).
-/

public section

open Filter Set Topology Metric
open scoped InnerProductSpace RealInnerProductSpace

namespace SymplecticGeometry

/-- Let `w ∈ ℝᵐ⁺¹` and `L : ℝᵐ⁺¹ → ℝᵐ` be continuous linear, and let `M` be the matrix of
`v ↦ (⟪w, v⟫, L v)` in the standard bases, `ℝ × ℝᵐ` being read as `ℝᵐ⁺¹` by `Fin.cons`. Then
`det M ≠ 0` exactly when that map is injective: every `v` orthogonal to `w` with `L v = 0`
vanishes. -/
theorem det_finCases_inner_ne_zero_iff {m : ℕ} (w : EuclideanSpace ℝ (Fin (m + 1)))
    (L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    (Matrix.of fun i j ↦ Fin.cases (w j) (fun k ↦ L (EuclideanSpace.single j 1) k) i :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det ≠ 0 ↔
      ∀ v : EuclideanSpace ℝ (Fin (m + 1)), ⟪w, v⟫ = 0 → L v = 0 → v = 0 := by
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ Fin.cases (w j) (fun k ↦ L (EuclideanSpace.single j 1) k) i
  have hL : ∀ (k : Fin m) (u : EuclideanSpace ℝ (Fin (m + 1))),
      ∑ l, L (EuclideanSpace.single l 1) k * u l = L u k := by
    intro k u
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.sum_repr u]
    simp [map_sum, map_smul, mul_comm]
  have hin : ∀ u : EuclideanSpace ℝ (Fin (m + 1)), ∑ l, w l * u l = ⟪w, u⟫ := by
    simp [PiLp.inner_apply, mul_comm]
  -- `M *ᵥ u` is `(⟪w, u⟫, L u)`, read in `ℝᵐ⁺¹`.
  have hM : ∀ u : EuclideanSpace ℝ (Fin (m + 1)),
      M.mulVec u.ofLp = 0 ↔ ⟪w, u⟫ = 0 ∧ L u = 0 := by
    intro u
    rw [funext_iff, Fin.forall_fin_succ]
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      Pi.zero_apply, hin, hL]
    refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h k ↦ by simp [h]⟩
    ext k
    simpa using h k
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff, not_exists]
  refine ⟨fun h v hw hv ↦ ?_, fun h v ⟨hv, hMv⟩ ↦ ?_⟩
  · by_contra hv0
    exact h v.ofLp ⟨by simpa using hv0, (hM v).2 ⟨hw, hv⟩⟩
  · obtain ⟨hw, hLv⟩ := (hM (WithLp.toLp 2 v)).1 hMv
    exact hv (by simpa using congrArg WithLp.ofLp (h _ hw hLv))

end SymplecticGeometry

/-- Let `G` have derivative `G'` at a point `w` of a finite-dimensional real inner product space,
and assume that `G'` is injective on the orthogonal complement of `w`. Then `G z ≠ G w` for all
`z ≠ w` near `w` on the sphere `‖z‖ = ‖w‖`. In particular, a zero `w` of `G` on the unit sphere
at which `G'` is injective on the tangent space `wᗮ` is isolated among the zeros of `G` on the
sphere. -/
theorem HasFDerivAt.eventually_nhdsNE_norm_eq_imp_ne {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {G' : E →L[ℝ] F} {w : E} (hG : HasFDerivAt G G' w)
    (hG' : ∀ v, ⟪w, v⟫ = 0 → G' v = 0 → v = 0) :
    ∀ᶠ z in 𝓝[≠] w, ‖z‖ = ‖w‖ → G z ≠ G w := by
  set H' : E →L[ℝ] ℝ × F := (2 • innerSL ℝ w).prod G'
  have hH : HasFDerivAt (fun z ↦ (‖z‖ ^ 2, G z)) H' w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.prodMk hG
  have hker : LinearMap.ker H'.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ hG' v ?_ ?_
    · have h := congrArg Prod.fst hv
      simpa [H'] using h
    · exact congrArg Prod.snd hv
  obtain ⟨K, -, hK⟩ := H'.toLinearMap.exists_antilipschitzWith hker
  filter_upwards [hH.eventually_ne (c := (‖w‖ ^ 2, G w)) ⟨K, hK⟩] with z hz hzw hGz
  exact hz (by rw [hzw, hGz])

namespace TauCeti

/-- **The local index on the disc-boundary sphere at a regular zero**, without assuming that the
zero is isolated. Let `S` be the unit sphere of `E = ℝᵐ⁺¹`, oriented by
`TauCeti.diskBoundarySphereOrientation m`, `W` an open subset of `S`, and `g : W → ℝᵐ` a
continuous map with `g w = 0`, which is the restriction of a map `G : E → ℝᵐ` differentiable at
`w` with derivative `G'`. Let `M` be the matrix of `v ↦ (⟪w, v⟫, G' v)` in the standard bases,
`ℝ × ℝᵐ` being read as `ℝᵐ⁺¹` by `Fin.cons`, and assume `det M ≠ 0`. Then the local index of
`g` at `w`, for the orientation of `W` restricted from `S` and the standard orientation of `ℝᵐ`,
is `(-1) ^ (m + 1) * sign (det M)`. -/
theorem localIndex_diskBoundarySphereOrientation_eq_neg_one_pow_mul_sign_det' {m : ℕ}
    (W : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (w : W)
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m)}
    {G' : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hG : HasFDerivAt G G' (w : EuclideanSpace ℝ (Fin (m + 1))))
    (g : C(W, EuclideanSpace ℝ (Fin m))) (hgG : ∀ x : W, g x = G x) (hgw : g w = 0)
    (hdet : (Matrix.of fun i j ↦
      Fin.cases ((w : EuclideanSpace ℝ (Fin (m + 1))) j)
        (fun k ↦ G' (EuclideanSpace.single j 1) k) i :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det ≠ 0) :
    ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localIndex
        (HomologicalOrientation.euclideanSpace m) g w =
      (-1) ^ (m + 1) * (SignType.sign (Matrix.of fun i j ↦
        Fin.cases ((w : EuclideanSpace ℝ (Fin (m + 1))) j)
          (fun k ↦ G' (EuclideanSpace.single j 1) k) i :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det : ℤ) := by
  refine localIndex_diskBoundarySphereOrientation_eq_neg_one_pow_mul_sign_det W w hG g hgG hgw ?_
    hdet
  set ι : W → EuclideanSpace ℝ (Fin (m + 1)) := fun z ↦
    ((z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : EuclideanSpace ℝ (Fin (m + 1)))
  have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hlim : Tendsto ι (𝓝[≠] w) (𝓝[≠] (ι w)) :=
    (continuous_subtypeVal.comp continuous_subtypeVal).continuousWithinAt.tendsto_nhdsWithin
      fun z hz ↦ hι.ne hz
  filter_upwards [hlim.eventually (hG.eventually_nhdsNE_norm_eq_imp_ne
    ((SymplecticGeometry.det_finCases_inner_ne_zero_iff _ G').1 hdet))] with z hz
  intro h0
  refine hz (by simp [ι, norm_eq_of_mem_sphere]) ?_
  rw [← hgG w, hgw, ← h0, hgG z]

end TauCeti

end
