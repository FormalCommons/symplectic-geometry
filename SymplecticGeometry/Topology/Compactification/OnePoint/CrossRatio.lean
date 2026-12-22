/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Topology.Compactification.OnePoint.Division
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Projectivization.OnePoint
import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Scalar

/-!
# Double transpositions and the cross ratio, and the cross ratio in homogeneous coordinates

The three double transpositions of four points, which with the identity form the Klein four-group,
leave the cross ratio `OnePoint.crossRatio` of four pairwise distinct points unchanged:
`crossRatio b a d c = crossRatio a b c d` (`OnePoint.crossRatio_swap_within_pairs_of_ne`) and
`crossRatio c d a b = crossRatio a b c d` (`OnePoint.crossRatio_swap_pairs_of_ne`). Tau Ceti's
scalar cross ratio `OnePoint.crossRatioSphere` obeys the corresponding laws on all quadruples
(`OnePoint.crossRatioSphere_reverse`, `OnePoint.crossRatioSphere_swap_within_pairs`), and agrees
with `OnePoint.crossRatio`, after a reordering of the points, on pairwise distinct points
(`OnePoint.coe_crossRatioSphere_eq_crossRatio`). Each law follows by rewriting both of its sides
with that comparison. The hypothesis of distinctness cannot be dropped: `crossRatio a b c a = 0`,
while `crossRatio b a a c = ∞` by convention.

For homogeneous coordinates `v k` of four points `p k` of `OnePoint K` whose first three are
pairwise distinct, the cross ratio is the quotient `[v₂, v₁] [v₀, v₃] / ([v₀, v₁] [v₂, v₃])` of
determinants of `2 × 2` matrices, taken by Tau Ceti's `OnePoint.projDiv`, which is `∞` where the
denominator vanishes (`OnePoint.crossRatio_eq_det`): the matrix
`u ↦ ([v₂, v₁] [v₀, u], [v₀, v₁] [v₂, u])` sends the first three points to `0`, `1`, `∞`.
The formula holds whatever the fourth point is, also where it equals one of the first three.

## References

* Lars Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, 1979, Chapter 3, §3.2 (the cross
  ratio).
-/

public section

namespace OnePoint

variable {K : Type*} [Field K] [DecidableEq K]

/-- **Exchanging the first two points and the last two points leaves the cross ratio of four
pairwise distinct points unchanged.** -/
theorem crossRatio_swap_within_pairs_of_ne {a b c d : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatio b a d c = crossRatio a b c d := by
  rw [← coe_crossRatioSphere_eq_crossRatio hbd.symm had.symm hab.symm hcd.symm
      (fun h ↦ hac (h.1.trans h.2.symm)),
    ← coe_crossRatioSphere_eq_crossRatio hac.symm hbc.symm hab hcd
      (fun h ↦ hbd (h.1.trans h.2.symm)),
    crossRatioSphere_reverse]

/-- **Exchanging the first pair of points with the second pair leaves the cross ratio of four
pairwise distinct points unchanged.** -/
theorem crossRatio_swap_pairs_of_ne {a b c d : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatio c d a b = crossRatio a b c d := by
  rw [← coe_crossRatioSphere_eq_crossRatio hac had hcd hab
      (fun h ↦ hbd (h.2.trans h.1.symm)),
    ← coe_crossRatioSphere_eq_crossRatio hac.symm hbc.symm hab hcd
      (fun h ↦ hbd (h.1.trans h.2.symm)),
    crossRatioSphere_swap_within_pairs]

/-- **The cross ratio in homogeneous coordinates.** If `v k` are homogeneous coordinates of the
points `p k`, and `p 0`, `p 1`, `p 2` are pairwise distinct, then the cross ratio of the four points
is the quotient `projDiv` of `[v₂, v₁] [v₀, v₃]` by `[v₀, v₁] [v₂, v₃]`, which is `∞` where the
denominator vanishes, writing `[u, w]` for the determinant of the matrix with rows `u` and `w`. -/
theorem crossRatio_eq_det {p : Fin 4 → OnePoint K} {v : Fin 4 → Fin 2 → K} (hv : ∀ k, v k ≠ 0)
    (hp : ∀ k, equivProjectivization K (p k) = Projectivization.mk K (v k) (hv k))
    (h01 : p 0 ≠ p 1) (h02 : p 0 ≠ p 2) (h12 : p 1 ≠ p 2) :
    crossRatio (p 0) (p 1) (p 2) (p 3) =
      projDiv ↑((Matrix.of ![v 2, v 1]).det * (Matrix.of ![v 0, v 3]).det)
        ↑((Matrix.of ![v 0, v 1]).det * (Matrix.of ![v 2, v 3]).det) := by
  open Matrix Projectivization in
  have hd {i j : Fin 4} (h : p i ≠ p j) : (of ![v i, v j]).det ≠ 0 :=
    fun h' ↦ h ((eq_iff_det_eq_zero (hp i) (hp j)).2 h')
  have hself (u : Fin 2 → K) : (of ![u, u]).det = 0 := by simp [det_fin_two]; ring
  have h01' := hd h01
  have h20 := hd (Ne.symm h02)
  have h21 := hd (Ne.symm h12)
  -- The matrix of `u ↦ ([v₂, v₁] [v₀, u], [v₀, v₁] [v₂, u])` sends `p 0`, `p 1`, `p 2` to `0`, `1`,
  -- `∞`.
  let M : Matrix (Fin 2) (Fin 2) K :=
    !![-(of ![v 2, v 1]).det * v 0 1, (of ![v 2, v 1]).det * v 0 0;
      -(of ![v 0, v 1]).det * v 2 1, (of ![v 0, v 1]).det * v 2 0]
  have hMv (u : Fin 2 → K) : M *ᵥ u =
      ![(of ![v 2, v 1]).det * (of ![v 0, u]).det, (of ![v 0, v 1]).det * (of ![v 2, u]).det] := by
    ext i; fin_cases i <;> simp [M, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hM : M.det ≠ 0 := by
    have : M.det = (of ![v 2, v 1]).det * (of ![v 0, v 1]).det * (of ![v 0, v 2]).det := by
      simp [M, det_fin_two]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero h21 h01') (hd h02)
  let g := GeneralLinearGroup.mkOfDetNeZero M hM
  have hgv (u : Fin 2 → K) : g • u = M *ᵥ u := (rfl)
  have hg (k : Fin 4) : g • p k = (equivProjectivization K).symm
      (mk K (g • v k) ((smul_ne_zero_iff_ne g).mpr (hv k))) := by
    rw [Equiv.eq_symm_apply, equivProjectivization_smul, hp, smul_mk]
  have h0 : g • p 0 = ((0 : K) : OnePoint K) := by
    rw [hg]
    simp only [equivProjectivization_symm_apply_mk, hgv, hMv]
    simp [hself, h01', h20]
  have h1 : g • p 1 = ((1 : K) : OnePoint K) := by
    rw [hg]
    simp only [equivProjectivization_symm_apply_mk, hgv, hMv, cons_val_one, cons_val_zero,
      mul_eq_zero, h01', h21, or_self, ite_false]
    congr 1
    field_simp
  have h2 : g • p 2 = ∞ := by
    rw [hg]
    simp only [equivProjectivization_symm_apply_mk, hgv, hMv]
    simp [hself]
  rw [crossRatio_eq_gl_smul _ h0 h1 h2, hg]
  simp only [equivProjectivization_symm_apply_mk, hgv, hMv, cons_val_one, cons_val_zero]
  by_cases h : (of ![v 0, v 1]).det * (of ![v 2, v 3]).det = 0
  · simp [h]
  · rw [coe_projDiv_coe _ h]
    simp only [h, ite_false]
    congr 1
    field_simp

end OnePoint

end
