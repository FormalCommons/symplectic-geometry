/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Density.Orientation

/-!
# Signs of top-degree alternating maps

Over an ordered commutative ring, an alternating map `f` of `n` vectors of a module with a basis
`e` of `n` elements is the multiple `f e • e.det` of the determinant in that basis
(`AlternatingMap.eq_smul_basis_det`). So two such maps `f` and `g` compare in the same way on
every family: if both are positive on one family `v`, then the sign of `e.det v` is that of
`f e` and of `g e`, so `f` and `g` have the same sign on `e`
(`AlternatingMap.pos_apply_basis_of_pos`). On a plane, this says that two area forms positive on
one pair of vectors are positive on the same oriented bases.

On an oriented real vector space of dimension `m`, the same decomposition gives the density of a
top form `φ` that has the sign of the orientation `o` on every basis: Tau Ceti's density
`φ.toDensity o` is then `|φ|` (`AlternatingMap.toDensity_apply_eq_abs`).
-/

public section

namespace AlternatingMap

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [Finite ι]

/-- Two alternating maps `f` and `g` of top degree that are both positive on some family `v` have
the same sign on every basis: if `f` is positive on the basis `e`, so is `g`. -/
theorem pos_apply_basis_of_pos {f g : M [⋀^ι]→ₗ[R] R} (e : Module.Basis ι R M) {v : ι → M}
    (hf : 0 < f v) (hg : 0 < g v) (he : 0 < f e) : 0 < g e := by
  classical
  have := Fintype.ofFinite ι
  rw [f.eq_smul_basis_det e, smul_apply, smul_eq_mul] at hf
  rw [g.eq_smul_basis_det e, smul_apply, smul_eq_mul] at hg
  exact pos_of_mul_pos_left hg (pos_of_mul_pos_right hf he.le).le

open Module in
/-- The density of a top form `φ` that is nonnegative on the positively oriented bases of `o`
and nonpositive on the negatively oriented ones is `|φ|`: on every family `v` it takes the value
`|φ v|`. -/
theorem toDensity_apply_eq_abs {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} [Fact (finrank ℝ V = m)] {φ : V [⋀^Fin m]→ₗ[ℝ] ℝ} {o : Orientation ℝ V (Fin m)}
    (hφ : ∀ b : Basis (Fin m) ℝ V, 0 ≤ (o.signBasis b : ℝ) * φ b) (v : Fin m → V) :
    φ.toDensity o v = |φ v| := by
  let c := finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = m)
  have h : φ v = φ c * c.det v := by
    simpa using congrArg (fun f ↦ f v) (φ.eq_smul_basis_det c)
  have hc := hφ c
  rw [← φ.toDensity_apply_basis] at hc
  rw [(φ.toDensity o).apply_eq_abs_det_mul c, ← abs_of_nonneg hc, φ.toDensity_apply_basis,
    abs_mul, abs_unit_intCast, one_mul, h, abs_mul, mul_comm]

end AlternatingMap

end
