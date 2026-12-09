/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.AffineChart
public import TauCeti.LinearAlgebra.Projectivization.Basic
public import SymplecticGeometry.Algebra.Notation.Pi.Basic

/-!
# Representatives of points of a projective space

For a linear form `φ` on a vector space `V` over a field `K`, every point `x` of `ℙ K V` on which
`φ` does not vanish has exactly one representative `v` with `φ v = 1`, Tau Ceti's
`Projectivization.normalizedRep φ x`. This file adds facts about it and about the representatives
of points in the standard affine charts.

## Main results

* `Projectivization.apply_smul_normalizedRep`: a vector `u` of the line `x` is
  `φ u • normalizedRep φ x`.
* `Projectivization.mem_range_map_iff_rep_mem`: over a division ring, a point is in the image
  of the map induced by an injective linear map `f` exactly when its representative is in the
  range of `f`.
* `Projectivization.affineOpen_eq_linearProjectionDomain`: the standard affine open `U_i` of
  `ℙ K (ι → K)`, over a division ring `K`, is the set where the `i`-th coordinate form does not
  vanish.
* `Projectivization.affineOpen_injective`: distinct indices give distinct standard affine opens.
* `Projectivization.affineChart_symm_affineChart`: on the standard affine open `U_i`, the inverse
  of the standard affine chart at `i` is a left inverse of the chart.
* `Projectivization.mk_insertNth_one_affineChart`: the same in `simp`-normal form: on `U_i`, the
  line through `Fin.insertNth i 1 (affineChart i x)` is `x`.
* `Projectivization.affineChart_symm_injective`: the inverse of the standard affine chart is
  injective.
* `Projectivization.insertNth_one_affineChart_eq_normalizedRep`: on the standard affine open
  `U_i` of `ℙ K (Fin (n + 1) → K)`, the homogeneous coordinates `[1 : z]` of a point are its
  representative normalized by the `i`-th coordinate.
* `Projectivization.affineChart_symm_removeNth`: the inverse of the standard affine chart at `i`
  sends the coordinates of `w` other than `i` to the line spanned by `update w i 1`.
* `Projectivization.finrank_submodule_of_isScalarTower`: for a tower of fields `K ⊆ L`, a point
  of `ℙ L V` has dimension `finrank K L` over `K`.
-/

public section

noncomputable section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-- The standard affine open `U_i` of `ℙ K (ι → K)`, over a division ring `K`, is the set of
points on which the `i`-th coordinate form `LinearMap.proj i` does not vanish. -/
theorem affineOpen_eq_linearProjectionDomain {K : Type*} [DivisionRing K] {ι : Type*} (i : ι) :
    affineOpen (K := K) i = linearProjectionDomain (LinearMap.proj (R := K) i) := by
  ext x
  rw [mem_affineOpen_iff, mem_linearProjectionDomain_iff, LinearMap.proj_apply]

/-- Distinct indices give distinct standard affine opens of `ℙ K (ι → K)`: the coordinate point
`[eᵢ]` lies in the standard affine open of `i` and of no other index. -/
theorem affineOpen_injective {K : Type*} [DivisionRing K] {ι : Type*} :
    Function.Injective (affineOpen (K := K) (ι := ι)) := by
  classical
  intro i j h
  exact ((mk_single_mem_affineOpen_iff (K := K) i j).1
    (h ▸ (mk_single_mem_affineOpen_iff i i).2 rfl)).symm

/-- A point of `ℙ K W` lies in the image of the map induced by an injective linear map `f`
exactly when its representative lies in the range of `f`. -/
theorem mem_range_map_iff_rep_mem {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f) {x : ℙ K W} :
    x ∈ Set.range (map f hf) ↔ x.rep ∈ LinearMap.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    refine LinearMap.map_le_range (p := y.submodule) ?_
    rw [← submodule_map f hf y, submodule_eq]
    exact Submodule.mem_span_singleton_self _
  · rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := by rintro rfl; exact x.rep_ne_zero (by simp [← hu])
    refine ⟨mk K u hu0, ?_⟩
    rw [map_mk]
    conv_rhs => rw [← mk_rep x]
    simp_rw [hu]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A vector of the line `x` is the multiple of the normalized representative by its value
under `φ`. -/
theorem apply_smul_normalizedRep {φ : V →ₗ[K] K} {x : ℙ K V} (hx : x ∈ linearProjectionDomain φ)
    {u : V} (hu : u ∈ x.submodule) : φ u • normalizedRep φ x = u := by
  rw [submodule_eq, Submodule.mem_span_singleton] at hu
  obtain ⟨c, rfl⟩ := hu
  rw [mem_linearProjectionDomain_iff] at hx
  rw [normalizedRep_def, smul_smul, map_smul, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hx,
    mul_one]

/-- On the standard affine open `U_i`, the inverse of the standard affine chart at `i` undoes the
chart: it sends the affine coordinates of `x` back to `x`. -/
theorem affineChart_symm_affineChart {n : ℕ} {i : Fin (n + 1)} {x : ℙ K (Fin (n + 1) → K)}
    (hx : x ∈ affineOpen i) : (affineChart i).symm (affineChart i x) = x :=
  (affineChart i).left_inv (by rwa [affineChart_source])

/-- On the standard affine open `U_i`, the line through the homogeneous coordinates `[1 : z]`, with
`1` in position `i` and `z` the affine coordinates of `x`, is `x`. This is
`affineChart_symm_affineChart` with its left side in `simp`-normal form. -/
@[simp]
theorem mk_insertNth_one_affineChart {n : ℕ} {i : Fin (n + 1)} {x : ℙ K (Fin (n + 1) → K)}
    (hx : x ∈ affineOpen i) :
    mk K (Fin.insertNth (α := fun _ ↦ K) i 1 (affineChart i x))
      (Fin.insertNth_one_ne_zero i _) = x := by
  simpa using affineChart_symm_affineChart hx

/-- The inverse of the standard affine chart at `i` is injective, since its target is all of
`Fin n → K`. -/
theorem affineChart_symm_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (affineChart (K := K) i).symm :=
  (affineChart i).injective_symm_of_target_eq_univ (affineChart_target i)

/-- On the standard affine open `U_i`, the homogeneous coordinates `[1 : z]` of a point, with `1`
in position `i` and `z` its affine coordinates, are its representative on which the `i`-th
coordinate is `1`. -/
theorem insertNth_one_affineChart_eq_normalizedRep {n : ℕ} (i : Fin (n + 1))
    {x : ℙ K (Fin (n + 1) → K)} (hx : x ∈ affineOpen i) :
    Fin.insertNth (α := fun _ ↦ K) i 1 (affineChart i x) = normalizedRep (LinearMap.proj i) x := by
  conv_lhs => rw [← mk_rep x, affineChart_mk]
  rw [Fin.insertNth_one_div_eq_inv_smul i _ ((mem_affineOpen_iff i x).1 hx), normalizedRep_def,
    LinearMap.proj_apply]

/-- The inverse of the standard affine chart at `i`, applied to the coordinates of `w` other than
the `i`-th, is the line spanned by `w` with its `i`-th coordinate replaced by `1`. -/
theorem affineChart_symm_removeNth {n : ℕ} (i : Fin (n + 1)) (w : Fin (n + 1) → K) :
    (affineChart i).symm (Fin.removeNth i w) =
      mk K (Function.update w i 1) (Function.update_ne_zero w i one_ne_zero) := by
  simp only [affineChart_symm_apply, Fin.insertNth_removeNth]

/-- For a tower of fields `K ⊆ L`, a point `x` of the projective space `ℙ L V` is a line over
`L`, so as a vector space over `K` it has the dimension of `L` over `K`. For instance, a
complex line is a real plane. -/
theorem finrank_submodule_of_isScalarTower {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V] (x : ℙ L V) :
    Module.finrank K x.submodule = Module.finrank K L := by
  rw [← Module.finrank_mul_finrank K L, finrank_submodule, mul_one]

end Projectivization

end

end
