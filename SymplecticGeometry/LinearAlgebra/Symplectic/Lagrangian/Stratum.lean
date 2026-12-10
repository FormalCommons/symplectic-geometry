/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.Lagrangian.Action
public import SymplecticGeometry.LinearAlgebra.Symplectic.Lagrangian.Frame
import SymplecticGeometry.LinearAlgebra.Symplectic.Subspace

/-!
# Lagrangians meeting `{y = 0}` in a coordinate subspace

For a finite set `s` of indices, write `E s = span {eᵢ | i ∈ s}` for the coordinate subspace of
the horizontal Lagrangian `{y = 0}` of the standard model `(StdSpace ι, ω₀)`. This file describes
the Lagrangian subspaces `Λ` with `Λ ∩ {y = 0} = E s`: they are exactly the subspaces

  `graphYOn s S = {(x, y) | yᵢ = 0 for i ∈ s, and xᵢ = (S y)ᵢ for i ∉ s}`

for real symmetric matrices `S`. For `s = ∅` this is the graph `{(S y, y)}` of `graphY`, and for
`s = univ` it is `{y = 0}`. Each `graphYOn s S` is spanned by the Lagrangian frame
`fromRows (P + Q S Q) Q`, where `P` and `Q = 1 - P` are the diagonal `0/1` matrices of `s` and
of its complement.

The Lagrangians with `Λ ∩ {y = 0} = E s` and `s` of size `k` all lie in the stratum
`Σ_k = {Λ | dim (Λ ∩ {y = 0}) = k}` of [RobbinSalamon1993], §4; the topology of these sets is in
`SymplecticGeometry.Topology.Grassmannian.Lagrangian.Stratum`.

## Main definitions

* `SymplecticGeometry.StdSpace.horizontalOn s`: the coordinate subspace
  `{z | z.y = 0 ∧ ∀ i ∉ s, z.x i = 0}`.
* `SymplecticGeometry.StdSpace.graphYOn s A`: the subspace
  `{z | (∀ i ∈ s, z.y i = 0) ∧ ∀ i ∉ s, z.x i = (A *ᵥ z.y) i}`.
* `SymplecticGeometry.StdSpace.graphYOnFrameX s A`, `SymplecticGeometry.StdSpace.graphYOnFrameY s`:
  the blocks `P + Q A Q` and `Q` of the frame of `graphYOn s A`.
* `SymplecticGeometry.LagrangianGrassmannian.graphYOn s S`: the Lagrangian `graphYOn s S` of a
  symmetric matrix `S`.

## Main results

* `SymplecticGeometry.StdSpace.horizontalOn_eq_span` and
  `SymplecticGeometry.StdSpace.finrank_horizontalOn`: `horizontalOn s` is spanned by the `eᵢ`,
  `i ∈ s`, and has dimension `s.card`.
* `SymplecticGeometry.StdSpace.range_toEuclideanLin_fromRows_eq_graphYOn`: `graphYOn s A` is
  spanned by the frame `fromRows (P + Q A Q) Q`.
* `SymplecticGeometry.isLagrangian_graphYOn`: `graphYOn s A` is Lagrangian for symmetric `A`.
* `SymplecticGeometry.StdSpace.graphYOn_inf_ker_y`: `graphYOn s A` meets `{y = 0}` in
  `horizontalOn s`.
* `SymplecticGeometry.exists_isSymm_eq_graphYOn`: conversely, a Lagrangian meeting `{y = 0}` in
  `horizontalOn s` is `graphYOn s S` for a symmetric `S`;
  `SymplecticGeometry.LagrangianGrassmannian.range_graphYOn` states both directions as an
  equality of sets.

The converse is proved by applying the linear map that rotates the coordinate planes
`(xᵢ, yᵢ)`, `i ∈ s`, by a quarter turn. This map preserves `ω₀` and makes `Λ` transverse to
`{y = 0}`, so the image is the graph `{(A y, y)}` of a symmetric `A`
(`exists_eq_graphY_of_isCompl`), and `Λ = graphYOn s A`.

## References

* [J. Robbin, D. Salamon, *The Maslov index for paths*][RobbinSalamon1993], §4.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti

variable {ι : Type*}

local notation "ℒ" ι => LagrangianGrassmannian (stdForm ι)

namespace StdSpace

/-! ### The coordinate subspaces of `{y = 0}` -/

/-- The coordinate subspace `E s = span {eᵢ | i ∈ s}` of the horizontal Lagrangian `{y = 0}`:
the vectors with `y = 0` whose `x`-coordinates vanish outside `s`. -/
def horizontalOn (s : Finset ι) : Submodule ℝ (StdSpace ι) where
  carrier := {z | z.y = 0 ∧ ∀ i ∉ s, z.x i = 0}
  add_mem' := by
    rintro z w ⟨hz, hz'⟩ ⟨hw, hw'⟩
    exact ⟨by simp [hz, hw], fun i hi ↦ by
      rw [map_add, Pi.add_apply, hz' i hi, hw' i hi, add_zero]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c z ⟨hz, hz'⟩
    exact ⟨by simp [hz], fun i hi ↦ by rw [map_smul, Pi.smul_apply, hz' i hi, smul_zero]⟩

@[simp]
theorem mem_horizontalOn_iff {s : Finset ι} {z : StdSpace ι} :
    z ∈ horizontalOn s ↔ z.y = 0 ∧ ∀ i ∉ s, z.x i = 0 :=
  Iff.rfl

theorem horizontalOn_le_ker_y (s : Finset ι) : horizontalOn s ≤ LinearMap.ker (y (ι := ι)) :=
  fun _ hz ↦ hz.1

@[simp]
theorem horizontalOn_empty : horizontalOn (∅ : Finset ι) = ⊥ := by
  ext z
  simp only [mem_horizontalOn_iff, Finset.notMem_empty, not_false_eq_true, forall_const,
    Submodule.mem_bot]
  refine ⟨fun ⟨hy, hx⟩ ↦ StdSpace.ext (funext fun i ↦ ?_) (by rw [hy, map_zero]), ?_⟩
  · rw [hx i, map_zero, Pi.zero_apply]
  · rintro rfl
    exact ⟨map_zero _, fun i ↦ by rw [map_zero, Pi.zero_apply]⟩

section Basis

variable [DecidableEq ι]

/-- The basis vector `eᵢ` lies in `horizontalOn s` iff `i ∈ s`. -/
theorem ofX_single_mem_horizontalOn_iff {s : Finset ι} {i : ι} :
    ofX ι (Pi.single i 1) ∈ horizontalOn s ↔ i ∈ s := by
  simp only [mem_horizontalOn_iff, y_ofX, x_ofX, true_and]
  refine ⟨fun h ↦ by_contra fun hi ↦ by simpa using h i hi, fun hi j hj ↦ ?_⟩
  rw [Pi.single_eq_of_ne (by rintro rfl; exact hj hi)]

/-- `horizontalOn s` is spanned by the basis vectors `eᵢ`, `i ∈ s`. -/
theorem horizontalOn_eq_span (s : Finset ι) :
    horizontalOn s = Submodule.span ℝ ((fun i ↦ ofX ι (Pi.single i 1)) '' s) := by
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.2 ?_)
  · have hzx : x z = ∑ i ∈ s, x z i • Pi.single i 1 := by
      ext j
      by_cases hj : j ∈ s
      · simp [Finset.sum_apply, Pi.single_apply, hj, -x_apply]
      · simp [Finset.sum_apply, Pi.single_apply, hj, hz.2 j hj, -x_apply]
    have hz' : z = ofX ι (x z) := StdSpace.ext (x_ofX _).symm (by rw [y_ofX, hz.1])
    rw [hz', hzx, map_sum]
    exact Submodule.sum_mem _ fun i hi ↦ by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    exact ofX_single_mem_horizontalOn_iff.2 hi

end Basis

/-- `horizontalOn s` has dimension `s.card`. -/
theorem finrank_horizontalOn (s : Finset ι) :
    Module.finrank ℝ (horizontalOn s) = s.card := by
  classical
  have hli : LinearIndependent ℝ fun i : (s : Set ι) ↦ ofX ι (Pi.single (i : ι) 1) :=
    ((Pi.linearIndependent_single_one ι ℝ).map' (ofX ι)
      (LinearMap.ker_eq_bot.2 injective_ofX)).comp _ Subtype.val_injective
  rw [horizontalOn_eq_span, Set.image_eq_range, finrank_span_eq_card hli]
  simp

variable [Fintype ι]

@[simp]
theorem horizontalOn_univ : horizontalOn (Finset.univ : Finset ι) = LinearMap.ker y := by
  ext z
  simp

/-! ### Partial graphs -/

/-- The subspace of the vectors `(x, y)` with `yᵢ = 0` for `i ∈ s` and `xᵢ = (A y)ᵢ` for `i ∉ s`:
on the coordinate planes outside `s` it is the graph `{(A y, y)}`, and on those in `s` it is
`{y = 0}`. -/
def graphYOn (s : Finset ι) (A : Matrix ι ι ℝ) : Submodule ℝ (StdSpace ι) where
  carrier := {z | (∀ i ∈ s, z.y i = 0) ∧ ∀ i ∉ s, z.x i = (A *ᵥ z.y) i}
  add_mem' := by
    rintro z w ⟨hz, hz'⟩ ⟨hw, hw'⟩
    exact ⟨fun i hi ↦ by simp [-y_apply, hz i hi, hw i hi],
      fun i hi ↦ by simp [-x_apply, -y_apply, hz' i hi, hw' i hi, mulVec_add]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c z ⟨hz, hz'⟩
    exact ⟨fun i hi ↦ by simp [-y_apply, hz i hi],
      fun i hi ↦ by simp [-x_apply, -y_apply, hz' i hi, mulVec_smul]⟩

@[simp]
theorem mem_graphYOn_iff {s : Finset ι} {A : Matrix ι ι ℝ} {z : StdSpace ι} :
    z ∈ graphYOn s A ↔ (∀ i ∈ s, z.y i = 0) ∧ ∀ i ∉ s, z.x i = (A *ᵥ z.y) i :=
  Iff.rfl

/-- Over the empty set, the partial graph is the graph `{(A y, y)}`. -/
@[simp]
theorem graphYOn_empty (A : Matrix ι ι ℝ) : graphYOn ∅ A = graphY A := by
  ext z
  simp [funext_iff]

/-- Over all of `ι`, the partial graph is the horizontal subspace `{y = 0}`. -/
@[simp]
theorem graphYOn_univ (A : Matrix ι ι ℝ) : graphYOn Finset.univ A = LinearMap.ker y := by
  ext z
  simp [funext_iff]

/-- A partial graph meets `{y = 0}` in the coordinate subspace `horizontalOn s`. -/
theorem graphYOn_inf_ker_y (s : Finset ι) (A : Matrix ι ι ℝ) :
    graphYOn s A ⊓ LinearMap.ker y = horizontalOn s := by
  ext z
  simp only [Submodule.mem_inf, mem_graphYOn_iff, LinearMap.mem_ker, mem_horizontalOn_iff]
  constructor
  · rintro ⟨⟨-, hx⟩, hy⟩
    exact ⟨hy, fun i hi ↦ by simp [-x_apply, -y_apply, hx i hi, hy]⟩
  · rintro ⟨hy, hx⟩
    exact ⟨⟨fun i _ ↦ by simp [-y_apply, hy],
      fun i hi ↦ by simp [-x_apply, -y_apply, hx i hi, hy]⟩, hy⟩

/-- Only the block of `A` on the complement of `s` matters for the partial graph. -/
theorem graphYOn_congr {s : Finset ι} {A B : Matrix ι ι ℝ}
    (h : ∀ i ∉ s, ∀ j ∉ s, A i j = B i j) : graphYOn s A = graphYOn s B := by
  suffices ∀ v : ι → ℝ, (∀ i ∈ s, v i = 0) → ∀ i ∉ s, (A *ᵥ v) i = (B *ᵥ v) i by
    ext z
    simp only [mem_graphYOn_iff]
    exact and_congr_right fun hy ↦ forall₂_congr fun i hi ↦ by rw [this _ hy i hi]
  intro v hv i hi
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ s
  · simp [hv j hj]
  · rw [h i hi j hj]


section Frame

variable [DecidableEq ι]

/-- The `x`-block `P + Q A Q` of the frame of `graphYOn s A`, where `P` and `Q` are the diagonal
`0/1` matrices of `s` and of its complement. -/
def graphYOnFrameX (s : Finset ι) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i ↦ if i ∈ s then 1 else 0) +
    diagonal (fun i ↦ if i ∈ s then 0 else 1) * A * diagonal (fun i ↦ if i ∈ s then 0 else 1)

theorem graphYOnFrameX_def (s : Finset ι) (A : Matrix ι ι ℝ) :
    graphYOnFrameX s A = diagonal (fun i ↦ if i ∈ s then 1 else 0) +
      diagonal (fun i ↦ if i ∈ s then 0 else 1) * A *
        diagonal (fun i ↦ if i ∈ s then 0 else 1) :=
  (rfl)

omit [Fintype ι] in
/-- The `y`-block `Q` of the frame of `graphYOn s A`: the diagonal `0/1` matrix of the complement
of `s`. -/
def graphYOnFrameY (s : Finset ι) : Matrix ι ι ℝ :=
  diagonal fun i ↦ if i ∈ s then 0 else 1

omit [Fintype ι] in
theorem graphYOnFrameY_def (s : Finset ι) :
    graphYOnFrameY s = diagonal fun i ↦ if i ∈ s then 0 else 1 :=
  (rfl)

/-- The partial graph `graphYOn s A` is spanned by the frame `fromRows (P + Q A Q) Q`, where `P`
and `Q` are the diagonal `0/1` matrices of `s` and of its complement. -/
theorem range_toEuclideanLin_fromRows_eq_graphYOn (s : Finset ι) (A : Matrix ι ι ℝ) :
    LinearMap.range (toEuclideanLin (fromRows (graphYOnFrameX s A) (graphYOnFrameY s))) =
      graphYOn s A := by
  ext z
  simp only [LinearMap.mem_range, mem_graphYOn_iff, graphYOnFrameX_def, graphYOnFrameY_def]
  constructor
  · rintro ⟨u, rfl⟩
    simp only [x_toEuclideanLin_fromRows, y_toEuclideanLin_fromRows, add_mulVec,
      ← mulVec_mulVec, Pi.add_apply, mulVec_diagonal]
    exact ⟨fun i hi ↦ by simp [hi], fun i hi ↦ by simp [hi]⟩
  · rintro ⟨hy, hx⟩
    have hQ : (diagonal fun i ↦ if i ∈ s then (0 : ℝ) else 1) *ᵥ
        (fun i ↦ if i ∈ s then x z i else y z i) = y z := by
      ext i
      by_cases hi : i ∈ s <;> simp [-x_apply, -y_apply, mulVec_diagonal, hi, hy]
    refine ⟨WithLp.toLp 2 (fun i ↦ if i ∈ s then x z i else y z i), StdSpace.ext ?_ ?_⟩
    · rw [x_toEuclideanLin_fromRows, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      ext i
      simp only [Pi.add_apply, mulVec_diagonal]
      simp only [hQ]
      by_cases hi : i ∈ s <;> simp [hi, hx]
    · rw [y_toEuclideanLin_fromRows]
      exact hQ

end Frame

end StdSpace

open StdSpace

variable [Fintype ι]

/-- A partial graph of a symmetric matrix is Lagrangian. -/
theorem isLagrangian_graphYOn (s : Finset ι) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (stdForm ι).IsLagrangian (graphYOn s A) := by
  classical
  rw [← range_toEuclideanLin_fromRows_eq_graphYOn, isLagrangian_range_fromRows_iff,
    rank_eq_card_iff_mulVec_injective]
  refine ⟨fun u v huv ↦ sub_eq_zero.1 ?_, ?_⟩
  · have hu := congrFun (by rw [mulVec_sub, huv, sub_self] :
      fromRows (graphYOnFrameX s A) (graphYOnFrameY s) *ᵥ (u - v) = 0)
    rw [fromRows_mulVec, graphYOnFrameX_def, graphYOnFrameY_def] at hu
    ext i
    by_cases hi : i ∈ s
    · simpa [add_mulVec, ← mulVec_mulVec, mulVec_diagonal, hi] using hu (Sum.inl i)
    · simpa [mulVec_diagonal, hi] using hu (Sum.inr i)
  · ext i j
    simp only [graphYOnFrameX_def, graphYOnFrameY_def, transpose_add, transpose_mul,
      diagonal_transpose, hA.eq, mul_diagonal, diagonal_mul]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> by_cases hij : i = j <;>
      simp [hi, hj, hij]

/-- The quarter turn `(xᵢ, yᵢ) ↦ (-yᵢ, xᵢ)` of the coordinate planes with `i ∈ s`, which fixes the
other coordinates. -/
private noncomputable def rotateOn [DecidableEq ι] (s : Finset ι) :
    StdSpace ι →ₗ[ℝ] StdSpace ι where
  toFun z := (equivProd ι).symm
    (fun i ↦ if i ∈ s then -y z i else x z i, fun i ↦ if i ∈ s then x z i else y z i)
  map_add' z w := StdSpace.ext
    (funext fun i ↦ by
      simp only [x_equivProd_symm, map_add, Pi.add_apply]; split_ifs <;> ring)
    (funext fun i ↦ by
      simp only [y_equivProd_symm, map_add, Pi.add_apply]; split_ifs <;> ring)
  map_smul' c z := StdSpace.ext
    (funext fun i ↦ by
      simp only [x_equivProd_symm, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs <;> ring)
    (funext fun i ↦ by
      simp only [y_equivProd_symm, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs <;> ring)

omit [Fintype ι] in
private theorem x_rotateOn [DecidableEq ι] (s : Finset ι) (z : StdSpace ι) (i : ι) :
    x (rotateOn s z) i = if i ∈ s then -y z i else x z i := by
  simp only [rotateOn, LinearMap.coe_mk, AddHom.coe_mk, x_equivProd_symm]

omit [Fintype ι] in
private theorem y_rotateOn [DecidableEq ι] (s : Finset ι) (z : StdSpace ι) (i : ι) :
    y (rotateOn s z) i = if i ∈ s then x z i else y z i := by
  simp only [rotateOn, LinearMap.coe_mk, AddHom.coe_mk, y_equivProd_symm]

omit [Fintype ι] in
private theorem rotateOn_injective [DecidableEq ι] (s : Finset ι) :
    Function.Injective (rotateOn s) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ StdSpace.ext (funext fun i ↦ ?_)
    (funext fun i ↦ ?_)
  all_goals
    have hx := congrFun (congrArg x hz) i
    have hy := congrFun (congrArg y hz) i
    rw [x_rotateOn, map_zero, Pi.zero_apply] at hx
    rw [y_rotateOn, map_zero, Pi.zero_apply] at hy
    by_cases hi : i ∈ s <;> simp only [hi, ↓reduceIte] at hx hy <;>
      simp only [map_zero, Pi.zero_apply] <;> linarith

private theorem stdForm_rotateOn [DecidableEq ι] (s : Finset ι) (z w : StdSpace ι) :
    stdForm ι (rotateOn s z) (rotateOn s w) = stdForm ι z w := by
  simp only [stdForm_apply, x_rotateOn, y_rotateOn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

omit [Fintype ι] in
/-- A Lagrangian meeting `{y = 0}` in `horizontalOn s` contains the basis vectors `eᵢ`,
`i ∈ s`. -/
private theorem ofX_single_mem_of_inf_eq [DecidableEq ι] {L : Submodule ℝ (StdSpace ι)}
    {s : Finset ι} (h : L ⊓ LinearMap.ker y = horizontalOn s) {i : ι} (hi : i ∈ s) :
    ofX ι (Pi.single i 1) ∈ L :=
  (h.symm ▸ ofX_single_mem_horizontalOn_iff.2 hi : _ ∈ L ⊓ LinearMap.ker y).1

/-- A Lagrangian meeting `{y = 0}` in `horizontalOn s` lies in `{yᵢ = 0 for i ∈ s}`: the vectors
`eᵢ`, `i ∈ s`, lie in it, and `ω₀ (eᵢ, z) = yᵢ`. -/
private theorem y_eq_zero_of_inf_eq {L : Submodule ℝ (StdSpace ι)}
    (hL : (stdForm ι).IsLagrangian L) {s : Finset ι}
    (h : L ⊓ LinearMap.ker y = horizontalOn s) {z : StdSpace ι} (hz : z ∈ L) {i : ι}
    (hi : i ∈ s) : y z i = 0 := by
  classical
  have := hL.symplecticForm_apply_eq_zero (ofX_single_mem_of_inf_eq h hi) hz
  rw [stdForm_apply] at this
  simpa [Pi.single_apply] using this

/-- **Lagrangians with a given intersection with `{y = 0}`.** A Lagrangian subspace that meets
`{y = 0}` in the coordinate subspace `horizontalOn s` is the partial graph `graphYOn s S` of a
real symmetric matrix `S`. -/
theorem exists_isSymm_eq_graphYOn {L : Submodule ℝ (StdSpace ι)}
    (hL : (stdForm ι).IsLagrangian L) {s : Finset ι}
    (h : L ⊓ LinearMap.ker y = horizontalOn s) :
    ∃ S : Matrix ι ι ℝ, S.IsSymm ∧ L = graphYOn s S := by
  classical
  have hy := fun z (hz : z ∈ L) i (hi : i ∈ s) ↦ y_eq_zero_of_inf_eq hL h hz hi
  -- the quarter turn on the planes in `s` is symplectic, and makes `L` transverse to `{y = 0}`
  set e := LinearEquiv.ofInjectiveEndo (rotateOn s) (rotateOn_injective s)
  have hcoe : (e : StdSpace ι →ₗ[ℝ] StdSpace ι) = rotateOn s := LinearMap.ext fun _ ↦ rfl
  have hL' : (stdForm ι).IsLagrangian (L.map (rotateOn s)) := by
    rw [← hcoe, SymplecticForm.isLagrangian_map_iff_of_apply_eq_mul e one_ne_zero
      fun z w ↦ by rw [one_mul]; exact stdForm_rotateOn s z w]
    exact hL
  have hdisj : Disjoint (L.map (rotateOn s)) (LinearMap.ker y) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨z, hz, rfl⟩ hz'
    have hz' := fun i ↦ congrFun (LinearMap.mem_ker.1 hz') i
    simp only [y_rotateOn, Pi.zero_apply] at hz'
    have hzy : y z = 0 := funext fun i ↦ by
      by_cases hi : i ∈ s
      · exact hy z hz i hi
      · simpa [hi, -x_apply, -y_apply] using hz' i
    have hzE : z ∈ horizontalOn s := h ▸ ⟨hz, hzy⟩
    have hzx : x z = 0 := funext fun i ↦ by
      by_cases hi : i ∈ s
      · simpa [hi, -x_apply, -y_apply] using hz' i
      · exact hzE.2 i hi
    rw [show z = 0 from StdSpace.ext (by rw [hzx, map_zero]) (by rw [hzy, map_zero]), map_zero]
  have hrank := hL.two_mul_finrank
  rw [finrank_stdSpace] at hrank
  have hcompl : IsCompl (L.map (rotateOn s)) (LinearMap.ker y) := by
    refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 hdisj
    have h₁ := hL'.two_mul_finrank
    have h₂ := (LagrangianGrassmannian.horizontal ι).isLagrangian.two_mul_finrank
    rw [LagrangianGrassmannian.coe_horizontal] at h₂
    omega
  obtain ⟨A, hA, hLA⟩ := exists_eq_graphY_of_isCompl hL' hcompl
  have hmem : ∀ z ∈ L, x (rotateOn s z) = A *ᵥ y (rotateOn s z) := fun z hz ↦
    mem_graphY_iff.1 (hLA ▸ Submodule.mem_map_of_mem hz)
  -- the columns of `A` with index in `s` vanish, since `L` contains `eⱼ`, `j ∈ s`
  have hA0 : ∀ i, ∀ j ∈ s, A i j = 0 := fun i j hj ↦ by
    have hye : y (rotateOn s (ofX ι (Pi.single j 1))) = Pi.single j 1 := by
      ext k
      rw [y_rotateOn, x_ofX, y_ofX]
      by_cases hk : k ∈ s
      · simp [hk]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk),
          Pi.single_eq_of_ne (by rintro rfl; exact hk hj), Pi.zero_apply]
    have := congrFun (hmem _ (ofX_single_mem_of_inf_eq h hj)) i
    rw [hye, x_rotateOn, x_ofX, y_ofX, mulVec_single_one] at this
    by_cases hi : i ∈ s
    · simpa [hi] using this.symm
    · simpa [hi, Pi.single_apply, show i ≠ j by rintro rfl; exact hi hj] using this.symm
  refine ⟨A, hA, Submodule.eq_of_le_of_finrank_le (fun z hz ↦ ⟨hy z hz, fun i hi ↦ ?_⟩) ?_⟩
  · have := congrFun (hmem z hz) i
    rw [x_rotateOn, ite_eq_right_of_eq_false _ _ (eq_false hi)] at this
    rw [this]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ s
    · simp [hA0 i j hj]
    · rw [y_rotateOn, ite_eq_right_of_eq_false _ _ (eq_false hj)]
  · rw [← range_toEuclideanLin_fromRows_eq_graphYOn]
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [finrank_euclideanSpace]
    omega

namespace LagrangianGrassmannian

/-- The Lagrangian `graphYOn s S = {(x, y) | yᵢ = 0 for i ∈ s, xᵢ = (S y)ᵢ for i ∉ s}` of a real
symmetric matrix `S`. -/
noncomputable def graphYOn (s : Finset ι) (S : selfAdjoint (Matrix ι ι ℝ)) : ℒ ι :=
  ⟨StdSpace.graphYOn s S, isLagrangian_graphYOn s (isHermitian_iff_isSymm.1 S.property)⟩

@[simp]
theorem coe_graphYOn (s : Finset ι) (S : selfAdjoint (Matrix ι ι ℝ)) :
    (graphYOn s S : Submodule ℝ (StdSpace ι)) = StdSpace.graphYOn s S :=
  (rfl)

/-- The Lagrangian `graphYOn s S` is spanned by the frame `fromRows (P + Q S Q) Q`. -/
theorem graphYOn_eq_ofFrame [DecidableEq ι] (s : Finset ι) (S : selfAdjoint (Matrix ι ι ℝ)) :
    graphYOn s S = ofFrame (graphYOnFrameX s S) (graphYOnFrameY s)
      (by rw [range_toEuclideanLin_fromRows_eq_graphYOn]; exact (graphYOn s S).isLagrangian) :=
  toSubmodule_injective <| by
    rw [coe_graphYOn, coe_ofFrame, range_toEuclideanLin_fromRows_eq_graphYOn]

/-- The Lagrangians `graphYOn s S` are exactly the Lagrangians that meet `{y = 0}` in the
coordinate subspace `horizontalOn s`. -/
theorem range_graphYOn (s : Finset ι) :
    Set.range (graphYOn s) =
      {Λ : ℒ ι | (Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι = horizontalOn s} := by
  ext Λ
  simp only [Set.mem_range, Set.mem_ofPred_eq, coe_horizontal]
  constructor
  · rintro ⟨S, rfl⟩
    exact graphYOn_inf_ker_y s _
  · intro h
    obtain ⟨S, hS, hΛ⟩ := exists_isSymm_eq_graphYOn Λ.isLagrangian h
    exact ⟨⟨S, isHermitian_iff_isSymm.2 hS⟩, toSubmodule_injective hΛ.symm⟩

end LagrangianGrassmannian

end SymplecticGeometry

end
