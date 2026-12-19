/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.RingTheory.NovikovSeries.Grading

/-!
# Novikov series on the opposite monoid

Let `H` be an additive monoid with a period homomorphism `N : H →+ ℝ`, and let `N' : Hᵃᵒᵖ →+ ℝ`
be the same period read on the opposite monoid, `N' (op h) = N h`. Reading coefficients through
`AddOpposite.op` identifies Tau Ceti's Novikov series on `H` with those on `Hᵃᵒᵖ`. Since the sum
of `Hᵃᵒᵖ` is the sum of `H` in the reverse order, this identification reverses products: over a
commutative semiring `R` it is an `R`-algebra isomorphism
`TauCeti.NovikovSeries.opAlgEquiv : (NovikovSeries R H N)ᵐᵒᵖ ≃ₐ[R] NovikovSeries R Hᵃᵒᵖ N'`.
Through it, a right module over the Novikov ring of `Hᵃᵒᵖ` is a left module over the Novikov ring
of `H`; the two rings differ when `H` is not commutative.

## Main definitions

* `TauCeti.NovikovSeries.opAlgEquiv`: the algebra isomorphism between the opposite of the Novikov
  series on `H` and the Novikov series on `Hᵃᵒᵖ`.

## Main results

* `TauCeti.NovikovSeries.coeff_opAlgEquiv`, `TauCeti.NovikovSeries.coeff_unop_opAlgEquiv_symm`:
  the isomorphism and its inverse keep the coefficients, read through `op` and `unop`.
* `TauCeti.NovikovSeries.opAlgEquiv_op_single`,
  `TauCeti.NovikovSeries.opAlgEquiv_symm_single`: the monomial `r e^h` corresponds to
  `r e^(op h)`.
* `TauCeti.NovikovSeries.opAlgEquiv_mem_gradeBy_iff`: the isomorphism matches Tau Ceti's
  homogeneous pieces `TauCeti.NovikovSeries.gradeBy` for a degree map `f` on `Hᵃᵒᵖ` with those
  for `f ∘ op` on `H`.

For finitely supported series, the analogous isomorphism is Mathlib's
`AddMonoidAlgebra.opRingEquiv`; here the coefficient ring is commutative, so it is not replaced
by its opposite.
-/

public section

noncomputable section

open AddOpposite

namespace TauCeti

namespace NovikovSeries

variable {R H : Type*} [CommSemiring R] [AddMonoid H] {N : H →+ ℝ} {N' : Hᵃᵒᵖ →+ ℝ}

/-- A Novikov series on `H` read on the opposite monoid: the coefficient at `op h` is the
coefficient at `h`. This is the underlying map of `opAlgEquiv`. -/
private def toAop (hN : ∀ h, N' (op h) = N h) (a : NovikovSeries R H N) :
    NovikovSeries R Hᵃᵒᵖ N' where
  coeff g := a.coeff g.unop
  finite_lt C := ((a.finite_lt C).preimage unop_injective.injOn).subset fun g hg =>
    ⟨hg.1, by rw [← hN, op_unop]; exact hg.2⟩

/-- A Novikov series on `Hᵃᵒᵖ` read on `H`: the coefficient at `h` is the coefficient at
`op h`. This is the underlying map of the inverse of `opAlgEquiv`. -/
private def ofAop (hN : ∀ h, N' (op h) = N h) (a : NovikovSeries R Hᵃᵒᵖ N') :
    NovikovSeries R H N where
  coeff h := a.coeff (op h)
  finite_lt C := ((a.finite_lt C).preimage AddOpposite.op_injective.injOn).subset fun h hh =>
    ⟨hh.1, by rw [hN]; exact hh.2⟩

private theorem coeff_toAop (hN : ∀ h, N' (op h) = N h) (a : NovikovSeries R H N) (g : Hᵃᵒᵖ) :
    (toAop hN a).coeff g = a.coeff g.unop :=
  (rfl)

/-- Reading Novikov series on the opposite monoid reverses products. -/
private theorem toAop_mul (hN : ∀ h, N' (op h) = N h) (a b : NovikovSeries R H N) :
    toAop hN (a * b) = toAop hN b * toAop hN a := by
  ext g
  rw [coeff_toAop,
    coeff_mul_eq_sum_of_injOn (F := (finite_setOf_add_eq (toAop hN b) (toAop hN a) g).toFinset)
    (f := fun t => (t.2.unop, t.1.unop)) (fun t ht => ?_) (fun u v huv hu hv => ?_)
    (fun t _ t' _ htt' => ?_), coeff_mul]
  · exact Finset.sum_congr rfl fun t _ => by
      rw [coeff_toAop, coeff_toAop, mul_comm]
  · rw [Set.Finite.mem_toFinset] at ht
    rw [← unop_add, ht.1]
  · refine ⟨(op v, op u), ?_, rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨by rw [← op_add, huv, op_unop], hv, hu⟩
  · simp only [Prod.mk.injEq, unop_inj] at htt'
    exact Prod.ext htt'.2 htt'.1

/-- The Novikov series on `H`, with the opposite product, are the Novikov series on the opposite
monoid `Hᵃᵒᵖ` for the same period, `N' (op h) = N h`: the series `a` corresponds to the series
whose coefficient at `op h` is the coefficient of `a` at `h`. -/
def opAlgEquiv (hN : ∀ h, N' (op h) = N h) :
    (NovikovSeries R H N)ᵐᵒᵖ ≃ₐ[R] NovikovSeries R Hᵃᵒᵖ N' :=
  AlgEquiv.ofLinearEquiv
    { toFun a := toAop hN (MulOpposite.unop a)
      invFun a := MulOpposite.op (ofAop hN a)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    fun a b => toAop_mul hN (MulOpposite.unop b) (MulOpposite.unop a)

variable (hN : ∀ h, N' (op h) = N h)

/-- The coefficient of the image of `a` at `g` is the coefficient of `a` at `unop g`. -/
@[simp]
theorem coeff_opAlgEquiv (a : (NovikovSeries R H N)ᵐᵒᵖ) (g : Hᵃᵒᵖ) :
    (opAlgEquiv hN a).coeff g = a.unop.coeff g.unop :=
  (rfl)

/-- The coefficient at `h` of the series that `a` comes from is the coefficient of `a` at
`op h`. -/
@[simp]
theorem coeff_unop_opAlgEquiv_symm (a : NovikovSeries R Hᵃᵒᵖ N') (h : H) :
    ((opAlgEquiv hN).symm a).unop.coeff h = a.coeff (op h) :=
  (rfl)

/-- The monomial `r e^h` on `H` corresponds to the monomial `r e^(op h)` on `Hᵃᵒᵖ`. -/
@[simp]
theorem opAlgEquiv_op_single (h : H) (r : R) :
    opAlgEquiv hN (MulOpposite.op (single h r)) = single (op h) r := by
  classical
  ext g
  rw [coeff_opAlgEquiv, MulOpposite.unop_op, coeff_single, coeff_single]
  rcases eq_or_ne g (op h) with rfl | hg
  · simp
  · rw [Pi.single_eq_of_ne hg, Pi.single_eq_of_ne fun h' => hg (by rw [← h', op_unop])]

/-- The monomial `r e^g` on `Hᵃᵒᵖ` corresponds to the monomial `r e^(unop g)` on `H`. -/
@[simp]
theorem opAlgEquiv_symm_single (g : Hᵃᵒᵖ) (r : R) :
    (opAlgEquiv hN).symm (single g r) = MulOpposite.op (single g.unop r) := by
  rw [AlgEquiv.symm_apply_eq, opAlgEquiv_op_single, op_unop]

/-- The isomorphism matches homogeneous pieces: a series lies in the piece of degree `i` for a
degree map `f` on `Hᵃᵒᵖ` exactly when the series it comes from lies in the piece of degree `i`
for `f ∘ op` on `H`. -/
theorem opAlgEquiv_mem_gradeBy_iff {ι : Type*} (f : Hᵃᵒᵖ → ι) (i : ι)
    (a : (NovikovSeries R H N)ᵐᵒᵖ) :
    opAlgEquiv hN a ∈ gradeBy R N' f i ↔ a.unop ∈ gradeBy R N (f ∘ op) i := by
  simp only [mem_gradeBy_iff, Set.subset_def, mem_support, coeff_opAlgEquiv, Set.mem_preimage,
    Function.comp_apply]
  exact ⟨fun ha h hh => by simpa using ha (op h) hh, fun ha g hg => ha g.unop hg⟩

end NovikovSeries

end TauCeti

end
