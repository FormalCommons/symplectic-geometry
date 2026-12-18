/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.NovikovSeries.Grading
import TauCeti.Algebra.Homology.DG.Algebra.Defs

/-!
# The finitely graded Novikov ring

Let `H` be an additive monoid with a degree `gr : H →+ ℤ` and an action `a : H →+ ℝ`. Tau Ceti's
Novikov series `TauCeti.NovikovSeries R H a` are the formal sums `∑ c_h h` with finitely many
nonzero coefficients below every action level. This file defines the subalgebra
`SymplecticGeometry.novikovRing R gr a` of the series whose support meets only finitely many
degrees, which is Pardon's graded Novikov ring `R[[H]]` when `H` is a group. Its product is that
of the Novikov series.

## Main definitions

* `SymplecticGeometry.novikovRing R gr a`: the Novikov series supported in finitely many degrees,
  the supremum of Tau Ceti's homogeneous pieces `TauCeti.NovikovSeries.gradeBy R a gr k`.
* `SymplecticGeometry.novikovRing.gradeBy R gr a k`: its elements of degree `k`.

## Main results

* `SymplecticGeometry.mem_novikovRing_iff`: a series lies in the ring exactly when its support
  meets finitely many degrees.
* `SymplecticGeometry.novikovRing.gradedAlgebra`: the degrees make `novikovRing R gr a` a graded
  algebra; the component of degree `k` of an element is Tau Ceti's
  `TauCeti.NovikovSeries.gradeProj` (`SymplecticGeometry.novikovRing.coe_decompose_apply`).

With zero differential the ring is a differential graded algebra, by Tau Ceti's
`TauCeti.isDGAlgebra_zero` applied to this grading (see the `example` at the end of the file).

The proof of `SymplecticGeometry.novikovRing.gradeProj_coe_coeAddMonoidHom` follows that of Tau
Ceti's `TauCeti.NovikovSeries.gradeProj_coeAddMonoidHom`, for the pieces of the subalgebra.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 7.7.2.
-/

public section

noncomputable section

open TauCeti TauCeti.NovikovSeries
open scoped DirectSum

namespace SymplecticGeometry

variable (R : Type*) {H : Type*} [CommSemiring R] [AddMonoid H] (gr : H →+ ℤ) (a : H →+ ℝ)

/-- The finitely graded Novikov ring: the Novikov series over `R` on `H` with action `a` whose
support meets only finitely many degrees of `gr`, a subalgebra of `TauCeti.NovikovSeries R H a`.
For a group `H` and homomorphisms `gr` and `a`, this is the graded ring `R[[H]]` of formal sums
with finitely many degrees and finitely many terms below every action level.

Milestone: *Homology groups of a flow category diagram* (`N2992`, `HMKGQ@1`), the statement that
the completion of a group is a graded ring. -/
def novikovRing : Subalgebra R (NovikovSeries R H a) :=
  (⨆ k, gradeBy R a gr k).toSubalgebra
    (Submodule.mem_iSup_of_mem 0 SetLike.GradedOne.one_mem)
    fun x y hx hy => by
      rw [mem_iSup_gradeBy_iff_finite] at hx hy ⊢
      refine ((hx.add hy).subset ?_)
      rw [← Set.image_add gr]
      exact Set.image_mono (support_mul_subset x y)

variable {R gr a}

/-- As a submodule, the finitely graded Novikov ring is the supremum of the homogeneous pieces. -/
theorem toSubmodule_novikovRing :
    Subalgebra.toSubmodule (novikovRing R gr a) = ⨆ k, gradeBy R a gr k :=
  Submodule.toSubalgebra_toSubmodule _ _ _

/-- A Novikov series lies in the finitely graded Novikov ring exactly when its support meets only
finitely many degrees. -/
theorem mem_novikovRing_iff {x : NovikovSeries R H a} :
    x ∈ novikovRing R gr a ↔ (gr '' x.support).Finite := by
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_novikovRing, mem_iSup_gradeBy_iff_finite]

/-- Every homogeneous Novikov series lies in the finitely graded Novikov ring. -/
theorem gradeBy_le_novikovRing (k : ℤ) :
    gradeBy R a gr k ≤ Subalgebra.toSubmodule (novikovRing R gr a) :=
  toSubmodule_novikovRing (R := R) (gr := gr) (a := a) ▸ le_iSup (gradeBy R a gr ·) k

/-- The homogeneous components of every Novikov series lie in the finitely graded Novikov ring. -/
theorem gradeProj_mem_novikovRing (k : ℤ) (x : NovikovSeries R H a) :
    gradeProj R a gr k x ∈ novikovRing R gr a :=
  gradeBy_le_novikovRing k (gradeProj_mem_gradeBy gr k x)

/-- The monomial `r e^h` lies in the finitely graded Novikov ring. -/
theorem single_mem_novikovRing (h : H) (r : R) : single h r ∈ novikovRing R gr a :=
  gradeBy_le_novikovRing (gr h) (single_mem_gradeBy gr h r)

namespace novikovRing

variable (R gr a) in
/-- The elements of degree `k` of the finitely graded Novikov ring: those whose support lies in
the degree `k` part of `H`. -/
def gradeBy (k : ℤ) : Submodule R (novikovRing R gr a) :=
  (NovikovSeries.gradeBy R a gr k).comap (novikovRing R gr a).val.toLinearMap

/-- An element of the finitely graded Novikov ring has degree `k` exactly when it has degree `k`
as a Novikov series. -/
theorem mem_gradeBy_iff {k : ℤ} {x : novikovRing R gr a} :
    x ∈ gradeBy R gr a k ↔ (x : NovikovSeries R H a) ∈ NovikovSeries.gradeBy R a gr k :=
  Iff.rfl

/-- The elements of each degree of the finitely graded Novikov ring form a graded monoid. -/
instance gradeBy.gradedMonoid : SetLike.GradedMonoid (gradeBy R gr a) where
  one_mem := mem_gradeBy_iff.2 SetLike.GradedOne.one_mem
  mul_mem _ _ _ _ hx hy :=
    mem_gradeBy_iff.2 (SetLike.GradedMul.mul_mem (mem_gradeBy_iff.1 hx) (mem_gradeBy_iff.1 hy))

/-- Taking Tau Ceti's homogeneous component of degree `k` of a sum of elements of the finitely
graded Novikov ring, one of each degree, gives the summand of degree `k`. -/
theorem gradeProj_coe_coeAddMonoidHom (x : ⨁ k, gradeBy R gr a k) (k : ℤ) :
    gradeProj R a gr k (DirectSum.coeAddMonoidHom (gradeBy R gr a) x : NovikovSeries R H a) =
      ((x k : novikovRing R gr a) : NovikovSeries R H a) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases hjk : j = k
    · subst hjk
      rw [DirectSum.of_eq_same, gradeProj_eq_self_of_mem_gradeBy (mem_gradeBy_iff.1 y.property)]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjk),
        gradeProj_eq_zero_of_mem_gradeBy hjk (mem_gradeBy_iff.1 y.property),
        ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy, DirectSum.add_apply, AddMemClass.coe_add]

/-- The finitely graded Novikov ring is the internal direct sum of its elements of each degree. -/
theorem isInternal_gradeBy : DirectSum.IsInternal (gradeBy R gr a) := by
  refine ⟨fun x y hxy => DirectSum.ext fun k => Subtype.ext (Subtype.ext ?_), fun x => ?_⟩
  · rw [← gradeProj_coe_coeAddMonoidHom, ← gradeProj_coe_coeAddMonoidHom]
    exact congrArg (fun z : novikovRing R gr a => gradeProj R a gr k (z : NovikovSeries R H a)) hxy
  · have hfin := mem_novikovRing_iff.1 x.property
    refine ⟨∑ k ∈ hfin.toFinset, DirectSum.of (fun k => gradeBy R gr a k) k
      ⟨⟨_, gradeProj_mem_novikovRing k (x : NovikovSeries R H a)⟩,
        mem_gradeBy_iff.2 (gradeProj_mem_gradeBy gr k (x : NovikovSeries R H a))⟩, ?_⟩
    rw [map_sum]
    refine Subtype.ext ?_
    simp only [DirectSum.coeAddMonoidHom_of, AddSubmonoidClass.coe_finsetSum]
    exact sum_gradeProj_eq_self (by simp)

/-- The degrees make the finitely graded Novikov ring a graded algebra. -/
instance gradedAlgebra : GradedAlgebra (gradeBy R gr a) where
  __ := isInternal_gradeBy.chooseDecomposition

/-- The component of degree `k` of an element of the finitely graded Novikov ring is its
homogeneous component `TauCeti.NovikovSeries.gradeProj` of degree `k`. -/
@[simp]
theorem coe_decompose_apply (x : novikovRing R gr a) (k : ℤ) :
    ((DirectSum.decompose (gradeBy R gr a) x k : novikovRing R gr a) : NovikovSeries R H a) =
      gradeProj R a gr k x := by
  have hx := DirectSum.Decomposition.left_inv (ℳ := gradeBy R gr a) x
  rw [DirectSum.Decomposition.decompose'_eq] at hx
  rw [← gradeProj_coe_coeAddMonoidHom, hx]

end novikovRing

/-- With zero differential, the finitely graded Novikov ring is a differential graded algebra. -/
example {R : Type*} [CommRing R] :
    IsDGAlgebra (novikovRing.gradeBy R gr a) (0 : novikovRing R gr a →ₗ[R] novikovRing R gr a) :=
  isDGAlgebra_zero _

end SymplecticGeometry

end
