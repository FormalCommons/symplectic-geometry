/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import SymplecticGeometry.RingTheory.NovikovSeries.Opposite
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra
public import TauCeti.RingTheory.NovikovSeries.Grading
import SymplecticGeometry.Algebra.DirectSum.Comap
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

## Main results

* `TauCeti.NovikovSeries.coeAddMonoidHom_gradeBy_injective`: a sum of homogeneous Novikov series,
  one of each degree, determines its summands.
* `SymplecticGeometry.mem_novikovRing_iff`: a series lies in the ring exactly when its support
  meets finitely many degrees.
* `SymplecticGeometry.novikovRing.gradedAlgebra`: the degrees make `novikovRing R gr a` a graded
  algebra, for Tau Ceti's grading `Subalgebra.grading` induced by the pieces
  `TauCeti.NovikovSeries.gradeBy R a gr k`; the component of degree `k` of an element is Tau Ceti's
  `TauCeti.NovikovSeries.gradeProj` (`SymplecticGeometry.novikovRing.coe_decompose_apply`).
* `SymplecticGeometry.novikovRing.opToNovikovSeries`: an element of the opposite of the finitely
  graded Novikov ring of `Hᵃᵒᵖ`, read as the Novikov series on `H` with the same coefficients, an
  `R`-algebra homomorphism; with `SymplecticGeometry.novikovRing.coeff_opToNovikovSeries` and
  `SymplecticGeometry.novikovRing.finite_image_support_opToNovikovSeries`.

With zero differential the ring is a differential graded algebra, by Tau Ceti's
`TauCeti.isDGAlgebra_zero` applied to this grading (see the `example` at the end of the file).

The internal grading `SymplecticGeometry.novikovRing.isInternal_grading` comes from
`DirectSum.isInternal_submodule_comap_of_injective`, since the sum of Tau Ceti's homogeneous pieces
is direct over any semiring (`TauCeti.NovikovSeries.coeAddMonoidHom_gradeBy_injective`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 7.7.2.
-/

public section

noncomputable section

open TauCeti TauCeti.NovikovSeries
open scoped DirectSum

namespace TauCeti.NovikovSeries

variable {R H ι : Type*} [Semiring R] [AddZeroClass H] {N : H →+ ℝ} [DecidableEq ι]

/-- A sum of homogeneous Novikov series, one of each degree, determines its summands: the sum of
the homogeneous pieces is direct. -/
theorem coeAddMonoidHom_gradeBy_injective (f : H → ι) :
    Function.Injective (DirectSum.coeAddMonoidHom (gradeBy R N f)) := fun x y hxy =>
  DirectSum.ext fun i => Subtype.ext <| by
    rw [← gradeProj_coeAddMonoidHom, ← gradeProj_coeAddMonoidHom, hxy]

end TauCeti.NovikovSeries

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
@[simp]
theorem gradeBy_le_novikovRing (k : ℤ) :
    gradeBy R a gr k ≤ Subalgebra.toSubmodule (novikovRing R gr a) :=
  toSubmodule_novikovRing (R := R) (gr := gr) (a := a) ▸ le_iSup (gradeBy R a gr ·) k

/-- The homogeneous components of every Novikov series lie in the finitely graded Novikov ring. -/
@[simp]
theorem gradeProj_mem_novikovRing (k : ℤ) (x : NovikovSeries R H a) :
    gradeProj R a gr k x ∈ novikovRing R gr a :=
  gradeBy_le_novikovRing k (gradeProj_mem_gradeBy gr k x)

/-- The monomial `r e^h` lies in the finitely graded Novikov ring. -/
@[simp]
theorem single_mem_novikovRing (h : H) (r : R) : single h r ∈ novikovRing R gr a :=
  gradeBy_le_novikovRing (gr h) (single_mem_gradeBy gr h r)

namespace novikovRing

/-- The finitely graded Novikov ring is the internal direct sum of its elements of each degree. -/
theorem isInternal_grading :
    DirectSum.IsInternal ((novikovRing R gr a).grading (gradeBy R a gr)) := by
  have hg : (novikovRing R gr a).grading (gradeBy R a gr) =
      fun k => (gradeBy R a gr k).comap (novikovRing R gr a).val.toLinearMap :=
    funext fun _ => Submodule.ext fun _ => by simp
  rw [hg]
  exact DirectSum.isInternal_submodule_comap_of_injective
    (coeAddMonoidHom_gradeBy_injective gr) (f := (novikovRing R gr a).val.toLinearMap)
    Subtype.val_injective (by
      rw [AlgHom.toLinearMap_eq_coe, ← Subalgebra.toSubmodule_subtype, Submodule.range_subtype,
        toSubmodule_novikovRing])

/-- The degrees make the finitely graded Novikov ring a graded algebra. -/
instance gradedAlgebra : GradedAlgebra ((novikovRing R gr a).grading (gradeBy R a gr)) where
  __ := isInternal_grading.chooseDecomposition

/-- The component of degree `k` of an element of the finitely graded Novikov ring is its
homogeneous component `TauCeti.NovikovSeries.gradeProj` of degree `k`. -/
@[simp]
theorem coe_decompose_apply (x : novikovRing R gr a) (k : ℤ) :
    ((DirectSum.decompose ((novikovRing R gr a).grading (gradeBy R a gr)) x k :
        novikovRing R gr a) : NovikovSeries R H a) =
      gradeProj R a gr k x := by
  classical
  conv_rhs =>
    rw [← DirectSum.sum_support_decompose ((novikovRing R gr a).grading (gradeBy R a gr)) x]
  simp only [AddSubmonoidClass.coe_finsetSum]
  rw [map_sum, Finset.sum_eq_single k]
  · exact (gradeProj_eq_self_of_mem_gradeBy ((Subalgebra.mem_grading_iff _ _).1
      (DirectSum.decompose ((novikovRing R gr a).grading (gradeBy R a gr)) x k).property)).symm
  · intro i _ hik
    exact gradeProj_eq_zero_of_mem_gradeBy hik ((Subalgebra.mem_grading_iff _ _).1
      (DirectSum.decompose ((novikovRing R gr a).grading (gradeBy R a gr)) x i).property)
  · intro hk
    rw [DFinsupp.notMem_support_iff.1 hk, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      map_zero]

section Opposite

open AddOpposite

variable {N : H →+ ℝ} {G : Hᵃᵒᵖ →+ ℤ} {N' : Hᵃᵒᵖ →+ ℝ} (hN : ∀ h, N' (op h) = N h)

/-- An element of the opposite of the finitely graded Novikov ring of `Hᵃᵒᵖ`, read as the Novikov
series on `H` with the same coefficients, through `TauCeti.NovikovSeries.opAlgEquiv`: an
`R`-algebra homomorphism to the Novikov series on `H`. -/
def opToNovikovSeries : (novikovRing R G N')ᵐᵒᵖ →ₐ[R] NovikovSeries R H N :=
  (AlgEquiv.opOp R (NovikovSeries R H N)).symm.toAlgHom.comp
    (AlgHom.op ((NovikovSeries.opAlgEquiv hN).symm.toAlgHom.comp (novikovRing R G N').val))

/-- The coefficient at `h` of the series that `b` gives is the coefficient of `b` at `op h`. -/
@[simp]
theorem coeff_opToNovikovSeries (b : (novikovRing R G N')ᵐᵒᵖ) (h : H) :
    (opToNovikovSeries hN b).coeff h = (b.unop : NovikovSeries R Hᵃᵒᵖ N').coeff (op h) :=
  NovikovSeries.coeff_unop_opAlgEquiv_symm hN (b.unop : NovikovSeries R Hᵃᵒᵖ N') h

/-- The series that an element of the Novikov ring gives meets finitely many degrees of
`G ∘ op`. -/
theorem finite_image_support_opToNovikovSeries (b : (novikovRing R G N')ᵐᵒᵖ) :
    ((fun h => G (op h)) '' (opToNovikovSeries hN b).support).Finite := by
  refine (mem_novikovRing_iff.1 b.unop.property).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  refine ⟨op h, ?_, rfl⟩
  rw [NovikovSeries.mem_support] at hh ⊢
  rwa [coeff_opToNovikovSeries] at hh

end Opposite

end novikovRing

/-- With zero differential, the finitely graded Novikov ring is a differential graded algebra. -/
example {R : Type*} [CommRing R] :
    IsDGAlgebra ((novikovRing R gr a).grading (gradeBy R a gr))
      (0 : novikovRing R gr a →ₗ[R] novikovRing R gr a) :=
  isDGAlgebra_zero _

end SymplecticGeometry

end
