/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic

/-!
# Vanishing of cohomology of homotopy K-sheaves on finite compact sets

Let `F` be a homotopy K-sheaf of cochain complexes on a Hausdorff space
(`TopCat.KPresheaf.IsHomotopyKSheaf`, Pardon, Definition A.2.5). On a finite compact set `K`
the cohomology of `F(K)` in a degree `i` vanishes as soon as that of every stalk `F({x})`,
`x ∈ K`, vanishes in degree `i`. Points of a Hausdorff space are disjoint compact sets, so the
Mayer–Vietoris square of `F` for `{x}` and a finite set not containing `x` has the acyclic corner
`F(∅)`, and Tau Ceti's Mayer–Vietoris step
`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_bicartSq` adds one point at a time. The induction
is proved for any finite family of pairwise disjoint compact sets, and follows the finite-union
step in the proof of Tau Ceti's `TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_mem_nhds`,
here applied to disjoint pieces.

Unlike Tau Ceti's stalkwise vanishing criteria
(`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_exactAt_singleton_of_le`), this needs
neither a lower bound on the cohomology nor vanishing in the degrees below `i`, and it holds in
any abelian category.

## Main results

* `TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_finsetSup`: vanishing in one degree on a finite
  union of pairwise disjoint compact sets from vanishing on each of them.
* `TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_finite`: vanishing in one degree on a finite
  compact set from vanishing at its points.
* `TopCat.KPresheaf.IsPure.exactAt_of_finite`: a pure homotopy K-sheaf
  (`TopCat.KPresheaf.IsPure`, Pardon, Definition A.5.1) has cohomology only in degree `0` on
  every finite compact set.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.2 and A.5.
-/

public section

open CategoryTheory Opposite TopologicalSpace HomologicalComplex

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]
  {F : KPresheaf (CochainComplex C ℤ) X}

/-- In a homotopy K-sheaf, if `K` and `L` are disjoint compact sets and the cohomology of both
`F(K)` and `F(L)` vanishes in degree `i`, then so does that of `F(K ∪ L)`. -/
theorem IsHomotopyKSheaf.exactAt_sup_of_disjoint (hF : F.IsHomotopyKSheaf) {K L : Compacts X}
    (hKL : Disjoint K L) {i : ℤ} (hK : (F.obj (op K)).ExactAt i)
    (hL : (F.obj (op L)).ExactAt i) : (F.obj (op (K ⊔ L))).ExactAt i :=
  hF.exactAt_of_bicartSq ⟨rfl, rfl⟩ (sub_add_cancel i 1) (hKL.eq_bot ▸ hF.acyclic_bot (i - 1))
    hK hL

/-- In a homotopy K-sheaf, the cohomology of `F(⋃_{j ∈ s} L j)` vanishes in degree `i` for a
finite family of pairwise disjoint compact sets `L j` such that the cohomology of each `F(L j)`
vanishes in degree `i`. -/
theorem IsHomotopyKSheaf.exactAt_finsetSup (hF : F.IsHomotopyKSheaf) {ι : Type*} (s : Finset ι)
    {L : ι → Compacts X} (hs : (s : Set ι).PairwiseDisjoint L) {i : ℤ}
    (h : ∀ j ∈ s, (F.obj (op (L j))).ExactAt i) : (F.obj (op (s.sup L))).ExactAt i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hF.acyclic_bot i
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hs
    rw [Finset.sup_insert]
    exact hF.exactAt_sup_of_disjoint
      (Finset.disjoint_sup_right.2 fun j hj ↦ hs.2 j hj (ne_of_mem_of_not_mem hj ha).symm)
      (h a (Finset.mem_insert_self a s)) (ih hs.1 fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Finite compact sets.** In a homotopy K-sheaf of cochain complexes on a Hausdorff space, if
`K` is a finite compact set and the cohomology of the stalk `F({x})` vanishes in degree `i` at
every point `x ∈ K`, then the cohomology of `F(K)` vanishes in degree `i`. -/
theorem IsHomotopyKSheaf.exactAt_of_finite (hF : F.IsHomotopyKSheaf) {K : Compacts X}
    (hK : (K : Set X).Finite) {i : ℤ} (h : ∀ x ∈ K, (F.obj (op {x})).ExactAt i) :
    (F.obj (op K)).ExactAt i := by
  have hKs : K = hK.toFinset.sup fun x ↦ ({x} : Compacts X) :=
    Compacts.ext (by ext; simp [Compacts.coe_finset_sup])
  rw [hKs]
  refine hF.exactAt_finsetSup _ (fun x _ y _ hxy ↦ ?_) fun x hx ↦ h x (hK.mem_toFinset.1 hx)
  rw [Function.onFun, disjoint_iff]
  exact Compacts.ext (by simpa using hxy.symm)

/-- A pure homotopy K-sheaf has, on every finite compact set `K`, cohomology only in degree `0`:
the cohomology of `F(K)` vanishes in every degree `i ≠ 0`. -/
theorem IsPure.exactAt_of_finite (hF : F.IsPure) {K : Compacts X} (hK : (K : Set X).Finite)
    {i : ℤ} (hi : i ≠ 0) : (F.obj (op K)).ExactAt i :=
  hF.toIsHomotopyKSheaf.exactAt_of_finite hK fun x _ ↦ hF.exactAt_singleton x hi

end TopCat.KPresheaf

end
