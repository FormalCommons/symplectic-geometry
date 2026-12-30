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
`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_bicartSq` adds one point at a time.

Unlike Tau Ceti's stalkwise vanishing criteria
(`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_exactAt_singleton_of_le`), this needs
neither a lower bound on the cohomology nor vanishing in the degrees below `i`, and it holds in
any abelian category.

## Main results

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

/-- In a homotopy K-sheaf, the cohomology of `F(⋃_{x ∈ s} {x})` vanishes in degree `i` for a
finite set `s` of points at each of which the stalk `F({x})` has no cohomology in degree `i`. -/
theorem IsHomotopyKSheaf.exactAt_finsetSup_singleton (hF : F.IsHomotopyKSheaf) {i : ℤ}
    (s : Finset X) (h : ∀ x ∈ s, (F.obj (op {x})).ExactAt i) :
    (F.obj (op (s.sup fun x ↦ ({x} : Compacts X)))).ExactAt i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hF.acyclic_bot i
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    -- `{a}` is disjoint from the other points, so the intersection is `⊥`
    have hbot : ({a} : Compacts X) ⊓ s.sup (fun x ↦ ({x} : Compacts X)) = ⊥ :=
      Compacts.ext (by simpa [Compacts.coe_finset_sup] using ha)
    exact hF.exactAt_of_bicartSq ⟨rfl, rfl⟩ (sub_add_cancel i 1)
      (hbot ▸ hF.acyclic_bot (i - 1)) (h a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

/-- **Finite compact sets.** In a homotopy K-sheaf of cochain complexes on a Hausdorff space, if
`K` is a finite compact set and the cohomology of the stalk `F({x})` vanishes in degree `i` at
every point `x ∈ K`, then the cohomology of `F(K)` vanishes in degree `i`. -/
theorem IsHomotopyKSheaf.exactAt_of_finite (hF : F.IsHomotopyKSheaf) {K : Compacts X}
    (hK : (K : Set X).Finite) {i : ℤ} (h : ∀ x ∈ K, (F.obj (op {x})).ExactAt i) :
    (F.obj (op K)).ExactAt i := by
  have hKs : K = hK.toFinset.sup fun x ↦ ({x} : Compacts X) :=
    Compacts.ext (by ext; simp [Compacts.coe_finset_sup])
  rw [hKs]
  exact hF.exactAt_finsetSup_singleton _ fun x hx ↦ h x (hK.mem_toFinset.1 hx)

/-- A pure homotopy K-sheaf has, on every finite compact set `K`, cohomology only in degree `0`:
the cohomology of `F(K)` vanishes in every degree `i ≠ 0`. -/
theorem IsPure.exactAt_of_finite (hF : F.IsPure) {K : Compacts X} (hK : (K : Set X).Finite)
    {i : ℤ} (hi : i ≠ 0) : (F.obj (op K)).ExactAt i :=
  hF.toIsHomotopyKSheaf.exactAt_of_finite hK fun x _ ↦ hF.exactAt_singleton x hi

end TopCat.KPresheaf

end
