/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Basic

/-!
# Several trees of spheres joined under a constant root level

Let `S k`, for `k` in a finite type `κ` with at least two elements, be trees of bubble levels
carrying attached spheres `V k`, every constant level of which has at least two children, and whose
root spheres all take the same value `m` at `∞`. Then the trees `S k` can be hung, at pairwise
distinct points, from a new root level whose sphere is the constant map `m`. The result is again a
tree of attached spheres whose constant levels have at least two children (the new root has one
child for each `k`), each `S k` sits in it as a full subtree, each of its spheres is the constant
map `m` or a sphere of one of the trees `S k`, so that a property of spheres that the constant maps
have passes to it, and a sum over its spheres of a function that vanishes on constant maps is the
sum of the sums over the spheres of the trees `S k`.

In the limit of a sequence of Floer trajectories, this places the trees of the children of a sphere
component whose nodes on the component tend to `∞`: their root spheres take one value there.

The tree is `SymplecticGeometry.Floer.BubbleLevelTree.hang` applied to the tree
`SymplecticGeometry.Floer.BubbleLevelTree.single` with one level and the constant sphere `m`, at
pairwise distinct points, so that no tree of constant levels is needed where several points meet.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.exists_join_const_root`: the trees `S k` joined under
  a new root level with the constant sphere `m`.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_isAttached_sum_eq_sum_sum`: one tree made of
  any nonempty such family; a family of one tree gives that tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.forall_of_forall_sum_eq_sum_sum`: a property that
  holds on constant maps and on the spheres of the family holds on the spheres of that tree.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Function
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {M : Type*}

/-- **Trees of spheres joined under a constant root level.** Let `S k`, for `k` in a finite type
`κ` with at least two elements, be trees with attached spheres `V k`, every level of which with a
constant sphere has at least two children, and whose root spheres all take the value `m` at `∞`.
Then there are a tree `R` pinned at `w₀`, with spheres `U`, and embeddings `ι k` of the levels of
the trees `S k`, such that:

* the root sphere of `R` is the constant map `m`;
* the spheres `U` are attached;
* every level of `R` with a constant sphere has at least two children;
* each `S k` is a full subtree of `R` through `ι k`, with its spheres;
* every sphere of `R` is the constant map `m` or a sphere `V k j` of one of the trees `S k`;
* a sum over the spheres of `R` of a function `F` that vanishes on constant maps is the sum over
  `k` of the sums over the spheres of `S k`. -/
theorem exists_join_const_root (w₀ : ℝ × ℝ) {κ : Type} [Fintype κ] (hκ : 2 ≤ Nat.card κ)
    (S : κ → BubbleLevelTree 0) {V : ∀ k, (S k).ι → OnePoint ℂ → M} (m : M)
    (hV : ∀ k, (S k).IsAttached (V k)) (hVm : ∀ k, V k (S k).root ∞ = m)
    (hstab : ∀ k j, (∀ z z', V k j z = V k j z') →
      2 ≤ Nat.card {r // (S k).parent r = some j}) :
    ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M) (ι : ∀ k, (S k).ι ↪ R.ι),
      U R.root = (fun _ ↦ m) ∧ R.IsAttached U ∧
      (∀ x, (∀ z z', U x z = U x z') → 2 ≤ Nat.card {r // R.parent r = some x}) ∧
      (∀ k, R.IsFullSubtreeEmbedding U (S k) (V k) (ι k)) ∧
      (∀ x, U x = (fun _ ↦ m) ∨ ∃ k j, U x = V k j) ∧
      ∀ {β : Type*} [AddCommMonoid β] (F : (OnePoint ℂ → M) → β), (∀ m, F (fun _ ↦ m) = 0) →
        ∑ x, F (U x) = ∑ k, ∑ j, F (V k j) := by
  -- The trees hang at pairwise distinct points of the real axis.
  let q : κ → ℝ × ℝ := fun k ↦ (((Fintype.equivFin κ k : ℕ) : ℝ), 0)
  have hq : Injective q := fun k k' h ↦ (Fintype.equivFin κ).injective
    (Fin.ext (Nat.cast_injective (congrArg Prod.fst h)))
  -- So no point is the image of two of them, and no tree of constant levels is needed.
  have hP (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}) : False :=
    (Finite.card_le_one_iff_subsingleton.2
      ⟨fun a b ↦ Subtype.ext (hq (a.property.trans b.property.symm))⟩).not_gt p.property
  have hqw : ∀ b j, (single w₀).parent j = some () → (single w₀).w j ≠ q b :=
    fun _ _ h ↦ by simp at h
  let P (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}) : BubbleLevelTree p.val := (hP p).elim
  let e (p) : {b // q b = p.val} ↪ (P p).ι := (hP p).elim
  have hl : ∀ p b, e p b ≠ (P p).root := fun p ↦ (hP p).elim
  have hleaf : ∀ p b r, (P p).parent r ≠ some (e p b) := fun p ↦ (hP p).elim
  have H := isHangEmbedding_hang (P := P) (e := e) (hl := hl) (hleaf := hleaf) (hqw := hqw)
    (isAttached_const (single w₀) m) hV hVm
  refine ⟨_, _, _, ?_, H.isAttached, fun x hx ↦ ?_, H.inr, fun x ↦ ?_, fun F hF ↦ ?_⟩
  · rw [H.root_eq]
    exact H.inl.sphere_eq ()
  · by_cases hxr : x = (single w₀).hangInl () q hqw S P e hl hleaf ()
    · -- The new root has the root of every tree `S k` as a child.
      subst hxr
      refine hκ.trans (Nat.card_le_card_of_injective
        (fun k ↦ ⟨_, hang_parent_hangInr_root_of_forall _ _ _ _ _ _ _ _ _ (b := k)
          fun _ h ↦ hq h⟩) fun k k' h ↦ ?_)
      exact ((hangInr_inj _ _ _ _ _ _ _ _ _).1 (congrArg Subtype.val h)).1
    · exact two_le_natCard_hang_of_hangSphere_eq (fun p ↦ (hP p).elim) x
        (fun ⟨⟩ ha ↦ (hxr ha.symm).elim) hstab hx
  · -- A level is the new root, whose sphere is the constant `m`, or a level of some `S k`.
    induction x using hang_induction with
    | inl a => exact .inl (hangSphere_hangInl ..)
    | inr k j => exact .inr ⟨k, j, hangSphere_hangInr ..⟩
    | const p => exact (hP p).elim
  · rw [sum_hangSphere F hF]
    simp [hF]

/-- **A property passed on through an identity of sums.** Let `U x`, for `x` in a finite type,
and `V k j`, for `k` and `j` in finite types, be such that, for every `ℕ`-valued function `G`
that vanishes on a set `C`, the sum of `G` over the `U x` is the sum over `k` of the sums of `G`
over the `V k j`. Then a property `P` that holds on `C` and on every `V k j` holds on every `U x`:
apply the identity to the function that is `0` where `P` holds and `1` elsewhere.

With `C` the constant maps, this passes a property of spheres, such as smoothness, to a tree
whose sums over its spheres are those of a family of trees. -/
theorem forall_of_forall_sum_eq_sum_sum {α ι κ : Type*} [Fintype ι] [Fintype κ]
    {τ : κ → Type*} [∀ k, Fintype (τ k)] {C : Set α} {U : ι → α} {V : ∀ k, τ k → α}
    (h : ∀ G : α → ℕ, (∀ c ∈ C, G c = 0) → ∑ x, G (U x) = ∑ k, ∑ j, G (V k j))
    {P : α → Prop} (hC : ∀ c ∈ C, P c) (hV : ∀ k j, P (V k j)) (x : ι) : P (U x) := by
  classical
  have h' := h (fun w ↦ if P w then 0 else 1) fun c hc ↦ by simp [hC c hc]
  simp only [hV, ite_true, Finset.sum_const_zero] at h'
  by_contra hx
  simpa [hx] using Finset.sum_eq_zero_iff.1 h' x (Finset.mem_univ x)

/-- **A nonempty family of trees of spheres made into one tree.** Let `S k`, for `k` in a
nonempty finite type `κ`, be trees with attached spheres `V k`, every level of which with a
constant sphere has at least two children, and whose root spheres all take the value `m` at `∞`.
Then there are a tree `R` with attached spheres `U`, whose root sphere takes the value `m` at
`∞` and every level of which with a constant sphere has at least two children, such that every
sphere of `R` is the constant map `m` or a sphere `V k j` of one of the trees `S k`, and a sum
over the spheres of `R` of a function `F` that vanishes on constant maps is the sum over `k` of
the sums over the spheres of `S k`. If `κ` has one element `k`, this is `S k` itself; otherwise
it is `exists_join_const_root`. -/
theorem exists_isAttached_sum_eq_sum_sum {κ : Type} [Fintype κ] [Nonempty κ]
    (S : κ → BubbleLevelTree 0) {V : ∀ k, (S k).ι → OnePoint ℂ → M} (m : M)
    (hV : ∀ k, (S k).IsAttached (V k)) (hVm : ∀ k, V k (S k).root ∞ = m)
    (hstab : ∀ k j, (∀ z z', V k j z = V k j z') →
      2 ≤ Nat.card {r // (S k).parent r = some j}) :
    ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
      U R.root ∞ = m ∧ R.IsAttached U ∧
      (∀ x, (∀ z z', U x z = U x z') → 2 ≤ Nat.card {r // R.parent r = some x}) ∧
      (∀ x, U x = (fun _ ↦ m) ∨ ∃ k j, U x = V k j) ∧
      ∀ {β : Type*} [AddCommMonoid β] (F : (OnePoint ℂ → M) → β), (∀ m, F (fun _ ↦ m) = 0) →
        ∑ x, F (U x) = ∑ k, ∑ j, F (V k j) := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  by_cases hκ : 2 ≤ Nat.card κ
  · obtain ⟨R, U, -, hU, hUA, hUS, -, hUV, hF⟩ := exists_join_const_root 0 hκ S m hV hVm hstab
    exact ⟨R, U, by rw [hU], hUA, hUS, hUV, hF⟩
  · -- A single tree is taken as it is.
    have : Subsingleton κ := Finite.card_le_one_iff_subsingleton.1 (by omega)
    exact ⟨S k₀, V k₀, hVm k₀, hV k₀, hstab k₀, fun j ↦ .inr ⟨k₀, j, rfl⟩, fun F _ ↦
      (Fintype.sum_subsingleton (fun k ↦ ∑ j, F (V k j)) k₀).symm⟩

end SymplecticGeometry.Floer.BubbleLevelTree

end
