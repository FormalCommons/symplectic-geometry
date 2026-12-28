/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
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
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_isStableAttached_sum_eq_sum_sum`: one tree made
  of any nonempty such family; a family of one tree gives that tree.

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
* the non-constant spheres of `R` are those of the trees `S k`, with the same maps
  (`HasSameSpheres`);
* a sum over the spheres of `R` of a function `F` that vanishes on constant maps is the sum over
  `k` of the sums over the spheres of `S k`. -/
theorem exists_join_const_root (w₀ : ℝ × ℝ) {κ : Type} [Fintype κ] (hκ : 2 ≤ Nat.card κ)
    (S : κ → BubbleLevelTree 0) {V : ∀ k, (S k).ι → OnePoint ℂ → M} (m : M)
    (hS : ∀ k, (S k).IsStableAttached (V k) m) :
    ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M) (ι : ∀ k, (S k).ι ↪ R.ι),
      U R.root = (fun _ ↦ m) ∧ R.IsAttached U ∧
      R.IsStable U ∧
      (∀ k, R.IsFullSubtreeEmbedding U (S k) (V k) (ι k)) ∧
      (∀ x, U x = (fun _ ↦ m) ∨ ∃ k j, U x = V k j) ∧
      HasSameSpheres U (Sigma.uncurry V) ∧
      HasSphereSum U fun F ↦ ∑ k, ∑ j, F (V k j) := by
  have hV k := (hS k).isAttached
  have hVm k := (hS k).apply_root_infty
  have hstab k := (hS k).isStable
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
  refine ⟨_, _, _, ?_, H.isAttached, ⟨fun x hx ↦ ?_⟩, H.inr, fun x ↦ ?_, ?_⟩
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
  · -- The non-constant spheres are those of the trees `S k`, since the new root is constant.
    refine (fun h ↦ ⟨h, h.hasSphereSum.trans (hasSphereSum_iff.2 fun F _ ↦ Fintype.sum_sigma _)⟩)
      ((hasSameSpheres_hangSphere _ V).trans
        (hasSameSpheres_comp_of_injective _ Sum.inr_injective fun y hy ↦ ?_).symm)
    rcases y with x | x
    exacts [(hy m rfl).elim, ⟨x, rfl⟩]

/-- **A nonempty family of trees of spheres made into one tree.** Let `S k`, for `k` in a
nonempty finite type `κ`, be trees with attached spheres `V k`, every level of which with a
constant sphere has at least two children, and whose root spheres all take the value `m` at `∞`.
Then there are a tree `R` with attached spheres `U`, whose root sphere takes the value `m` at
`∞` and every level of which with a constant sphere has at least two children, such that every
sphere of `R` is the constant map `m` or a sphere `V k j` of one of the trees `S k`, the
non-constant spheres of `R` are those of the trees `S k`, with the same maps (`HasSameSpheres`),
and a sum over the spheres of `R` of a function `F` that vanishes on constant maps is the sum over
`k` of the sums over the spheres of `S k`. If `κ` has one element `k`, this is `S k` itself;
otherwise it is `exists_join_const_root`. -/
theorem exists_isStableAttached_sum_eq_sum_sum {κ : Type} [Fintype κ] [Nonempty κ]
    (S : κ → BubbleLevelTree 0) {V : ∀ k, (S k).ι → OnePoint ℂ → M} (m : M)
    (hS : ∀ k, (S k).IsStableAttached (V k) m) :
    ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
      R.IsStableAttached U m ∧ (∀ x, U x = (fun _ ↦ m) ∨ ∃ k j, U x = V k j) ∧
      HasSameSpheres U (Sigma.uncurry V) ∧
      HasSphereSum U fun F ↦ ∑ k, ∑ j, F (V k j) := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  by_cases hκ : 2 ≤ Nat.card κ
  · obtain ⟨R, U, -, hU, hUA, hUS, -, hUV, hsame, hF⟩ := exists_join_const_root 0 hκ S m hS
    exact ⟨R, U, ⟨hUA, by rw [hU], hUS⟩, hUV, hsame, hF⟩
  · -- A single tree is taken as it is.
    have : Subsingleton κ := Finite.card_le_one_iff_subsingleton.1 (by omega)
    exact ⟨S k₀, V k₀, hS k₀, fun j ↦ .inr ⟨k₀, j, rfl⟩,
      hasSameSpheres_comp_of_injective (Sigma.uncurry V) sigma_mk_injective fun ⟨k, j⟩ _ ↦ by
        obtain rfl := Subsingleton.elim k k₀
        exact ⟨j, rfl⟩,
      hasSphereSum_iff.2 fun F _ ↦ (Fintype.sum_subsingleton (fun k ↦ ∑ j, F (V k j)) k₀).symm⟩

end SymplecticGeometry.Floer.BubbleLevelTree

end
