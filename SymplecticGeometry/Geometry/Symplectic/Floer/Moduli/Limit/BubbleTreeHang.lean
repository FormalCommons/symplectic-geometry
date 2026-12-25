/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeReplaceLeaves
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
import SymplecticGeometry.Algebra.BigOperators.Fiber
import SymplecticGeometry.Order.Filter.AtTopBot.Extraction

/-!
# Hanging trees of spheres on a level of a tree, at points that do not bubble

Let `T : BubbleLevelTree w₀` carry attached spheres `u`, and let `i` be one of its levels. Let
`y b ν`, for `b` in a finite type `s`, be points of the plane of `i`, pairwise distinct for each
`ν`, with `y b ν → q b`, where no `q b` is the bubbling point `T.w j` of a child `j` of `i`. Each
`b` comes with a tree `S b : BubbleLevelTree 0` carrying attached spheres `V b`, whose root sphere
takes at `∞` the value of the sphere of `i` at `q b`. In a limit of pseudoholomorphic curves, `i`
is a level carrying a limit sphere, the `y b` are the points at which components are attached to
it, and `S b` is the tree that the limit of the component `b` leaves behind.

`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_graft` hangs all the
trees `S b` on `i`, along a subsequence, in one tree with attached spheres:

* a tree `S b` whose point `y b` is the only one tending to `q b` is grafted onto `i` at `q b`
  (`SymplecticGeometry.Floer.BubbleLevelTree.graft`);
* at a point `p` that is the limit of several `y b`, the tree of rescaled differences of these
  points (`SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_of_tendsto`) is a tree of
  constant levels carrying the constant map at the value of the sphere of `i` at `p`; its leaves
  are replaced by the trees `S b`
  (`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`), and the result is grafted onto `i`
  at `p`.

The trees of rescaled differences at the finitely many points of collision are found along
nested subsequences, which `Filter.extraction_forall_of_finite` turns into one subsequence. The
resulting tree contains `T` and every `S b` as subtrees with their spheres; its spheres are
attached; every added constant level has at least two children; a level with a constant sphere
has at least two children when this holds in `T` and in every `S b`; and a sum over its spheres
of a function that vanishes on constant maps, such as the energy, is the sum over `T` plus the
sums over the `S b`.

The tree is stated for any `BubbleLevelTree`: in the merge of the limits of the components of a
sequence of Floer trajectories, it serves both for the root level carrying the limit sphere of a
component and for the levels of the trees at its bubbling points.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_forall_isRescalingTree`: along one
  subsequence, a tree of rescaled differences at every point that is the limit of several `y b`.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_graft`: the trees
  `S b` hung on the level `i` of `T` at the limits of the points `y b`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Filter Function Set Topology
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*}

/-- **Trees of rescaled differences at every point of collision, along one subsequence.** Let
`y b ν`, for `b` in a finite type `s`, be points of the plane, pairwise distinct for each `ν`,
with `y b ν → q b`. Then along one subsequence `φ`, at every point `p` that is the limit of at
least two of them, the points `y b` with `q b = p` form a tree of rescaled differences pinned at
`p` (`SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_of_tendsto`). -/
theorem exists_strictMono_forall_isRescalingTree {s : Type} [Finite s] {y : s → ℕ → ℝ × ℝ}
    (hy : ∀ ν, Injective (y · ν)) {q : s → ℝ × ℝ} (hq : ∀ b, Tendsto (y b) atTop (𝓝 (q b))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p, 1 < Nat.card {b // q b = p} →
      ∃ (P : BubbleLevelTree p) (e : {b // q b = p} ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ)
        (ε : P.ι → ℕ → ℝ), P.IsRescalingTree (fun (b : {b // q b = p}) ν ↦ y b ν) p φ e c ε := by
  classical
  have := Fintype.ofFinite s
  have : Finite {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}} :=
    Set.Finite.to_subtype (s := {p | 1 < Nat.card {b // q b = p}}) ((finite_range q).subset
      fun _ hp ↦ (Nat.card_pos_iff.1 (zero_lt_one.trans hp)).1.elim fun ⟨b, hb⟩ ↦ ⟨b, hb⟩)
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_finite
    (P := fun (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}) φ ↦
      ∃ (P : BubbleLevelTree p.val) (e : {b // q b = p.val} ↪ P.ι)
        (c : P.ι → ℕ → ℝ × ℝ) (ε : P.ι → ℕ → ℝ),
        P.IsRescalingTree (fun (b : {b // q b = p.val}) ν ↦ y b ν) p.val φ e c ε)
    (fun _ _ _ hψ ⟨P, e, c, ε, h⟩ ↦ ⟨P, e, c, ε, h.comp_strictMono hψ⟩)
    (fun p φ hφ ↦ by
      obtain ⟨ψ, hψ, P, e, c, ε, h⟩ :=
        exists_strictMono_bubbleLevelTree_of_tendsto (s := {b // q b = p.val})
          (z := fun b ν ↦ y b (φ ν)) (q := p.val)
          (by rw [← Nat.card_eq_fintype_card]; exact p.property)
          (fun ν a a' h ↦ Subtype.ext (hy (φ ν) h))
          (fun b ↦ by simpa only [b.property, comp_def] using (hq b.val).comp hφ.tendsto_atTop)
          p.val
      exact ⟨ψ, hψ, P, e, _, _, h.of_comp hφ.injective⟩)
  exact ⟨φ, hφ, fun p hp ↦ hP ⟨p, hp⟩⟩

/-- **Hanging trees of spheres on a level of a tree, at points that do not bubble.** Let `T`
carry attached spheres `u`, `i` be a level of `T`, and `y b ν`, for `b` in a finite type `s`,
points of the plane of `i`, pairwise distinct for each `ν`, with `y b ν → q b`, where no `q b` is
the bubbling point of a child of `i`. Let each `b` come with a tree `S b` with attached spheres
`V b` whose root sphere takes at `∞` the value of `u i` at `q b`.

Then along a subsequence `φ` there are a tree `R` with spheres `U`, and embeddings `ιT` of the
levels of `T` and `ιS b` of those of each `S b` into the levels of `R`, such that

* `T` is a subtree of `R` containing its root, with its parents, bubbling points and spheres;
* each `S b` is a subtree of `R`, with the parents and spheres of its levels and the bubbling
  points of those other than its root;
* the spheres `U` are attached;
* when `y b` is the only point tending to `q b`, the root of `S b` is a child of `i` found at
  `q b`;
* at a point `p` that is the limit of several `y b`, there is a tree `P` of rescaled differences
  of these points along `φ` (`IsRescalingTree`) whose constant levels embed in `R` through `ιP`:
  its root as a child of `i`, found at `p`, with its parents and bubbling points, each with the
  constant sphere at the value of `u i` at `p` and with at least two children; and the root of
  each `S b` with `q b = p` takes the place of the leaf of `b` in `P`;
* a level of `R` with a constant sphere has at least two children when this holds in `T` and in
  every `S b`;
* the sum over the spheres of `R` of a function that vanishes on constant maps is the sum over
  the spheres of `T` plus the sums over those of the `S b`. -/
theorem exists_strictMono_isRescalingTree_graft {s : Type} [Fintype s] (T : BubbleLevelTree w₀)
    {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) (i : T.ι) {y : s → ℕ → ℝ × ℝ}
    (hy : ∀ ν, Injective (y · ν)) {q : s → ℝ × ℝ} (hq : ∀ b, Tendsto (y b) atTop (𝓝 (q b)))
    (hqw : ∀ b j, T.parent j = some i → T.w j ≠ q b) {S : s → BubbleLevelTree 0}
    {V : ∀ b, (S b).ι → OnePoint ℂ → M} (hV : ∀ b, (S b).IsAttached (V b))
    (hVq : ∀ b, V b (S b).root ∞ = u i (equivRealProdCLM.symm (q b) : ℂ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
      (ιT : T.ι ↪ R.ι) (ιS : ∀ b, (S b).ι ↪ R.ι),
      R.root = ιT T.root ∧ (∀ a, R.parent (ιT a) = (T.parent a).map ιT) ∧
      (∀ a, R.w (ιT a) = T.w a) ∧ (∀ a, U (ιT a) = u a) ∧
      (∀ b j j', (S b).parent j = some j' → R.parent (ιS b j) = some (ιS b j')) ∧
      (∀ b j, j ≠ (S b).root → R.w (ιS b j) = (S b).w j) ∧ (∀ b j, U (ιS b j) = V b j) ∧
      R.IsAttached U ∧
      (∀ b, (∀ b', q b' = q b → b' = b) →
        R.parent (ιS b (S b).root) = some (ιT i) ∧ R.w (ιS b (S b).root) = q b) ∧
      (∀ p, 1 < Nat.card {b // q b = p} →
        ∃ (P : BubbleLevelTree p) (e : {b // q b = p} ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ)
          (ε : P.ι → ℕ → ℝ), P.IsRescalingTree (fun (b : {b // q b = p}) ν ↦ y b ν) p φ e c ε ∧
          ∃ ιP : {x // x ∉ range e} → R.ι, Injective ιP ∧
            (∀ x, P.parent x.val = none → R.parent (ιP x) = some (ιT i)) ∧
            (∀ x x', P.parent x.val = some x'.val → R.parent (ιP x) = some (ιP x')) ∧
            (∀ x, R.w (ιP x) = P.w x.val) ∧
            (∀ x, U (ιP x) = fun _ ↦ u i (equivRealProdCLM.symm p : ℂ)) ∧
            (∀ x, 2 ≤ Nat.card {r // R.parent r = some (ιP x)}) ∧
            ∀ b x, P.parent (e b) = some x.val →
              R.parent (ιS b (S b).root) = some (ιP x) ∧ R.w (ιS b (S b).root) = P.w (e b)) ∧
      ((∀ a, (∀ z z', u a z = u a z') → 2 ≤ Nat.card {r // T.parent r = some a}) →
        (∀ b j, (∀ z z', V b j z = V b j z') → 2 ≤ Nat.card {r // (S b).parent r = some j}) →
        ∀ x, (∀ z z', U x z = U x z') → 2 ≤ Nat.card {r // R.parent r = some x}) ∧
      ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), (∀ m, f (fun _ ↦ m) = 0) →
        ∑ x ∈ @Finset.univ _ R.fintype, f (U x) = ∑ a, f (u a) + ∑ b, ∑ j, f (V b j) := by
  classical
  -- The points that are the limit of several `y b`, and the `b` alone at their limit.
  have hne {p : ℝ × ℝ} (hp : 1 < Nat.card {b // q b = p}) : ∃ b, q b = p := by
    obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.1 (zero_lt_one.trans hp)).1
    exact ⟨b, hb⟩
  have hsingle {b : s} (hb : ∀ b', q b' = q b → b' = b) {p : ℝ × ℝ}
      (hp : 1 < Nat.card {b // q b = p}) : q b ≠ p := fun h ↦
    (Nat.one_lt_card_fiber_iff q b).1 (h ▸ hp) hb
  have hmult {b : s} (hb : ¬∀ b', q b' = q b → b' = b) : 1 < Nat.card {b' // q b' = q b} :=
    (Nat.one_lt_card_fiber_iff q b).2 hb
  let κ₂ := {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}
  have : Finite κ₂ := Set.Finite.to_subtype (s := {p | 1 < Nat.card {b // q b = p}})
    ((finite_range q).subset fun _ hp ↦ hne hp)
  let := Fintype.ofFinite κ₂
  -- One subsequence along which the points of each such limit form a tree of rescaled
  -- differences.
  obtain ⟨φ, hφ, hP⟩ := exists_strictMono_forall_isRescalingTree hy hq
  choose P e c ε hR using fun p : κ₂ ↦ hP p.val p.property
  have hl (p : κ₂) (b : {b // q b = p.val}) : e p b ≠ (P p).root :=
    fun h ↦ (hR p).root_notMem_range ⟨b, h⟩
  -- The trees of constant levels with the trees `S b` in place of their leaves.
  let S₂ (p : κ₂) : BubbleLevelTree p.val :=
    (P p).replaceLeaves (e p) (hl p) (hR p).parent_ne_some_apply fun b ↦ S b.val
  -- First the trees `S b` alone at their limit are grafted onto `i`, then the trees `S₂ p`.
  let κ₁ := {b : s // ∀ b', q b' = q b → b' = b}
  have hpt₁ : ∀ k k' : κ₁, i = i → q k.val = q k'.val → k = k' :=
    fun k k' _ h ↦ Subtype.ext (k'.property k h)
  have hw₁ : ∀ (k : κ₁) b, T.parent b = some i → T.w b ≠ q k.val := fun k b h ↦ hqw k.val b h
  let R₁ := T.graft (fun _ : κ₁ ↦ i) (fun k ↦ q k.val) (fun k ↦ (S k.val).recenter (q k.val))
    hpt₁ hw₁
  let i₁ : R₁.ι := T.graftInl (fun _ : κ₁ ↦ i) (fun k ↦ q k.val)
    (fun k ↦ (S k.val).recenter (q k.val)) hpt₁ hw₁ i
  have hpt₂ : ∀ p p' : κ₂, i₁ = i₁ → p.val = p'.val → p = p' := fun p p' _ h ↦ Subtype.ext h
  have hw₂ : ∀ (p : κ₂) x, R₁.parent x = some i₁ → R₁.w x ≠ p.val := by
    intro p x hx
    rcases graft_parent_eq_some_graftInl_iff.1 hx with ⟨j, rfl, hj⟩ | ⟨k, -, rfl⟩
    · obtain ⟨b, hb⟩ := hne p.property
      rw [graft_w_graftInl, ← hb]
      exact hqw b j hj
    · rw [graft_w_graftInr, w_root]
      exact hsingle k.property p.property
  let R₂ := R₁.graft (fun _ : κ₂ ↦ i₁) (fun p ↦ p.val) S₂ hpt₂ hw₂
  let inl₁ := T.graftInl (fun _ : κ₁ ↦ i) (fun k ↦ q k.val)
    (fun k ↦ (S k.val).recenter (q k.val)) hpt₁ hw₁
  let inr₁ := T.graftInr (fun _ : κ₁ ↦ i) (fun k ↦ q k.val)
    (fun k ↦ (S k.val).recenter (q k.val)) hpt₁ hw₁
  let inl₂ := R₁.graftInl (fun _ : κ₂ ↦ i₁) (fun p ↦ p.val) S₂ hpt₂ hw₂
  let inr₂ := R₁.graftInr (fun _ : κ₂ ↦ i₁) (fun p ↦ p.val) S₂ hpt₂ hw₂
  let U : R₂.ι → OnePoint ℂ → M :=
    graftSphere (site := fun _ : κ₂ ↦ i₁) (pt := fun p ↦ p.val) (S := S₂) (hpt := hpt₂)
      (hw := hw₂)
      (graftSphere (site := fun _ : κ₁ ↦ i) (pt := fun k ↦ q k.val)
        (S := fun k ↦ (S k.val).recenter (q k.val)) (hpt := hpt₁) (hw := hw₁) u
        fun k ↦ V k.val)
      fun p ↦ replaceLeavesSphere (T := P p) (l := e p) (hl := hl p)
        (hleaf := (hR p).parent_ne_some_apply) (S := fun b ↦ S b.val)
        (fun _ _ ↦ u i (equivRealProdCLM.symm p.val : ℂ)) fun b ↦ V b.val
  let ιT : T.ι ↪ R₂.ι :=
    ⟨fun a ↦ inl₂ (inl₁ a), (graftInl_injective ..).comp (graftInl_injective ..)⟩
  let ιS (b : s) : (S b).ι ↪ R₂.ι :=
    if hb : ∀ b', q b' = q b → b' = b then
      ⟨fun j ↦ inl₂ (inr₁ ⟨b, hb⟩ j), (graftInl_injective ..).comp (graftInr_injective ..)⟩
    else
      ⟨fun j ↦ inr₂ ⟨q b, hmult hb⟩ ((P _).replaceLeavesInr (e _) (hl _)
        (hR _).parent_ne_some_apply (fun b ↦ S b.val) ⟨b, rfl⟩ j),
        (graftInr_injective ..).comp (replaceLeavesInr_injective ..)⟩
  have hιS₁ (b : s) (hb : ∀ b', q b' = q b → b' = b) (j : (S b).ι) :
      ιS b j = inl₂ (inr₁ ⟨b, hb⟩ j) := by
    simp only [ιS, dite_eq_left_of_eq_true (eq_true hb), Embedding.coeFn_mk]
  have hιS₂ (p : κ₂) (b : {b // q b = p.val}) : ∀ j : (S b).ι,
      ιS b j = inr₂ p ((P p).replaceLeavesInr (e p) (hl p) (hR p).parent_ne_some_apply
        (fun b ↦ S b.val) b j) := by
    obtain ⟨p, hp⟩ := p
    obtain ⟨b, hb⟩ := b
    obtain rfl : q b = p := hb
    simp only [ιS, dite_eq_right_of_eq_false (eq_false fun hb ↦ hsingle hb hp rfl),
      Embedding.coeFn_mk, implies_true]
  refine ⟨φ, hφ, R₂, U, ιT, ιS, ?root, ?parentT, ?wT, ?UT, ?parentS, ?wS, ?US, ?att, ?single,
    ?mult, ?stable, ?sum⟩
  case root => exact (graft_root ..).trans (congrArg inl₂ (graft_root ..))
  case parentT =>
    intro a
    simp only [ιT, Embedding.coeFn_mk]
    rw [graft_parent_graftInl, graft_parent_graftInl, Option.map_map, comp_def]
  case wT =>
    intro a
    exact (graft_w_graftInl ..).trans (graft_w_graftInl ..)
  case UT =>
    intro a
    exact (graftSphere_graftInl ..).trans (graftSphere_graftInl ..)
  case parentS =>
    intro b j j' hj
    by_cases hb : ∀ b', q b' = q b → b' = b
    · rw [hιS₁ b hb, hιS₁ b hb]
      rw [graft_parent_graftInl, show R₁.parent (inr₁ ⟨b, hb⟩ j) = some (inr₁ ⟨b, hb⟩ j') from
        graft_parent_graftInr_of_parent_eq_some hj, Option.map_some]
    · rw [hιS₂ ⟨q b, hmult hb⟩ ⟨b, rfl⟩, hιS₂ ⟨q b, hmult hb⟩ ⟨b, rfl⟩]
      exact graft_parent_graftInr_of_parent_eq_some
        (replaceLeaves_parent_replaceLeavesInr_of_parent_eq_some
          (a := (⟨b, rfl⟩ : {b' // q b' = q b})) hj)
  case wS =>
    intro b j hj
    obtain ⟨j', hj'⟩ := (S b).exists_parent_eq_some hj
    by_cases hb : ∀ b', q b' = q b → b' = b
    · rw [hιS₁ b hb]
      exact (graft_w_graftInl ..).trans ((graft_w_graftInr ..).trans
        ((S b).recenter_w_of_parent_eq_some _ hj'))
    · rw [hιS₂ ⟨q b, hmult hb⟩ ⟨b, rfl⟩]
      exact (graft_w_graftInr ..).trans
        (replaceLeaves_w_replaceLeavesInr_of_parent_eq_some
          (a := (⟨b, rfl⟩ : {b' // q b' = q b})) hj')
  case US =>
    intro b j
    by_cases hb : ∀ b', q b' = q b → b' = b
    · rw [hιS₁ b hb]
      exact (graftSphere_graftInl ..).trans (graftSphere_graftInr ..)
    · rw [hιS₂ ⟨q b, hmult hb⟩ ⟨b, rfl⟩]
      exact (graftSphere_graftInr ..).trans (replaceLeavesSphere_replaceLeavesInr ..)
  case att =>
    refine isAttached_graftSphere (isAttached_graftSphere hu
      (fun k ↦ (isAttached_recenter_iff ..).2 (hV k.val)) fun k ↦ hVq k.val)
      (fun p ↦ isAttached_replaceLeavesSphere (isAttached_const _ _) (fun b ↦ hV b.val)
        fun b ↦ by rw [hVq, b.property]) fun p ↦ ?_
    exact (congrFun (replaceLeavesSphere_root ..) ∞).trans
      (congrFun (graftSphere_graftInl ..) _).symm
  case single =>
    intro b hb
    rw [hιS₁ b hb]
    refine ⟨?_, (graft_w_graftInl ..).trans ((graft_w_graftInr ..).trans (w_root _))⟩
    rw [graft_parent_graftInl, show R₁.parent (inr₁ ⟨b, hb⟩ (S b).root) = some i₁ from
      graft_parent_graftInr_root .., Option.map_some]
    -- `ιT i` is `inl₂ i₁` by the local definitions of `ιT` and `i₁`.
    rfl
  case mult =>
    intro p hp
    let p' : κ₂ := ⟨p, hp⟩
    refine ⟨P p', e p', c p', ε p', hR p', fun x ↦ inr₂ p' ((P p').replaceLeavesInl (e p')
      (hl p') (hR p').parent_ne_some_apply (fun b ↦ S b.val) x.val x.property),
      fun x x' h ↦ replaceLeavesInl_injective _ _ _ _ _ (graftInr_injective _ _ _ _ _ _ _ h), ?_,
      fun x x' h ↦ graft_parent_graftInr_of_parent_eq_some
        (replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some x.property h),
      fun x ↦ (graft_w_graftInr ..).trans (replaceLeaves_w_replaceLeavesInl ..),
      fun x ↦ (graftSphere_graftInr ..).trans (replaceLeavesSphere_replaceLeavesInl ..),
      fun x ↦ ((hR p').two_le_natCard x.property).trans
        ((natCard_parent_eq_some_le_natCard_replaceLeaves_parent_eq_some_inl (P p') (e p')
          (hl p') (hR p').parent_ne_some_apply (fun b ↦ S b.val) x.val x.property).trans
          (natCard_parent_eq_some_le_natCard_graft_inr R₁ _ _ S₂ hpt₂ hw₂ p' _)),
      fun b x h ↦ ?_⟩
    · rintro ⟨x, hx⟩ h
      obtain rfl := ((P p').parent_eq_none_iff x).1 h
      dsimp only
      rw [← replaceLeaves_root]
      exact graft_parent_graftInr_root ..
    · rw [hιS₂ p' b]
      exact ⟨graft_parent_graftInr_of_parent_eq_some (replaceLeaves_parent_replaceLeavesInr_root h),
        (graft_w_graftInr ..).trans (replaceLeaves_w_replaceLeavesInr_root ..)⟩
  case stable =>
    intro hT hS x hx
    exact two_le_natCard_graft_of_graftSphere_eq
      (fun a ha ↦ two_le_natCard_graft_of_graftSphere_eq hT (fun k j hj ↦ hS k.val j hj) a ha)
      (fun p j hj ↦ two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq
        (fun x hx _ ↦ (hR p).two_le_natCard hx) (fun b j hj ↦ hS b.val j hj) j hj) x hx
  case sum =>
    intro β _ f hf
    have h₂ (p : κ₂) : ∑ x, f (replaceLeavesSphere (T := P p) (l := e p) (hl := hl p)
        (hleaf := (hR p).parent_ne_some_apply) (S := fun b ↦ S b.val)
        (fun _ _ ↦ u i (equivRealProdCLM.symm p.val : ℂ)) (fun b ↦ V b.val) x) =
        ∑ b : {b // q b = p.val}, ∑ j, f (V b j) := by
      simpa only [hf, Finset.sum_const_zero, add_zero, zero_add] using
        sum_replaceLeavesSphere_add_sum (T := P p) (l := e p) (hl := hl p)
          (hleaf := (hR p).parent_ne_some_apply) (S := fun b ↦ S b.val) f
          (fun _ _ ↦ u i (equivRealProdCLM.symm p.val : ℂ)) (fun b ↦ V b.val)
    rw [sum_graftSphere, sum_graftSphere, Fintype.sum_congr _ _ h₂, add_assoc,
      Fintype.sum_eq_sum_add_sum_sum_fiber q fun b ↦ ∑ j, f (V b j)]

end SymplecticGeometry.Floer.BubbleLevelTree

end
