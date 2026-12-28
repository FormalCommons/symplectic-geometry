/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeReplaceLeaves
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.LevelData
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
import SymplecticGeometry.Algebra.BigOperators.Fiber
public import SymplecticGeometry.SetTheory.Cardinal.NatCard

/-!
# Hanging trees of spheres on a level of a tree, at points that do not bubble

Let `T : BubbleLevelTree w₀` carry attached spheres `u`, and let `i` be one of its levels. Let
`y b ν`, for `b` in a finite type `s`, be points of the plane of `i`, pairwise distinct for each
`ν`, with `y b ν → q b`, where no `q b` is the bubbling point `T.w j` of a child `j` of `i`. Each
`b` comes with a tree `S b : BubbleLevelTree 0` carrying attached spheres `V b`, whose root sphere
takes at `∞` the value of the sphere of `i` at `q b`. In a limit of pseudoholomorphic curves, `i`
is a level carrying a limit sphere, the `y b` are the points at which components are attached to
it, and `S b` is the tree that the limit of the component `b` leaves behind.

The tree `SymplecticGeometry.Floer.BubbleLevelTree.hang` hangs all the trees `S b` on `i`, given
at each point `p` that is the limit of several `y b` a tree `P p` of constant levels whose leaves
`e p b` are the `b` with `q b = p`:

* a tree `S b` whose point `y b` is the only one tending to `q b` is grafted onto `i` at `q b`
  (`SymplecticGeometry.Floer.BubbleLevelTree.graft`);
* at a point `p` that is the limit of several `y b`, the leaves of `P p` are replaced by the trees
  `S b` (`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`), and the result is grafted
  onto `i` at `p`.

The levels of `T`, of the trees `S b` and the constant levels of the trees `P p` are seen in it
through the embeddings `hangInl`, `hangInr` and `hangConst`, and its spheres are `hangSphere`:
those of `T` and of the `S b`, and the constant map at the value of the sphere of `i` at `p` on
the constant levels of `P p`. Every level of `hang` is seen through one of the three embeddings
(`SymplecticGeometry.Floer.BubbleLevelTree.hang_induction`).

`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_graft` takes for `P p`
the tree of rescaled differences of the points tending to `p`
(`SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_of_tendsto`). These trees, at the
finitely many points of collision, come along one subsequence from
`SymplecticGeometry.Floer.exists_strictMono_forall_bubbleLevelTree_of_tendsto`. The resulting tree
contains `T` and every `S b` as subtrees with their spheres, the images of the `S b` being full
subtrees that meet neither the image of `T` nor each other; a level of `T` other than `i` gets
no new children; its spheres are attached; the constant levels of each tree of rescaled
differences embed in it (`SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding`), each
with at least two children; a level with a constant sphere has at least two children when this
holds in every `S b` and at the level of `T` that it is, if any; each of its spheres is constant
or a sphere of `T` or of some `S b`; its non-constant spheres are those of `T` and of the `S b`,
with the same maps (`SymplecticGeometry.Floer.BubbleLevelTree.hasSameSpheres_hangSphere`); and a
sum over its spheres of a function that vanishes on constant maps, such as the energy, is the sum
over `T` plus the sums over the `S b`.

The tree is stated for any `BubbleLevelTree`: in the merge of the limits of the components of a
sequence of Floer trajectories, it serves both for the root level carrying the limit sphere of a
component and for the levels of the trees at its bubbling points.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.hang`: the trees `S b` hung on the level `i` of `T`,
  with its embeddings `hangInl`, `hangInr`, `hangConst` and its spheres `hangSphere`.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsHangEmbedding`: embeddings of a tree `T` and of
  trees `S b` into a tree `R` that hang the `S b` on some levels of `T`: the properties of `R`
  that the theorems hanging trees on one level or on several share, as named fields.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding`: the constant levels of a
  tree of rescaled differences embedded below a level of a tree, with given trees in place of its
  leaves.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.IsHangEmbedding.trans`: trees hung in two steps, on
  `T` and then on the tree that the first step returns, are hung on `T`.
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

/-- **Trees hung on some levels of a tree, inside a larger tree.** The embeddings `ιT` of the
levels of `T` and `ιS b` of those of each tree `S b` into the levels of `R` hang the trees `S b`
on `T`, with spheres `u` on `T`, `V b` on `S b` and `U` on `R`, at levels of `T` in `L`:

* `T` is a subtree of `R` containing its root, with its parents, bubbling points and spheres
  (`IsSubtreeEmbedding`);
* a level of `T` outside `L` has no other children in `R` than its children in `T`;
* each `S b` is a full subtree of `R`, with its spheres and the bubbling points of its levels
  other than its root (`IsFullSubtreeEmbedding`);
* the images of the trees `S b` meet neither the image of `T` nor each other;
* the spheres `U` are attached.

It says nothing of where the roots of the `S b` are found in `R`. -/
structure IsHangEmbedding (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (T : BubbleLevelTree w₀) (u : T.ι → OnePoint ℂ → M) (L : Set T.ι) {s : Type*}
    {S : s → BubbleLevelTree 0} (V : ∀ b, (S b).ι → OnePoint ℂ → M) (ιT : T.ι ↪ R.ι)
    (ιS : ∀ b, (S b).ι ↪ R.ι) : Prop where
  /-- The tree `T` sits in `R` with its parents, bubbling points and spheres. -/
  inl : R.IsSubtreeEmbedding U T u ιT
  /-- The children in `R` of a level of `T` outside `L` are the images of its children in `T`. -/
  exists_eq_inl_of_parent_eq_some :
    ∀ r a, R.parent r = some (ιT a) → a ∉ L → ∃ j, r = ιT j ∧ T.parent j = some a
  /-- Each tree `S b` is a full subtree of `R`, with its spheres. -/
  inr : ∀ b, R.IsFullSubtreeEmbedding U (S b) (V b) (ιS b)
  /-- No level of a tree `S b` goes to a level of `T`. -/
  inr_ne_inl : ∀ b j c, ιS b j ≠ ιT c
  /-- Levels of two trees `S b` and `S b'` with the same image belong to the same tree. -/
  eq_of_inr_eq : ∀ b b' j j', ιS b j = ιS b' j' → b = b'
  /-- The spheres of `R` are attached. -/
  isAttached : R.IsAttached U

namespace IsHangEmbedding

variable {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {T : BubbleLevelTree w₀}
  {u : T.ι → OnePoint ℂ → M} {L : Set T.ι} {s : Type*} {S : s → BubbleLevelTree 0}
  {V : ∀ b, (S b).ι → OnePoint ℂ → M} {ιT : T.ι ↪ R.ι} {ιS : ∀ b, (S b).ι ↪ R.ι}

/-- The root of `R` is that of `T`. -/
theorem root_eq (h : R.IsHangEmbedding U T u L V ιT ιS) : R.root = ιT T.root :=
  h.inl.apply_root.symm

/-- **Hanging trees in two steps.** Split the trees `S b` by a predicate `p`. If `ιT₁` and `ιS₁`
hang the trees `S b` with `p b` on the levels in `L₁` of `T` inside `R₁`, and `ιT₂` and `ιS₂` hang
the others on levels of `R₁` in `L₂` inside `R`, where `L₁ ⊆ L` and every level in `L₂` is the
image of a level in `L`, then `ιT₁.trans ιT₂` and the embeddings `ιS` that agree with
`(ιS₁ b).trans ιT₂` for `p b` and with `ιS₂ b` otherwise hang all the trees `S b` on the levels in
`L` of `T` inside `R`. -/
theorem trans {R₁ : BubbleLevelTree w₀} {U₁ : R₁.ι → OnePoint ℂ → M} {L₁ : Set T.ι}
    {L₂ : Set R₁.ι} (p : s → Prop) {ιT₁ : T.ι ↪ R₁.ι} {ιS₁ : ∀ b : {b // p b}, (S b).ι ↪ R₁.ι}
    {ιT₂ : R₁.ι ↪ R.ι} {ιS₂ : ∀ b : {b // ¬p b}, (S b).ι ↪ R.ι}
    (H : R₁.IsHangEmbedding U₁ T u L₁ (fun b : {b // p b} ↦ V b) ιT₁ ιS₁)
    (G : R.IsHangEmbedding U R₁ U₁ L₂ (fun b : {b // ¬p b} ↦ V b) ιT₂ ιS₂) (hL₁ : L₁ ⊆ L)
    (hL₂ : L₂ ⊆ ιT₁ '' L) (hS₁ : ∀ b (h : p b) j, ιS b j = ιT₂ (ιS₁ ⟨b, h⟩ j))
    (hS₂ : ∀ b (h : ¬p b) j, ιS b j = ιS₂ ⟨b, h⟩ j) :
    R.IsHangEmbedding U T u L V (ιT₁.trans ιT₂) ιS := by
  -- No level of a tree hung in the first step is a level in `L₂`, so it gets no new children.
  have hS₁L₂ (b : {b // p b}) (j) : ιS₁ b j ∉ L₂ := fun h ↦ by
    obtain ⟨c, -, hc⟩ := hL₂ h
    exact H.inr_ne_inl b j c hc.symm
  refine ⟨H.inl.trans G.inl, fun r a hr ha ↦ ?_, fun b ↦ ?_, fun b j c ↦ ?_,
    fun b b' j j' h ↦ ?_, G.isAttached⟩
  · obtain ⟨j, rfl, hj⟩ := G.exists_eq_inl_of_parent_eq_some r (ιT₁ a) hr fun h ↦ by
      obtain ⟨c, hc, hca⟩ := hL₂ h
      exact ha (ιT₁.injective hca ▸ hc)
    obtain ⟨j', rfl, hj'⟩ := H.exists_eq_inl_of_parent_eq_some j a hj fun h ↦ ha (hL₁ h)
    exact ⟨j', rfl, hj'⟩
  · by_cases h : p b
    · have := (H.inr ⟨b, h⟩).trans_isSubtreeEmbedding G.inl fun j r hr ↦ by
        obtain ⟨r₁, rfl, -⟩ := G.exists_eq_inl_of_parent_eq_some r _ hr (hS₁L₂ ⟨b, h⟩ j)
        exact mem_range_self r₁
      convert this using 1
      ext j
      exact hS₁ b h j
    · convert G.inr ⟨b, h⟩ using 1
      ext j
      exact hS₂ b h j
  · by_cases h : p b
    · rw [hS₁ b h, Embedding.trans_apply, Ne, ιT₂.injective.eq_iff]
      exact H.inr_ne_inl ⟨b, h⟩ j c
    · rw [hS₂ b h, Embedding.trans_apply]
      exact G.inr_ne_inl ⟨b, h⟩ j (ιT₁ c)
  · by_cases hb : p b <;> by_cases hb' : p b'
    · rw [hS₁ b hb, hS₁ b' hb', ιT₂.injective.eq_iff] at h
      exact congrArg Subtype.val (H.eq_of_inr_eq _ _ _ _ h)
    · rw [hS₁ b hb, hS₂ b' hb'] at h
      exact (G.inr_ne_inl _ _ _ h.symm).elim
    · rw [hS₂ b hb, hS₁ b' hb'] at h
      exact (G.inr_ne_inl _ _ _ h).elim
    · rw [hS₂ b hb, hS₂ b' hb'] at h
      exact congrArg Subtype.val (G.eq_of_inr_eq _ _ _ _ h)

end IsHangEmbedding

section Hang

attribute [local instance low] Fintype.ofFinite

variable (T : BubbleLevelTree w₀) (i : T.ι) {s : Type} [Fintype s] (q : s → ℝ × ℝ)
  (hqw : ∀ b j, T.parent j = some i → T.w j ≠ q b) (S : s → BubbleLevelTree 0)

/-- **The trees alone at their limit, grafted onto a level.** The tree `T` with, for each `b`
whose point `q b` is the image of no other `b'`, the tree `S b`, recentred at `q b`, grafted onto
the level `i` at `q b`. -/
private abbrev hangSingles : BubbleLevelTree w₀ :=
  T.graft (fun _ : {b // ∀ b', q b' = q b → b' = b} ↦ i) (fun k ↦ q k.val)
    (fun k ↦ (S k.val).recenter (q k.val)) (fun k k' _ h ↦ Subtype.ext (k'.property k h))
    fun k j h ↦ hqw k.val j h

/-- In `hangSingles`, no child of `i` is found at a point `p` that is the image of at least two
elements of `s`. -/
private theorem hangSingles_w_ne {p : ℝ × ℝ} (hp : 1 < Nat.card {b // q b = p})
    {x : (T.hangSingles i q hqw S).ι}
    (hx : (T.hangSingles i q hqw S).parent x = some (T.graftInl _ _ _ _ _ i)) :
    (T.hangSingles i q hqw S).w x ≠ p := by
  rcases graft_parent_eq_some_graftInl_iff.1 hx with ⟨j, rfl, hj⟩ | ⟨k, -, rfl⟩
  · obtain ⟨⟨b, rfl⟩⟩ := (Nat.card_pos_iff.1 (zero_lt_one.trans hp)).1
    rw [graft_w_graftInl]
    exact hqw b j hj
  · rw [graft_w_graftInr, w_root]
    exact fun h ↦ (Nat.one_lt_card_fiber_iff q k.val).1 (h ▸ hp) k.property

variable (P : ∀ p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}, BubbleLevelTree p.val)
  (e : ∀ p, {b // q b = p.val} ↪ (P p).ι) (hl : ∀ p b, e p b ≠ (P p).root)
  (hleaf : ∀ p b r, (P p).parent r ≠ some (e p b))

/-- **Trees hung on a level of a tree, at points that do not bubble.** For each `b` in `s`, the
tree `S b` hangs from the level `i` of `T`: if `q b` is the image of no other `b'`, its root is a
child of `i` found at `q b` (`graft`); otherwise, for `p = q b`, the tree `P p` hangs from
`i` at `p`, with the tree `S b` in place of its leaf `e p b` (`replaceLeaves`). -/
def hang : BubbleLevelTree w₀ :=
  (T.hangSingles i q hqw S).graft
    (fun _ : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}} ↦ T.graftInl _ _ _ _ _ i)
    (fun p ↦ p.val) (fun p ↦ (P p).replaceLeaves (e p) (hl p) (hleaf p) fun b ↦ S b.val)
    (fun _ _ _ h ↦ Subtype.ext h) fun p _ hx ↦ T.hangSingles_w_ne i q hqw S p.property hx

/-- The levels of `T`, as levels of `hang`. -/
def hangInl : T.ι ↪ (T.hang i q hqw S P e hl hleaf).ι :=
  ⟨fun a ↦ (T.hangSingles i q hqw S).graftInl _ _ _ _ _ (T.graftInl _ _ _ _ _ a),
    (graftInl_injective ..).comp (graftInl_injective ..)⟩

/-- The levels of the tree `S b`, as levels of `hang`. -/
def hangInr (b : s) : (S b).ι ↪ (T.hang i q hqw S P e hl hleaf).ι :=
  letI := Classical.propDecidable (∀ b', q b' = q b → b' = b)
  if hb : ∀ b', q b' = q b → b' = b then
    ⟨fun j ↦ (T.hangSingles i q hqw S).graftInl _ _ _ _ _ (T.graftInr _ _ _ _ _ ⟨b, hb⟩ j),
      (graftInl_injective ..).comp (graftInr_injective ..)⟩
  else
    ⟨fun j ↦ (T.hangSingles i q hqw S).graftInr _ _ _ _ _
        ⟨q b, (Nat.one_lt_card_fiber_iff q b).2 hb⟩
      ((P _).replaceLeavesInr (e _) (hl _) (hleaf _) (fun b ↦ S b.val) ⟨b, rfl⟩ j),
      (graftInr_injective ..).comp (replaceLeavesInr_injective ..)⟩

/-- The constant levels of the tree `P p`, those that are not leaves `e p b`, as levels of
`hang`. -/
def hangConst (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}) :
    {x // x ∉ range (e p)} ↪ (T.hang i q hqw S P e hl hleaf).ι :=
  ⟨fun x ↦ (T.hangSingles i q hqw S).graftInr _ _ _ _ _ p
      ((P p).replaceLeavesInl (e p) (hl p) (hleaf p) (fun b ↦ S b.val) x.val x.property),
    fun _ _ h ↦ replaceLeavesInl_injective _ _ _ _ _ (graftInr_injective _ _ _ _ _ _ _ h)⟩

/-- **The spheres of `hang`**: the spheres `u` on the levels of `T`, `V b` on those of the trees
`S b`, and, on the constant levels of the tree `P p`, the constant map at the value of `u i` at
`p`. -/
def hangSphere (u : T.ι → OnePoint ℂ → M) (V : ∀ b, (S b).ι → OnePoint ℂ → M) :
    (T.hang i q hqw S P e hl hleaf).ι → OnePoint ℂ → M :=
  graftSphere (T := T.hangSingles i q hqw S) (pt := fun p ↦ p.val)
    (S := fun p ↦ (P p).replaceLeaves (e p) (hl p) (hleaf p) fun b ↦ S b.val)
    (graftSphere (site := fun _ : {b // ∀ b', q b' = q b → b' = b} ↦ i) (pt := fun k ↦ q k.val)
      (S := fun k ↦ (S k.val).recenter (q k.val)) u fun k ↦ V k.val)
    fun p ↦ replaceLeavesSphere (T := P p) (l := e p) (hl := hl p) (hleaf := hleaf p)
      (S := fun b ↦ S b.val) (fun _ _ ↦ u i (equivRealProdCLM.symm p.val : ℂ)) fun b ↦ V b.val

/-- A level of `T` is seen in `hang` through both grafts. -/
private theorem hangInl_apply (a : T.ι) :
    T.hangInl i q hqw S P e hl hleaf a =
      (T.hangSingles i q hqw S).graftInl _ _ _ _ _ (T.graftInl _ _ _ _ _ a) :=
  (rfl)

/-- When `q b` is the image of no other element, the levels of `S b` are seen in `hang`
through the graft of `hangSingles`. -/
private theorem hangInr_apply_of_forall {b : s} (hb : ∀ b', q b' = q b → b' = b) (j : (S b).ι) :
    T.hangInr i q hqw S P e hl hleaf b j =
      (T.hangSingles i q hqw S).graftInl _ _ _ _ _ (T.graftInr _ _ _ _ _ ⟨b, hb⟩ j) := by
  simp only [hangInr, dite_eq_left hb]
  exact congrFun (Embedding.coeFn_mk _ _) j

/-- When `q b = p` is a point of collision, the levels of `S b` are seen in `hang` through
`replaceLeaves` on `P p` and the graft at `p`. -/
private theorem hangInr_apply_of_eq (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}})
    (b : {b // q b = p.val}) (j : (S b).ι) :
    T.hangInr i q hqw S P e hl hleaf b j = (T.hangSingles i q hqw S).graftInr _ _ _ _ _ p
      ((P p).replaceLeavesInr (e p) (hl p) (hleaf p) (fun b ↦ S b.val) b j) := by
  revert j
  obtain ⟨p, hp⟩ := p
  obtain ⟨b, hb⟩ := b
  obtain rfl : q b = p := hb
  intro j
  simp only [hangInr, dite_eq_right fun hb ↦ (Nat.one_lt_card_fiber_iff q b).1 hp hb]
  exact congrFun (Embedding.coeFn_mk _ _) j

/-- The constant levels of `P p` are seen in `hang` through `replaceLeaves` and the graft at
`p`. -/
private theorem hangConst_apply (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}})
    (x : {x // x ∉ range (e p)}) :
    T.hangConst i q hqw S P e hl hleaf p x = (T.hangSingles i q hqw S).graftInr _ _ _ _ _ p
      ((P p).replaceLeavesInl (e p) (hl p) (hleaf p) (fun b ↦ S b.val) x.val x.property) :=
  (rfl)

/-- The spheres of `hang`, as spheres of the two grafts. -/
private theorem hangSphere_def (u : T.ι → OnePoint ℂ → M) (V : ∀ b, (S b).ι → OnePoint ℂ → M) :
    T.hangSphere i q hqw S P e hl hleaf u V =
      graftSphere (T := T.hangSingles i q hqw S) (pt := fun p ↦ p.val)
        (S := fun p ↦ (P p).replaceLeaves (e p) (hl p) (hleaf p) fun b ↦ S b.val)
        (graftSphere (site := fun _ : {b // ∀ b', q b' = q b → b' = b} ↦ i)
          (pt := fun k ↦ q k.val)
          (S := fun k ↦ (S k.val).recenter (q k.val)) u fun k ↦ V k.val)
        fun p ↦ replaceLeavesSphere (T := P p) (l := e p) (hl := hl p) (hleaf := hleaf p)
          (S := fun b ↦ S b.val) (fun _ _ ↦ u i (equivRealProdCLM.symm p.val : ℂ))
          fun b ↦ V b.val :=
  (rfl)

/-- The root of `hang`, as the root of the graft it is built as. -/
private theorem hang_root_eq :
    (T.hang i q hqw S P e hl hleaf).root =
      ((T.hangSingles i q hqw S).graft (fun _ ↦ T.graftInl _ _ _ _ _ i) (fun p ↦ p.val)
        (fun p ↦ (P p).replaceLeaves (e p) (hl p) (hleaf p) fun b ↦ S b.val) _ _).root :=
  (rfl)

/-- The parents in `hang`, as the parents in the graft it is built as. -/
private theorem hang_parent_eq :
    (T.hang i q hqw S P e hl hleaf).parent =
      ((T.hangSingles i q hqw S).graft (fun _ ↦ T.graftInl _ _ _ _ _ i) (fun p ↦ p.val)
        (fun p ↦ (P p).replaceLeaves (e p) (hl p) (hleaf p) fun b ↦ S b.val) _ _).parent :=
  (rfl)

/-- The bubbling points in `hang`, as those in the graft it is built as. -/
private theorem hang_w_eq :
    (T.hang i q hqw S P e hl hleaf).w =
      ((T.hangSingles i q hqw S).graft (fun _ ↦ T.graftInl _ _ _ _ _ i) (fun p ↦ p.val)
        (fun p ↦ (P p).replaceLeaves (e p) (hl p) (hleaf p) fun b ↦ S b.val) _ _).w :=
  (rfl)

variable {T i q hqw S P e hl hleaf} in
/-- **Induction on the levels of `hang`**: a property holds on all of them when it holds on the
levels of `T`, on those of every tree `S b` and on the constant levels of every tree `P p`. -/
@[elab_as_elim]
theorem hang_induction {motive : (T.hang i q hqw S P e hl hleaf).ι → Prop}
    (inl : ∀ a, motive (T.hangInl i q hqw S P e hl hleaf a))
    (inr : ∀ b j, motive (T.hangInr i q hqw S P e hl hleaf b j))
    (const : ∀ p x, motive (T.hangConst i q hqw S P e hl hleaf p x))
    (x : (T.hang i q hqw S P e hl hleaf).ι) : motive x := by
  induction x using graft_induction with
  | inl y =>
    induction y using graft_induction with
    | inl a =>
      rw [← hangInl_apply]
      exact inl a
    | inr k j =>
      rw [← hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ k.property]
      exact inr _ _
  | inr p z =>
    induction z using replaceLeaves_induction with
    | inl x hx =>
      rw [← hangConst_apply _ _ _ _ _ _ _ _ _ p ⟨x, hx⟩]
      exact const p _
    | inr b j =>
      rw [← hangInr_apply_of_eq]
      exact inr _ _

/-- The root of `hang` is the root of `T`. -/
@[simp]
theorem hang_root :
    (T.hang i q hqw S P e hl hleaf).root = T.hangInl i q hqw S P e hl hleaf T.root := by
  rw [hang_root_eq, hangInl_apply, graft_root, graft_root]

/-- A level of `T` keeps its parent in `hang`. -/
@[simp]
theorem hang_parent_hangInl (a : T.ι) :
    (T.hang i q hqw S P e hl hleaf).parent (T.hangInl i q hqw S P e hl hleaf a) =
      (T.parent a).map (T.hangInl i q hqw S P e hl hleaf) := by
  rw [hang_parent_eq, hangInl_apply, graft_parent_graftInl, graft_parent_graftInl, Option.map_map]
  exact congrArg (fun g ↦ Option.map g (T.parent a))
    (funext fun x ↦ (hangInl_apply T i q hqw S P e hl hleaf x).symm)

/-- In `hang`, the children of a level `a ≠ i` of `T` are the children of `a` in `T`. -/
theorem exists_eq_hangInl_of_hang_parent_eq_some {r : (T.hang i q hqw S P e hl hleaf).ι}
    {a : T.ι} (h : (T.hang i q hqw S P e hl hleaf).parent r =
      some (T.hangInl i q hqw S P e hl hleaf a)) (ha : a ≠ i) :
    ∃ j, r = T.hangInl i q hqw S P e hl hleaf j ∧ T.parent j = some a := by
  rw [hang_parent_eq, hangInl_apply] at h
  rcases graft_parent_eq_some_graftInl_iff.1 h with ⟨y, rfl, hy⟩ | ⟨k, hk, -⟩
  · rcases graft_parent_eq_some_graftInl_iff.1 hy with ⟨j, rfl, hj⟩ | ⟨k, hk, -⟩
    · exact ⟨j, (hangInl_apply ..).symm, hj⟩
    · exact (ha hk.symm).elim
  · exact (ha (graftInl_injective _ _ _ _ _ _ hk).symm).elim

/-- A level of `T` keeps its bubbling point in `hang`. -/
@[simp]
theorem hang_w_hangInl (a : T.ι) :
    (T.hang i q hqw S P e hl hleaf).w (T.hangInl i q hqw S P e hl hleaf a) = T.w a := by
  rw [hang_w_eq, hangInl_apply, graft_w_graftInl, graft_w_graftInl]

/-- A level of `T` keeps its sphere in `hang`. -/
@[simp]
theorem hangSphere_hangInl (u : T.ι → OnePoint ℂ → M) (V : ∀ b, (S b).ι → OnePoint ℂ → M)
    (a : T.ι) :
    T.hangSphere i q hqw S P e hl hleaf u V (T.hangInl i q hqw S P e hl hleaf a) = u a := by
  rw [hangSphere_def, hangInl_apply, graftSphere_graftInl, graftSphere_graftInl]

/-- A level of `S b` with parent `j'` in `S b` keeps it in `hang`. -/
theorem hang_parent_hangInr_of_parent_eq_some {b : s} {j j' : (S b).ι}
    (hj : (S b).parent j = some j') :
    (T.hang i q hqw S P e hl hleaf).parent (T.hangInr i q hqw S P e hl hleaf b j) =
      some (T.hangInr i q hqw S P e hl hleaf b j') := by
  by_cases hb : ∀ b', q b' = q b → b' = b
  · rw [hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb, hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb,
      hang_parent_eq, graft_parent_graftInl, graft_parent_graftInr_of_parent_eq_some
        (S := fun k : {b // ∀ b', q b' = q b → b' = b} ↦ (S k.val).recenter (q k.val))
        (k := ⟨b, hb⟩) (by rwa [recenter_parent]),
      Option.map_some]
    -- `some` is taken on the left at the levels of the graft that `hang` is built as
    rfl
  · have hp := (Nat.one_lt_card_fiber_iff q b).2 hb
    rw [hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ ⟨q b, hp⟩ ⟨b, rfl⟩,
      hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ ⟨q b, hp⟩ ⟨b, rfl⟩]
    exact graft_parent_graftInr_of_parent_eq_some
      (replaceLeaves_parent_replaceLeavesInr_of_parent_eq_some
        (a := (⟨b, rfl⟩ : {b' // q b' = q b})) hj)

/-- No level of a tree `S b` is a level of `T` in `hang`. -/
@[simp]
theorem hangInr_ne_hangInl (b : s) (j : (S b).ι) (a : T.ι) :
    T.hangInr i q hqw S P e hl hleaf b j ≠ T.hangInl i q hqw S P e hl hleaf a := by
  by_cases hb : ∀ b', q b' = q b → b' = b
  · rw [hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb, hangInl_apply]
    exact fun h ↦ graftInr_ne_graftInl _ _ _ _ _ _ _ _ _ (graftInl_injective _ _ _ _ _ _ h)
  · rw [hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ ⟨q b, (Nat.one_lt_card_fiber_iff q b).2 hb⟩ ⟨b, rfl⟩,
      hangInl_apply]
    exact graftInr_ne_graftInl _ _ _ _ _ _ _ _ _

/-- No level of `T` is a level of a tree `S b` in `hang`. -/
@[simp]
theorem hangInl_ne_hangInr (a : T.ι) (b : s) (j : (S b).ι) :
    T.hangInl i q hqw S P e hl hleaf a ≠ T.hangInr i q hqw S P e hl hleaf b j :=
  (hangInr_ne_hangInl _ _ _ _ _ _ _ _ _ b j a).symm

/-- Two levels of the trees `S b` are equal in `hang` exactly when they are levels of the same tree
`S b` and equal there. -/
@[simp]
theorem hangInr_inj {b b' : s} {j : (S b).ι} {j' : (S b').ι} :
    T.hangInr i q hqw S P e hl hleaf b j = T.hangInr i q hqw S P e hl hleaf b' j' ↔
      b = b' ∧ j ≍ j' := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, hj⟩ ↦ by subst hb; rw [eq_of_heq hj]⟩
  obtain rfl : b = b' := by
    by_cases hb : ∀ c, q c = q b → c = b <;> by_cases hb' : ∀ c, q c = q b' → c = b'
    · rw [hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb,
        hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb'] at h
      exact congrArg Subtype.val
        ((graftInr_inj _ _ _ _ _ _).1 (graftInl_injective _ _ _ _ _ _ h)).1
    · rw [hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb, hangInr_apply_of_eq _ _ _ _ _ _ _ _ _
        ⟨q b', (Nat.one_lt_card_fiber_iff q b').2 hb'⟩ ⟨b', rfl⟩] at h
      exact (graftInl_ne_graftInr _ _ _ _ _ _ _ _ _ h).elim
    · rw [hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ ⟨q b, (Nat.one_lt_card_fiber_iff q b).2 hb⟩
        ⟨b, rfl⟩, hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb'] at h
      exact (graftInr_ne_graftInl _ _ _ _ _ _ _ _ _ h).elim
    · have hp := (Nat.one_lt_card_fiber_iff q b).2 hb
      have hq : q b' = q b := by
        rw [hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ ⟨q b, hp⟩ ⟨b, rfl⟩, hangInr_apply_of_eq _ _ _ _ _
          _ _ _ _ ⟨q b', (Nat.one_lt_card_fiber_iff q b').2 hb'⟩ ⟨b', rfl⟩] at h
        exact (congrArg Subtype.val ((graftInr_inj _ _ _ _ _ _).1 h).1).symm
      rw [hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ ⟨q b, hp⟩ ⟨b, rfl⟩,
        hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ ⟨q b, hp⟩ ⟨b', hq⟩] at h
      exact congrArg Subtype.val
        ((replaceLeavesInr_inj _ _ _ _ _).1 (graftInr_injective _ _ _ _ _ _ _ h)).1
  exact ⟨rfl, heq_of_eq ((T.hangInr i q hqw S P e hl hleaf b).injective h)⟩

/-- **The children of a level of a tree `S b`** in `hang` are its children in `S b`. -/
theorem hang_parent_eq_some_hangInr_iff {r : (T.hang i q hqw S P e hl hleaf).ι} {b : s}
    {j : (S b).ι} :
    (T.hang i q hqw S P e hl hleaf).parent r = some (T.hangInr i q hqw S P e hl hleaf b j) ↔
      ∃ j', r = T.hangInr i q hqw S P e hl hleaf b j' ∧ (S b).parent j' = some j := by
  refine ⟨fun h ↦ ?_, fun ⟨j', hr, hj'⟩ ↦ hr ▸ hang_parent_hangInr_of_parent_eq_some _ _ _ _ _ _ _ _
    _ hj'⟩
  by_cases hb : ∀ b', q b' = q b → b' = b
  · rw [hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb, hang_parent_eq] at h
    rcases graft_parent_eq_some_graftInl_iff.1 h with ⟨y, rfl, hy⟩ | ⟨p, hp, -⟩
    · obtain ⟨j', rfl, hj'⟩ := graft_parent_eq_some_graftInr_iff.1 hy
      exact ⟨j', (hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb j').symm,
        by rwa [recenter_parent] at hj'⟩
    · exact (graftInl_ne_graftInr _ _ _ _ _ _ _ _ _ hp).elim
  · let p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}} :=
      ⟨q b, (Nat.one_lt_card_fiber_iff q b).2 hb⟩
    rw [hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ p ⟨b, rfl⟩, hang_parent_eq] at h
    obtain ⟨z, rfl, hz⟩ := graft_parent_eq_some_graftInr_iff.1 h
    obtain ⟨j', rfl, hj'⟩ := replaceLeaves_parent_eq_some_replaceLeavesInr_iff.1 hz
    exact ⟨j', (hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ p ⟨b, rfl⟩ j').symm, hj'⟩

/-- A level of `S b` other than its root keeps its bubbling point in `hang`. -/
theorem hang_w_hangInr {b : s} {j : (S b).ι} (hj : j ≠ (S b).root) :
    (T.hang i q hqw S P e hl hleaf).w (T.hangInr i q hqw S P e hl hleaf b j) = (S b).w j := by
  obtain ⟨j', hj'⟩ := (S b).exists_parent_eq_some hj
  by_cases hb : ∀ b', q b' = q b → b' = b
  · rw [hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb, hang_w_eq, graft_w_graftInl, graft_w_graftInr,
      (S b).recenter_w_of_parent_eq_some _ hj']
  · rw [hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ ⟨q b, (Nat.one_lt_card_fiber_iff q b).2 hb⟩ ⟨b, rfl⟩,
      hang_w_eq, graft_w_graftInr]
    exact replaceLeaves_w_replaceLeavesInr_of_parent_eq_some
      (a := (⟨b, rfl⟩ : {b' // q b' = q b})) hj'

/-- A level of `S b` keeps its sphere in `hang`. -/
@[simp]
theorem hangSphere_hangInr (u : T.ι → OnePoint ℂ → M) (V : ∀ b, (S b).ι → OnePoint ℂ → M)
    (b : s) (j : (S b).ι) :
    T.hangSphere i q hqw S P e hl hleaf u V (T.hangInr i q hqw S P e hl hleaf b j) = V b j := by
  rw [hangSphere_def]
  by_cases hb : ∀ b', q b' = q b → b' = b
  · rw [hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb, graftSphere_graftInl, graftSphere_graftInr]
  · rw [hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ ⟨q b, (Nat.one_lt_card_fiber_iff q b).2 hb⟩ ⟨b, rfl⟩,
      graftSphere_graftInr, replaceLeavesSphere_replaceLeavesInr]

/-- When `q b` is the image of no other `b'`, the root of `S b` is a child of `i` in `hang`. -/
theorem hang_parent_hangInr_root_of_forall {b : s} (hb : ∀ b', q b' = q b → b' = b) :
    (T.hang i q hqw S P e hl hleaf).parent (T.hangInr i q hqw S P e hl hleaf b (S b).root) =
      some (T.hangInl i q hqw S P e hl hleaf i) := by
  rw [hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb, hangInl_apply, hang_parent_eq,
    graft_parent_graftInl, graft_parent_graftInr_root, Option.map_some]
  -- `some` is taken on the left at the levels of the graft that `hang` is built as
  rfl

/-- When `q b` is the image of no other `b'`, the root of `S b` is found at `q b` in `hang`. -/
theorem hang_w_hangInr_root_of_forall {b : s} (hb : ∀ b', q b' = q b → b' = b) :
    (T.hang i q hqw S P e hl hleaf).w (T.hangInr i q hqw S P e hl hleaf b (S b).root) = q b := by
  rw [hangInr_apply_of_forall _ _ _ _ _ _ _ _ _ hb, hang_w_eq, graft_w_graftInl, graft_w_graftInr,
    w_root]

/-- The root of `S b`, for `q b = p`, has in `hang` the image of the parent of the leaf `e p b`
in `P p`. -/
theorem hang_parent_hangInr_root_of_parent_eq_some
    (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}) (b : {b // q b = p.val})
    (x : {x // x ∉ range (e p)}) (h : (P p).parent (e p b) = some x.val) :
    (T.hang i q hqw S P e hl hleaf).parent (T.hangInr i q hqw S P e hl hleaf b (S b).root) =
      some (T.hangConst i q hqw S P e hl hleaf p x) := by
  rw [hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ p b, hangConst_apply]
  exact graft_parent_graftInr_of_parent_eq_some (replaceLeaves_parent_replaceLeavesInr_root h)

/-- The root of `S b`, for `q b = p`, is found in `hang` at the point of the leaf `e p b` in
`P p`. -/
theorem hang_w_hangInr_root_of_eq (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}})
    (b : {b // q b = p.val}) :
    (T.hang i q hqw S P e hl hleaf).w (T.hangInr i q hqw S P e hl hleaf b (S b).root) =
      (P p).w (e p b) := by
  rw [hangInr_apply_of_eq _ _ _ _ _ _ _ _ _ p b, hang_w_eq, graft_w_graftInr,
    replaceLeaves_w_replaceLeavesInr_root]

/-- The root of `P p` is a child of `i` in `hang`. -/
theorem hang_parent_hangConst_of_parent_eq_none (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}})
    (x : {x // x ∉ range (e p)}) (h : (P p).parent x.val = none) :
    (T.hang i q hqw S P e hl hleaf).parent (T.hangConst i q hqw S P e hl hleaf p x) =
      some (T.hangInl i q hqw S P e hl hleaf i) := by
  obtain ⟨x, hx⟩ := x
  obtain rfl := ((P p).parent_eq_none_iff x).1 h
  rw [hangConst_apply, hangInl_apply]
  simp only [← replaceLeaves_root]
  exact graft_parent_graftInr_root ..

/-- A constant level of `P p` keeps its parent in `hang`. -/
theorem hang_parent_hangConst_of_parent_eq_some
    (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}) {x x' : {x // x ∉ range (e p)}}
    (h : (P p).parent x.val = some x'.val) :
    (T.hang i q hqw S P e hl hleaf).parent (T.hangConst i q hqw S P e hl hleaf p x) =
      some (T.hangConst i q hqw S P e hl hleaf p x') := by
  rw [hangConst_apply, hangConst_apply]
  exact graft_parent_graftInr_of_parent_eq_some
    (replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some x.property h)

/-- A constant level of `P p` keeps its bubbling point in `hang`. -/
@[simp]
theorem hang_w_hangConst (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}})
    (x : {x // x ∉ range (e p)}) :
    (T.hang i q hqw S P e hl hleaf).w (T.hangConst i q hqw S P e hl hleaf p x) = (P p).w x.val := by
  rw [hangConst_apply, hang_w_eq, graft_w_graftInr, replaceLeaves_w_replaceLeavesInl]

/-- A constant level of `P p` carries in `hang` the constant map at the value of `u i` at `p`. -/
@[simp]
theorem hangSphere_hangConst (u : T.ι → OnePoint ℂ → M) (V : ∀ b, (S b).ι → OnePoint ℂ → M)
    (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}) (x : {x // x ∉ range (e p)}) :
    T.hangSphere i q hqw S P e hl hleaf u V (T.hangConst i q hqw S P e hl hleaf p x) =
      fun _ ↦ u i (equivRealProdCLM.symm p.val : ℂ) := by
  rw [hangSphere_def, hangConst_apply, graftSphere_graftInr, replaceLeavesSphere_replaceLeavesInl]

/-- A constant level of `P p` has in `hang` at least as many children as in `P p`. -/
theorem natCard_parent_eq_some_le_natCard_hang_parent_eq_some_hangConst
    (p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}) (x : {x // x ∉ range (e p)}) :
    Nat.card {r // (P p).parent r = some x.val} ≤
      Nat.card {r // (T.hang i q hqw S P e hl hleaf).parent r =
        some (T.hangConst i q hqw S P e hl hleaf p x)} := by
  rw [hangConst_apply]
  exact (natCard_parent_eq_some_le_natCard_replaceLeaves_parent_eq_some_inl _ _ _ _ _ x.val
    x.property).trans (natCard_parent_eq_some_le_natCard_graft_inr (T.hangSingles i q hqw S) _ _
      (fun p ↦ (P p).replaceLeaves (e p) (hl p) (hleaf p) fun b ↦ S b.val) _ _ p _)

variable {T i q hqw S P e hl hleaf}

/-- **The spheres of `hang` are attached** when those of `T` and of every tree `S b` are, and the
root sphere of each `S b` takes at `∞` the value of `u i` at `q b`. -/
theorem isAttached_hangSphere {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    {V : ∀ b, (S b).ι → OnePoint ℂ → M} (hV : ∀ b, (S b).IsAttached (V b))
    (hVq : ∀ b, V b (S b).root ∞ = u i (equivRealProdCLM.symm (q b) : ℂ)) :
    (T.hang i q hqw S P e hl hleaf).IsAttached (T.hangSphere i q hqw S P e hl hleaf u V) := by
  rw [hangSphere_def]
  refine isAttached_graftSphere (isAttached_graftSphere hu
    (fun k ↦ (isAttached_recenter_iff ..).2 (hV k.val)) fun k ↦ hVq k.val)
    (fun p ↦ isAttached_replaceLeavesSphere (isAttached_const _ _) (fun b ↦ hV b.val)
      fun b ↦ by rw [hVq, b.property]) fun p ↦ ?_
  exact (congrFun (replaceLeavesSphere_root ..) ∞).trans
    (congrFun (graftSphere_graftInl ..) _).symm

/-- **`hang` keeps constant levels stable**: a level `x` with a constant sphere has at least two
children when this holds in every `S b`, for the constant levels of every `P p`, and for the
level of `T` that is `x`, if there is one. -/
theorem two_le_natCard_hang_of_hangSphere_eq {u : T.ι → OnePoint ℂ → M}
    {V : ∀ b, (S b).ι → OnePoint ℂ → M}
    (hP : ∀ p x, x ∉ range (e p) → 2 ≤ Nat.card {r // (P p).parent r = some x})
    (x : (T.hang i q hqw S P e hl hleaf).ι)
    (hT : ∀ a, T.hangInl i q hqw S P e hl hleaf a = x → (∀ z z', u a z = u a z') →
      2 ≤ Nat.card {r // T.parent r = some a})
    (hS : ∀ b, (S b).IsStable (V b))
    (hx : ∀ z z', T.hangSphere i q hqw S P e hl hleaf u V x z =
      T.hangSphere i q hqw S P e hl hleaf u V x z') :
    2 ≤ Nat.card {r // (T.hang i q hqw S P e hl hleaf).parent r = some x} := by
  rw [hangSphere_def] at hx
  exact two_le_natCard_graft_of_graftSphere_eq x
    (fun a ha hc ↦ two_le_natCard_graft_of_graftSphere_eq a
      (fun a' ha' ↦ hT a' (by rw [hangInl_apply, ha', ha]))
      (fun k ↦ (isStable_recenter_iff _).2 (hS k.val)) hc)
    (fun p ↦ ⟨fun j hj ↦ two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq j
      (fun x hx _ _ ↦ hP p x hx) (fun b ↦ hS b.val) hj⟩) hx

/-- **The non-constant spheres of `hang`** are those of `T` together with those of the trees
`S b`, with the same maps (`HasSameSpheres`): the spheres on the constant levels of the trees
`P p` are constant. -/
theorem hasSameSpheres_hangSphere (u : T.ι → OnePoint ℂ → M)
    (V : ∀ b, (S b).ι → OnePoint ℂ → M) :
    HasSameSpheres (T.hangSphere i q hqw S P e hl hleaf u V) (Sum.elim u (Sigma.uncurry V)) := by
  rw [hangSphere_def]
  refine (hasSameSpheres_graftSphere _ _).trans ?_
  refine (HasSameSpheres.sumElim (hasSameSpheres_graftSphere _ _)
    (.sigma (V := fun p ↦ Sigma.uncurry fun b : {b // q b = p.val} ↦ V b) fun p ↦ ?_)).trans ?_
  · -- The spheres on the constant levels of `P p` are constant.
    refine (hasSameSpheres_replaceLeavesSphere _ _).trans
      (hasSameSpheres_comp_of_injective _ Sum.inr_injective ?_).symm
    rintro (x | x) h
    exacts [(h _ rfl).elim, ⟨x, rfl⟩]
  · -- The trees alone at their limit, and those at the points of collision, are all the `S b`.
    refine (hasSameSpheres_comp_equiv _ (Equiv.sumAssoc _ _ _).symm).symm.trans ?_
    convert (HasSameSpheres.rfl (U := u)).sumElim (hasSameSpheres_sumElim_sigma_fiber V q) using 1
    funext x
    rcases x with x | x | x <;> rfl

/-- **A sum over the spheres of `hang`** of a function that vanishes on constant maps is the sum
over the spheres of `T` plus the sums over those of the trees `S b`. It holds for any `Fintype`
instance on the levels of `hang`. -/
theorem hasSphereSum_hangSphere (u : T.ι → OnePoint ℂ → M) (V : ∀ b, (S b).ι → OnePoint ℂ → M)
    {_ : Fintype (T.hang i q hqw S P e hl hleaf).ι} :
    HasSphereSum (T.hangSphere i q hqw S P e hl hleaf u V) fun f ↦
      ∑ a, f (u a) + ∑ b, ∑ j, f (V b j) :=
  (hasSameSpheres_hangSphere u V).hasSphereSum_sumElim_sigma

/-- **`hang` hangs the trees `S b` on `T`**: through `hangInl` and `hangInr`, with the spheres
`hangSphere`, a level of `T` other than `i` getting no new children, when the spheres of `T` and
of every `S b` are attached and the root sphere of each `S b` takes at `∞` the value of `u i` at
`q b`. -/
theorem isHangEmbedding_hang {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    {V : ∀ b, (S b).ι → OnePoint ℂ → M} (hV : ∀ b, (S b).IsAttached (V b))
    (hVq : ∀ b, V b (S b).root ∞ = u i (equivRealProdCLM.symm (q b) : ℂ)) :
    (T.hang i q hqw S P e hl hleaf).IsHangEmbedding (T.hangSphere i q hqw S P e hl hleaf u V) T u
      {i} V (T.hangInl i q hqw S P e hl hleaf) (T.hangInr i q hqw S P e hl hleaf) where
  inl :=
    { parent_eq := hang_parent_hangInl T i q hqw S P e hl hleaf
      w_eq := hang_w_hangInl T i q hqw S P e hl hleaf
      sphere_eq := hangSphere_hangInl T i q hqw S P e hl hleaf u V }
  exists_eq_inl_of_parent_eq_some _ _ h ha :=
    exists_eq_hangInl_of_hang_parent_eq_some T i q hqw S P e hl hleaf h
      (Set.notMem_singleton_iff.1 ha)
  inr _ :=
    { parent_eq _ _ := hang_parent_hangInr_of_parent_eq_some T i q hqw S P e hl hleaf
      exists_eq_of_parent_eq_some _ _ h := by
        obtain ⟨j', hr, hj'⟩ := (hang_parent_eq_some_hangInr_iff T i q hqw S P e hl hleaf).1 h
        exact ⟨j', hj', hr⟩
      w_eq _ := hang_w_hangInr T i q hqw S P e hl hleaf
      sphere_eq := hangSphere_hangInr T i q hqw S P e hl hleaf u V _ }
  inr_ne_inl := hangInr_ne_hangInl T i q hqw S P e hl hleaf
  eq_of_inr_eq _ _ _ _ h := ((hangInr_inj T i q hqw S P e hl hleaf).1 h).1
  isAttached := isAttached_hangSphere hu hV hVq

end Hang

/-- The constant levels of a tree `P` of rescaled differences, with leaves `e`, embedded in the
levels of a tree `R` with spheres `U` through `ιP`, below the level `A`: `ιP` is injective; it
sends the root of `P` to a child of `A` and a child to a child, keeping the bubbling points; the
sphere of each image is the constant map at `m`, and each image has at least two children in `R`;
and the level `ρ b` of `R` takes the place of the leaf `e b`, as a child of the image of its parent
found at its bubbling point. -/
structure IsConstLevelsEmbedding (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    {p : ℝ × ℝ} (P : BubbleLevelTree p) {t : Type*} (e : t ↪ P.ι) (A : R.ι) (m : M)
    (ρ : t → R.ι) (ιP : {x // x ∉ range e} → R.ι) : Prop where
  /-- Distinct constant levels of `P` go to distinct levels of `R`. -/
  injective : Injective ιP
  /-- A constant level of `P` without a parent, that is the root of `P`, goes to a child of
  `A`. -/
  parent_eq_of_parent_eq_none : ∀ x, P.parent x.val = none → R.parent (ιP x) = some A
  /-- A constant level of `P` whose parent is the constant level `x'` goes to a child of the
  image of `x'`. -/
  parent_eq_of_parent_eq_some :
    ∀ x x', P.parent x.val = some x'.val → R.parent (ιP x) = some (ιP x')
  /-- The image of a constant level of `P` has the bubbling point of that level. -/
  w_eq : ∀ x, R.w (ιP x) = P.w x.val
  /-- The sphere of the image of a constant level of `P` is the constant map at `m`. -/
  sphere_eq : ∀ x, U (ιP x) = fun _ ↦ m
  /-- The image of a constant level of `P` has at least two children in `R`. -/
  two_le_natCard : ∀ x, 2 ≤ Nat.card {r // R.parent r = some (ιP x)}
  /-- For a leaf `e b` of `P` whose parent is the constant level `x`, the level `ρ b` of `R` is
  a child of the image of `x`, with the bubbling point of `e b`. -/
  leaf : ∀ b x, P.parent (e b) = some x.val →
    R.parent (ρ b) = some (ιP x) ∧ R.w (ρ b) = P.w (e b)

/-- An embedding of constant levels into `R₁`, moved along an embedding `ι` of `R₁` into `R` that
keeps parents, bubbling points and spheres (`IsSubtreeEmbedding`), and along an equivalence `σ`
of the index types of the leaves, is one into `R`, below the image of the level, with the levels
`ρ` of `R` that correspond to the levels `ρ₁` of `R₁` in place of the leaves. -/
theorem IsConstLevelsEmbedding.exists_map_equiv {R₁ R : BubbleLevelTree w₀}
    {U₁ : R₁.ι → OnePoint ℂ → M} {U : R.ι → OnePoint ℂ → M} {ι : R₁.ι ↪ R.ι}
    (hι : R.IsSubtreeEmbedding U R₁ U₁ ι) {p : ℝ × ℝ} {P : BubbleLevelTree p} {t t' : Type*}
    {e : t ↪ P.ι} (σ : t ≃ t') {A : R₁.ι} {m : M} {ρ₁ : t → R₁.ι} {ρ : t' → R.ι}
    (hρ : ∀ b, ρ (σ b) = ι (ρ₁ b)) {ιP : {x // x ∉ range e} → R₁.ι}
    (h : R₁.IsConstLevelsEmbedding U₁ P e A m ρ₁ ιP) :
    ∃ ιP' : {x // x ∉ range (σ.symm.toEmbedding.trans e)} → R.ι,
      R.IsConstLevelsEmbedding U P (σ.symm.toEmbedding.trans e) (ι A) m ρ ιP' := by
  have hr : range (σ.symm.toEmbedding.trans e) = range e := σ.symm.surjective.range_comp e
  refine ⟨fun x ↦ ι (ιP ⟨x.val, hr ▸ x.property⟩), ⟨fun x x' hx ↦ ?_, fun x hx ↦ ?_,
    fun x x' hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun b x hx ↦ ?_⟩⟩
  · have := congrArg Subtype.val (h.injective (ι.injective hx))
    exact Subtype.ext this
  · exact hι.parent_apply_of_parent_eq_some (h.parent_eq_of_parent_eq_none _ hx)
  · exact hι.parent_apply_of_parent_eq_some
      (h.parent_eq_of_parent_eq_some _ ⟨x'.val, hr ▸ x'.property⟩ hx)
  · rw [hι.w_eq, h.w_eq]
  · rw [hι.sphere_eq, h.sphere_eq]
  · exact (h.two_le_natCard _).trans (hι.natCard_parent_eq_some_le _)
  · obtain ⟨b, rfl⟩ := σ.surjective b
    simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at hx ⊢
    obtain ⟨e1, e2⟩ := h.leaf b ⟨x.val, hr ▸ x.property⟩ hx
    rw [hρ, hι.w_eq, e2]
    exact ⟨hι.parent_apply_of_parent_eq_some e1, rfl⟩

/-- **Hanging trees of spheres on a level of a tree, at points that do not bubble.** Let `T`
carry attached spheres `u`, `i` be a level of `T`, and `y b ν`, for `b` in a finite type `s`,
points of the plane of `i`, pairwise distinct for each `ν`, with `y b ν → q b`, where no `q b` is
the bubbling point of a child of `i`. Let each `b` come with a tree `S b` with attached spheres
`V b` whose root sphere takes at `∞` the value of `u i` at `q b` (`IsLevelData` on the constant
level `i`).

Then along a subsequence `φ` there are a tree `R` with spheres `U`, and embeddings `ιT` of the
levels of `T` and `ιS b` of those of each `S b` into the levels of `R`, such that

* `ιT` and `ιS` hang the trees `S b` on `T` inside `R`, a level of `T` other than `i` getting no
  new children (`IsHangEmbedding`);
* when `y b` is the only point tending to `q b`, the root of `S b` is a child of `i` found at
  `q b`;
* at a point `p` that is the limit of several `y b`, there is a tree `P` of rescaled differences
  of these points along `φ` (`IsRescalingTree`) whose constant levels embed in `R` through `ιP`
  (`IsConstLevelsEmbedding`): its root as a child of `i`, found at `p`, with its parents and
  bubbling points, each with the constant sphere at the value of `u i` at `p` and with at least
  two children; and the root of each `S b` with `q b = p` takes the place of the leaf of `b` in
  `P`;
* a level `x` of `R` with a constant sphere has at least two children when this holds in every
  `S b` and, if `x` is the image of a level of `T`, at that level of `T`; so every level of `R`
  other than its root has this property when every level of `T` other than its root has it;
* every sphere of `R` is constant, a sphere of `T` or a sphere of some `S b`, so that a property
  of spheres that the constant maps have passes to `R`;
* the non-constant spheres of `R` are those of `T` together with those of the `S b`, with the
  same maps (`HasSameSpheres`);
* the sum over the spheres of `R` of a function that vanishes on constant maps is the sum over
  the spheres of `T` plus the sums over those of the `S b`. -/
theorem exists_strictMono_isRescalingTree_graft {s : Type} [Fintype s] (T : BubbleLevelTree w₀)
    {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) (i : T.ι) {y : s → ℕ → ℝ × ℝ}
    {q : s → ℝ × ℝ} {S : s → BubbleLevelTree 0} {V : ∀ b, (S b).ι → OnePoint ℂ → M}
    (hV : ∀ b, (S b).IsAttached (V b))
    (hl : T.IsLevelData u (fun _ ↦ i) y q fun b ↦ V b (S b).root ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
      (ιT : T.ι ↪ R.ι) (ιS : ∀ b, (S b).ι ↪ R.ι), R.IsHangEmbedding U T u {i} V ιT ιS ∧
      (∀ b, (∀ b', q b' = q b → b' = b) →
        R.parent (ιS b (S b).root) = some (ιT i) ∧ R.w (ιS b (S b).root) = q b) ∧
      (∀ p, 1 < Nat.card {b // q b = p} →
        ∃ (P : BubbleLevelTree p) (e : {b // q b = p} ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ)
          (ε : P.ι → ℕ → ℝ), P.IsRescalingTree (fun (b : {b // q b = p}) ν ↦ y b ν) p φ e c ε ∧
          ∃ ιP, R.IsConstLevelsEmbedding U P e (ιT i) (u i (equivRealProdCLM.symm p : ℂ))
            (fun b ↦ ιS b (S b).root) ιP) ∧
      ((∀ b, (S b).IsStable (V b)) →
        ∀ x, (∀ a, ιT a = x → (∀ z z', u a z = u a z') →
          2 ≤ Nat.card {r // T.parent r = some a}) →
          (∀ z z', U x z = U x z') → 2 ≤ Nat.card {r // R.parent r = some x}) ∧
      (∀ x, (∃ m, U x = fun _ ↦ m) ∨ (∃ a, U x = u a) ∨ ∃ b j, U x = V b j) ∧
      HasSameSpheres U (Sum.elim u (Sigma.uncurry V)) ∧
      HasSphereSum U fun f ↦ ∑ a, f (u a) + ∑ b, ∑ j, f (V b j) := by
  have hqw : ∀ b j, T.parent j = some i → T.w j ≠ q b := hl.w_ne
  have hVq : ∀ b, V b (S b).root ∞ = u i (equivRealProdCLM.symm (q b) : ℂ) := hl.value
  have : ∀ p : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}, Nontrivial {b // q b = p.val} :=
    fun p ↦ Finite.one_lt_card_iff_nontrivial.1 p.property
  obtain ⟨φ, hφ, hP⟩ := exists_strictMono_forall_bubbleLevelTree_of_tendsto
    (κ := {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}}) (α := fun p ↦ {b // q b = p.val})
    (z := fun _ b ν ↦ y b ν) (q := Subtype.val)
    (fun _ ν _ _ h ↦ Subtype.ext (hl.injective_of_const ν h))
    fun _ b ↦ by simpa only [b.property] using hl.tendsto b.val
  choose P e c ε hR using hP
  have hroot (p) (b : {b // q b = p.val}) : e p b ≠ (P p).root :=
    fun h ↦ (hR p).root_notMem_range ⟨b, h⟩
  have hleaf (p) := (hR p).parent_ne_some_apply
  refine ⟨φ, hφ, T.hang i q hqw S P e hroot hleaf, T.hangSphere i q hqw S P e hroot hleaf u V,
    T.hangInl i q hqw S P e hroot hleaf, T.hangInr i q hqw S P e hroot hleaf,
    isHangEmbedding_hang hu hV hVq,
    fun _ hb ↦ ⟨hang_parent_hangInr_root_of_forall T i q hqw S P e hroot hleaf hb,
      hang_w_hangInr_root_of_forall T i q hqw S P e hroot hleaf hb⟩,
    fun p hp ↦ ?_, fun hS x hT ↦ two_le_natCard_hang_of_hangSphere_eq
      (fun p _ hx ↦ (hR p).two_le_natCard hx) x hT hS, fun x ↦ ?_,
    hasSameSpheres_hangSphere u V, hasSphereSum_hangSphere u V⟩
  swap
  · -- A level of `R` is a level of `T`, a level of some `S b`, or a constant level.
    induction x using hang_induction with
    | inl a => exact .inr (.inl ⟨a, hangSphere_hangInl ..⟩)
    | inr b j => exact .inr (.inr ⟨b, j, hangSphere_hangInr ..⟩)
    | const p x => exact .inl ⟨_, hangSphere_hangConst ..⟩
  let p' : {p : ℝ × ℝ // 1 < Nat.card {b // q b = p}} := ⟨p, hp⟩
  exact ⟨P p', e p', c p', ε p', hR p', T.hangConst i q hqw S P e hroot hleaf p',
    ⟨(T.hangConst i q hqw S P e hroot hleaf p').injective,
    hang_parent_hangConst_of_parent_eq_none T i q hqw S P e hroot hleaf p',
    fun _ _ ↦ hang_parent_hangConst_of_parent_eq_some T i q hqw S P e hroot hleaf p',
    hang_w_hangConst T i q hqw S P e hroot hleaf p',
    hangSphere_hangConst T i q hqw S P e hroot hleaf u V p',
    fun x ↦ ((hR p').two_le_natCard x.property).trans
      (natCard_parent_eq_some_le_natCard_hang_parent_eq_some_hangConst T i q hqw S P e hroot hleaf
        p' x),
    fun b x h ↦ ⟨hang_parent_hangInr_root_of_parent_eq_some T i q hqw S P e hroot hleaf p' b x h,
      hang_w_hangInr_root_of_eq T i q hqw S P e hroot hleaf p' b⟩⟩⟩

end SymplecticGeometry.Floer.BubbleLevelTree

end
