/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Levels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckRescalingTrees

/-!
# Trees of spheres on levels and in necks of a tree, along one subsequence

Let `T : BubbleLevelTree w₀` carry attached spheres `u`. Two finite families of trees with
attached spheres are to be placed in `T`: each `b` of `s` on a level `l b` of `T`, at the limit
`q b` of points `y b ν` where no child of `l b` is found, and each `a` of `t` in the neck above a
level `n a` of `T`, at points `z a ν` that tend, with the centres `p (n a) ν` of the level, to
`T.w (n a)`.

`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
does both along one subsequence. It first hangs the trees of `s` by
`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels`
(`BubbleTreeHang/Levels.lean`), which returns a tree `R` into which the levels of `T` embed by
`ιT` with their parents and bubbling points, so that the neck above `n a` in `T` is the neck
above `ιT (n a)` in `R`. It then puts the trees of `t` into the necks of `R` by
`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceAllNeckTrees`
(`AllNeckRescalingTrees.lean`), applied to `ιT ∘ n` along the first subsequence, with the neck
data moved to `R` by `SymplecticGeometry.Floer.BubbleLevelTree.IsNeckData.map`. The trees of
rescaled differences of the first step are passed to the composed subsequence by
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.comp_strictMono`, and those of the
second by `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.of_comp`. The covering of the
levels of the final tree comes from that of `exists_strictMono_isRescalingTree_graft_levels` and
`SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees_induction`; the trees `S b` stay full
subtrees by `SymplecticGeometry.Floer.BubbleLevelTree.IsFullSubtreeEmbedding.spliceAllNeckTrees`.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsLevelsAndNecks`: points of the Riemann sphere,
  read at the levels of `T`, sorted along a subsequence into those tending to `∞`, those with
  level data at given levels (`IsLevelData`, `BubbleTreeHang/LevelData.lean`) and those with
  neck data above given levels (`IsNeckData`, `AllNeckRescalingTrees.lean`), the readings of the
  points of a neck at the level above it tending to `∞` in norm.

It is kept along a reindexing that tends to `∞` (`IsLevelsAndNecks.comp`), in particular after
dropping the first terms of the subsequence (`IsLevelsAndNecks.add`).

* `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice`: the data that the main theorem
  returns, as named fields: the subsequence, the tree `R` with the trees of `s` hung on the levels
  of `T`, its embeddings, and the trees of rescaled differences on the levels and in the necks.
* `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.splicedTree`,
  `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.splicedSphere`: the tree that puts given
  trees `N a` into the necks of such a datum, and its spheres. Its root is the image of the root
  of `T` when no `n a` is that root (`HangAndSplice.splicedTree_root`).
* `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.IsSplice`: the properties, as named
  fields, of that tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.neckLeaves`: the leaves of a neck tree
  of such a datum, indexed by the points that fall into that neck, with which it is a tree of
  rescaled differences (`HangAndSplice.isRescalingTree_neckLeaves`).

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.ιP_ne_ιT`: no constant level of a tree
  of rescaled differences of a hang-and-splice datum is the image of a level of `T`.
* `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.isPlacedConstLevelsMap_splicedInl_ιP`:
  the constant levels of a tree of rescaled differences on a level go into the spliced tree with
  the places of their special points, when none of them goes to the image of a level of `T`:
  then no child in `R` of their images is in the range of `ιT ∘ n`, so no neck tree is spliced
  in below them.
* `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.isPlacedConstLevelsMap_splicedNeck`:
  the levels of a neck tree other than its leaves go into the spliced tree with the places of
  their special points (`IsPlacedConstLevelsMap`, `ReplaceLeavesEmbedding.lean`), the image of the
  level of `T` below the neck and the roots of the trees `N a` taking the places of its leaves;
  the children of its levels there are described by
  `spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesNeck_iff` (`AllNeckTrees.lean`).
* `BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`:
  a datum `HangAndSplice` such that, for all trees `N a` with the right root values,
  `HangAndSplice.IsSplice` holds: the trees of `s` hung on levels of `T` and those of `t` put
  into necks of `T`, along one subsequence, in one tree with attached spheres, each constant or
  one of `T` or of a tree of `s` or `t`, stable inserted levels and the same non-constant
  spheres; every level of that tree is the image of a level of `T`, of an `S b`, of an `N a`, or
  of a constant level of a tree of rescaled differences, either one hung on a level or one in a
  neck.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Filter Function Set Topology
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*}

section Data

variable {X : Type*} {T : BubbleLevelTree w₀} {U : T.ι → OnePoint ℂ → X}

/-- **Points sorted onto given levels and into given necks of a tree, along a subsequence.** Let
`R l` read the points of the Riemann sphere at the level `l` of `T`, and `p` be the centres of the
levels. Along `φ`, the points `y k` with values `v k` split into three disjoint parts: those
outside `s` and `t` tend to `∞`; those of `s` have level data at the levels `l b`, with limits
`q b`, for their readings there (`IsLevelData`); and those of `t` have neck data above the levels
`n a`, for their readings at the parents `m a` of these levels (`IsNeckData`), with `v a` the
value of the sphere `U (n a)` at `∞` and their readings at `n a` tending to `∞` in norm. -/
structure IsLevelsAndNecks (T : BubbleLevelTree w₀) (U : T.ι → OnePoint ℂ → X)
    (R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ) {κ : Type*}
    (y : κ → ℕ → OnePoint ℂ) (v : κ → X) (φ : ℕ → ℕ) (s t : Set κ) (l : s → T.ι)
    (q : s → ℝ × ℝ) (n m : t → T.ι) : Prop where
  disjoint : Disjoint s t
  tendsto_infty : ∀ k ∉ s, k ∉ t → Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)
  isLevelData : T.IsLevelData U l (fun b ν ↦ R (l b) (φ ν) (y b (φ ν))) q fun b ↦ v b
  parent_eq : ∀ a, T.parent (n a) = some (m a)
  apply_eq : ∀ a : t, v a = U (n a) ∞
  isNeckData : T.IsNeckData n (fun j ν ↦ p j (φ ν)) fun a ν ↦ R (m a) (φ ν) (y a (φ ν))
  tendsto_norm : ∀ a : t, Tendsto (fun ν ↦ ‖R (n a) (φ ν) (y a (φ ν))‖) atTop atTop

variable {R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {p : T.ι → ℕ → ℝ × ℝ} {κ : Type*}
  {y : κ → ℕ → OnePoint ℂ} {v : κ → X} {φ : ℕ → ℕ} {s t : Set κ} {l : s → T.ι}
  {q : s → ℝ × ℝ} {n m : t → T.ι}

/-- The sorting of points onto levels and into necks along `φ` holds along `φ ∘ ψ` for every `ψ`
that tends to `∞`. -/
theorem IsLevelsAndNecks.comp (h : T.IsLevelsAndNecks U R p y v φ s t l q n m) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) :
    T.IsLevelsAndNecks U R p y v (fun ν ↦ φ (ψ ν)) s t l q n m where
  disjoint := h.disjoint
  tendsto_infty k hs ht := (h.tendsto_infty k hs ht).comp hψ
  isLevelData := h.isLevelData.comp hψ
  parent_eq := h.parent_eq
  apply_eq := h.apply_eq
  isNeckData := h.isNeckData.comp hψ
  tendsto_norm a := (h.tendsto_norm a).comp hψ

/-- The sorting of points onto levels and into necks along `φ` holds after dropping the first `N`
terms of `φ`. -/
theorem IsLevelsAndNecks.add (h : T.IsLevelsAndNecks U R p y v φ s t l q n m) (N : ℕ) :
    T.IsLevelsAndNecks U R p y v (fun ν ↦ φ (ν + N)) s t l q n m :=
  h.comp (tendsto_add_atTop_nat N)

end Data

/-- **Trees hung on the levels of a tree, and trees of rescaled differences in its necks, along
one subsequence.** Let `T` carry the spheres `u`; let each `b` of `s` come with a level `l b`,
points `y b ν` with limits `q b` and a tree `S b` with spheres `V b`; and let each `a` of `t` fall
into the neck above the level `n a` of `T`, with `p j ν` the centre of the level `j` and `z a ν`
the point of `a`. The structure gathers:

* a subsequence `φ`;
* a tree `R` with spheres `U`, and embeddings `ιT` of `T` and `ιS b` of the `S b`
  (`IsHangEmbedding`), where the root of `S b` is a child of `ιT (l b)` at the point `q b` when no
  other `b'` has the same level and limit;
* for each level and point `k` of `T` at which several `y b` meet, a tree `P k` of rescaled
  differences of these `y b` along `φ` (`IsRescalingTree`), whose levels other than its leaves go
  into `R` by `ιP k`, with the constant sphere at the value of `u k.1` at `k.2`
  (`IsConstLevelsEmbedding`); moreover each child in `R` of the image of a constant level is the
  image of a constant child of it, or the root of an `S b` whose leaf is a child of it
  (`IsPlacedConstLevelsMap`);
* for each level `r` of `R` in the range of `ιT ∘ n`, a tree `Rn r` with leaves `en r`: the
  centre (`none`) and the `a` with `ιT (n a) = r`; for `r = ιT (n a)` it is a tree of rescaled
  differences along `φ` of `p (n a)` and of the points `z a'` of these `a'`.

What the tree `R.spliceAllNeckTrees (ιT ∘ n) hleaf N` (`HangAndSplice.splicedTree`) satisfies,
for trees `N a` put into the necks at the leaves of `a`, is `HangAndSplice.IsSplice`. -/
structure HangAndSplice {s t : Type} (T : BubbleLevelTree w₀) (u : T.ι → OnePoint ℂ → M)
    (l : s → T.ι) (y : s → ℕ → ℝ × ℝ) (q : s → ℝ × ℝ) (S : s → BubbleLevelTree 0)
    (V : ∀ b, (S b).ι → OnePoint ℂ → M) (n : t → T.ι) (p : T.ι → ℕ → ℝ × ℝ)
    (z : t → ℕ → ℝ × ℝ) where
  /-- The subsequence. -/
  φ : ℕ → ℕ
  strictMono_φ : StrictMono φ
  /-- The tree `T` with the trees `S b` hung on its levels. -/
  R : BubbleLevelTree w₀
  /-- The spheres of `R`. -/
  U : R.ι → OnePoint ℂ → M
  /-- The embedding of `T` in `R`. -/
  ιT : T.ι ↪ R.ι
  /-- The embeddings of the trees `S b` in `R`. -/
  ιS : ∀ b, (S b).ι ↪ R.ι
  isHangEmbedding : R.IsHangEmbedding U T u (range l) V ιT ιS
  parent_ιS_root : ∀ b, (∀ b', l b' = l b → q b' = q b → b' = b) →
    R.parent (ιS b (S b).root) = Option.some (ιT (l b)) ∧ R.w (ιS b (S b).root) = q b
  /-- The trees of rescaled differences at the points where several `y b` meet. -/
  P : ∀ k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}},
    BubbleLevelTree k.val.2
  /-- The leaves of the trees `P k`. -/
  eP : ∀ k, {b // l b = k.val.1 ∧ q b = k.val.2} ↪ (P k).ι
  /-- The centres of the levels of the trees `P k`. -/
  cP : ∀ k, (P k).ι → ℕ → ℝ × ℝ
  /-- The scales of the levels of the trees `P k`. -/
  εP : ∀ k, (P k).ι → ℕ → ℝ
  /-- The levels of `R` of the levels of the trees `P k` other than their leaves. -/
  ιP : ∀ k, {x // x ∉ range (eP k)} → R.ι
  isRescalingTree_P : ∀ k,
    (P k).IsRescalingTree (fun (b : {b // l b = k.val.1 ∧ q b = k.val.2}) ν ↦ y b ν) k.val.2 φ
      (eP k) (cP k) (εP k)
  isConstLevelsEmbedding_P : ∀ k,
    R.IsConstLevelsEmbedding U (P k) (eP k) (Option.some (ιT k.val.1))
      (u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) (fun b ↦ ιS b (S b).root) (ιP k)
  /-- Every child in `R` of the image of a constant level `x` of `P k` is the image of a constant
  child of `x`, or the root of an `S b` whose leaf is a child of `x`. -/
  child_P : ∀ k (x : {x // x ∉ range (eP k)}) r, R.parent r = Option.some (ιP k x) →
    (∃ x' : {x // x ∉ range (eP k)}, (P k).parent x'.val = Option.some x.val ∧ r = ιP k x') ∨
      ∃ b, (P k).parent (eP k b) = Option.some x.val ∧ r = ιS b (S b).root
  /-- The trees of rescaled differences in the necks of `R` above the levels `ιT (n a)`. -/
  Rn : (r : range (ιT ∘ n)) → BubbleLevelTree (R.w r)
  /-- The leaves of the trees `Rn r`: the centre (`none`) and the `a` with `ιT (n a) = r`. -/
  en : (r : range (ιT ∘ n)) → Option {a // (ιT ∘ n) a = r} ↪ (Rn r).ι
  /-- The centres of the levels of the trees `Rn r`. -/
  cn : (r : range (ιT ∘ n)) → (Rn r).ι → ℕ → ℝ × ℝ
  /-- The scales of the levels of the trees `Rn r`. -/
  εn : (r : range (ιT ∘ n)) → (Rn r).ι → ℕ → ℝ
  hleaf : ∀ r x k, (Rn r).parent k ≠ Option.some (en r x)
  isRescalingTree_Rn : ∀ a, (Rn ⟨ιT (n a), a, rfl⟩).IsRescalingTree
    (fun x ν ↦ x.elim (p (n a) ν) (z ·.val ν)) (T.w (n a)) φ (en ⟨ιT (n a), a, rfl⟩)
    (cn ⟨ιT (n a), a, rfl⟩) (εn ⟨ιT (n a), a, rfl⟩)

namespace HangAndSplice

variable {s t : Type} {T : BubbleLevelTree w₀} {u : T.ι → OnePoint ℂ → M} {l : s → T.ι}
  {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ} {S : s → BubbleLevelTree 0}
  {V : ∀ b, (S b).ι → OnePoint ℂ → M} {n : t → T.ι} {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ}

/-- The constant levels of a tree `C.P k` of rescaled differences go into `C.R` by `C.ιP k` as
`IsPlacedConstLevelsMap` says: below the image of `C.ιT k.1`, with the constant sphere at the
value of `u k.1` at `k.2`, the root of `S b` taking the place of the leaf of `b`. -/
theorem isPlacedConstLevelsMap_P (C : T.HangAndSplice u l y q S V n p z) (k) :
    C.R.IsPlacedConstLevelsMap C.U (C.P k) (C.eP k) (some (C.ιT k.val.1))
      (u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) (fun b ↦ C.ιS b (S b).root) (C.ιP k) :=
  (C.isConstLevelsEmbedding_P k).isPlacedConstLevelsMap (C.child_P k)

/-- No constant level of a tree `C.P k` of rescaled differences is the image of a level of `T`:
the points `y b` that meet at `k` tend to the point `k.2` of the level `k.1`, at which no child of
`k.1` sits (`IsLevelData`). -/
theorem ιP_ne_ιT (C : T.HangAndSplice u l y q S V n p z) {v : s → M}
    (hl : T.IsLevelData u l y q v) (k) (x : {x // x ∉ range (C.eP k)}) (a : T.ι) :
    C.ιP k x ≠ C.ιT a := by
  obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.1 (Nat.zero_lt_of_lt k.property)).1
  refine (C.isConstLevelsEmbedding_P k).apply_ne_apply C.isHangEmbedding.inl
    (C.isRescalingTree_P k).parent_ne_some_apply (fun j hj ↦ ?_) x a
  rw [← hb.2]
  exact hl.w_ne b j (by rw [hb.1]; exact hj)

/-- The leaves of the neck tree above `C.ιT (n a)`, indexed by the `a'` with `n a' = n a`. -/
noncomputable def neckLeaves (C : T.HangAndSplice u l y q S V n p z) (a : t) :
    Option {a' // n a' = n a} ↪ (C.Rn ⟨C.ιT (n a), a, rfl⟩).ι :=
  .trans (Equiv.subtypeEquivRight fun _ ↦ C.ιT.injective.eq_iff.symm).optionCongr.toEmbedding
    (C.en ⟨C.ιT (n a), a, rfl⟩)

theorem neckLeaves_def (C : T.HangAndSplice u l y q S V n p z) (a : t) :
    C.neckLeaves a =
      .trans
        (Equiv.subtypeEquivRight fun _ ↦ C.ιT.injective.eq_iff.symm).optionCongr.toEmbedding
        (C.en ⟨C.ιT (n a), a, rfl⟩) :=
  (rfl)

/-- The leaf `none` of the neck tree above `C.ιT (n a)` is its centre, the leaf `none` of
`C.en`. -/
@[simp]
theorem neckLeaves_none (C : T.HangAndSplice u l y q S V n p z) (a : t) :
    C.neckLeaves a none = C.en ⟨C.ιT (n a), a, rfl⟩ none :=
  (rfl)

/-- The leaf `some a'` of the neck tree above `C.ιT (n a)`, for `n a' = n a`, is the leaf of `a'`
in `C.en`. -/
@[simp]
theorem neckLeaves_some (C : T.HangAndSplice u l y q S V n p z) (a : t) (a' : {a' // n a' = n a}) :
    C.neckLeaves a (some a') =
      C.en ⟨C.ιT (n a), a, rfl⟩ (some ⟨a'.val, congrArg C.ιT a'.property⟩) :=
  (rfl)

/-- The leaves `C.neckLeaves a` are the leaves of the neck tree above `C.ιT (n a)`. -/
theorem range_neckLeaves (C : T.HangAndSplice u l y q S V n p z) (a : t) :
    range (C.neckLeaves a) = range (C.en ⟨C.ιT (n a), a, rfl⟩) :=
  (Equiv.surjective _).range_comp _

/-- The neck tree above `C.ιT (n a)` is a tree of rescaled differences of the centre `p (n a)`
and the points `z a'` with `n a' = n a`, with leaves `C.neckLeaves a`. -/
theorem isRescalingTree_neckLeaves (C : T.HangAndSplice u l y q S V n p z) (a : t) :
    (C.Rn ⟨C.ιT (n a), a, rfl⟩).IsRescalingTree (fun x ν ↦ x.elim (p (n a) ν) (z ·.val ν))
      (T.w (n a)) C.φ (C.neckLeaves a) (C.cn ⟨C.ιT (n a), a, rfl⟩)
      (C.εn ⟨C.ιT (n a), a, rfl⟩) := by
  rw [neckLeaves_def]
  convert (C.isRescalingTree_Rn a).comp_equiv
    (Equiv.optionCongr (Equiv.subtypeEquivRight fun _ ↦ C.ιT.injective.eq_iff.symm)) using 2 with x
  cases x <;> rfl

variable [Fintype t]

/-- **The tree with trees `N a` put into the necks of a hang-and-splice datum**: the trees
`C.Rn r` are spliced into the necks of `C.R` above the levels `C.ιT (n a)`, and `N a` takes the
place of the leaf of `a`. -/
noncomputable abbrev splicedTree (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) : BubbleLevelTree w₀ :=
  C.R.spliceAllNeckTrees (C.ιT ∘ n) C.hleaf N

theorem splicedTree_def (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) :
    C.splicedTree N = C.R.spliceAllNeckTrees (C.ιT ∘ n) C.hleaf N :=
  (rfl)

/-- A level of `C.R`, as a level of the spliced tree `C.splicedTree N`. -/
noncomputable abbrev splicedInl (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) (r : C.R.ι) : (C.splicedTree N).ι :=
  C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N r

theorem splicedInl_def (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) (r : C.R.ι) :
    C.splicedInl N r = C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N r :=
  (rfl)

/-- A level `x` of the neck tree `C.Rn r` outside its leaves, as a level of the spliced tree
`C.splicedTree N`. -/
noncomputable abbrev splicedNeck (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) (r : range (C.ιT ∘ n)) (x : (C.Rn r).ι)
    (hx : x ∉ range (C.en r)) : (C.splicedTree N).ι :=
  C.R.spliceAllNeckTreesNeck (C.ιT ∘ n) C.hleaf N r x hx

theorem splicedNeck_def (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) (r : range (C.ιT ∘ n)) (x : (C.Rn r).ι)
    (hx : x ∉ range (C.en r)) :
    C.splicedNeck N r x hx = C.R.spliceAllNeckTreesNeck (C.ιT ∘ n) C.hleaf N r x hx :=
  (rfl)

/-- A level `k` of the tree `N a`, as a level of the spliced tree `C.splicedTree N`. -/
noncomputable abbrev splicedInr (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) (a : t) (k : (N a).ι) : (C.splicedTree N).ι :=
  C.R.spliceAllNeckTreesInr (C.ιT ∘ n) C.hleaf N a k

theorem splicedInr_def (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) (a : t) (k : (N a).ι) :
    C.splicedInr N a k = C.R.spliceAllNeckTreesInr (C.ιT ∘ n) C.hleaf N a k :=
  (rfl)

/-- The embedding of the levels of `C.R` in the spliced tree `C.splicedTree N`. -/
noncomputable abbrev splicedInlEmbedding (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) : C.R.ι ↪ (C.splicedTree N).ι :=
  C.R.spliceAllNeckTreesInlEmbedding (C.ιT ∘ n) C.hleaf N

theorem splicedInlEmbedding_def (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) :
    C.splicedInlEmbedding N = C.R.spliceAllNeckTreesInlEmbedding (C.ιT ∘ n) C.hleaf N :=
  (rfl)

/-- The embedding of the levels of the tree `N a` in the spliced tree `C.splicedTree N`. -/
noncomputable abbrev splicedInrEmbedding (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) (a : t) : (N a).ι ↪ (C.splicedTree N).ι :=
  C.R.spliceAllNeckTreesInrEmbedding (C.ιT ∘ n) C.hleaf N a

theorem splicedInrEmbedding_def (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) (a : t) :
    C.splicedInrEmbedding N a = C.R.spliceAllNeckTreesInrEmbedding (C.ιT ∘ n) C.hleaf N a :=
  (rfl)

/-- **The spheres of the tree `C.splicedTree N`**, for spheres `W a` on the trees `N a`: the
spheres of `C.R` on its levels, the `W a` on the levels of the `N a`, and on the other levels of a
neck tree `C.Rn r` the constant sphere at the value of `C.U r` at `∞`. These are the spheres
`spliceAllNeckTreesSphere` of `C.R.spliceAllNeckTrees` at the spheres `C.U`. -/
noncomputable def splicedSphere (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    {N : t → BubbleLevelTree w₁} (W : ∀ a, (N a).ι → OnePoint ℂ → M) :
    (C.splicedTree N).ι → OnePoint ℂ → M :=
  spliceAllNeckTreesSphere (C.ιT ∘ n) C.hleaf C.U W

theorem splicedSphere_def (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    {N : t → BubbleLevelTree w₁} (W : ∀ a, (N a).ι → OnePoint ℂ → M) :
    C.splicedSphere W = spliceAllNeckTreesSphere (C.ιT ∘ n) C.hleaf C.U W :=
  (rfl)

/-- On a level of `C.R`, the sphere of the spliced tree is the sphere `C.U` of that level. -/
@[simp]
theorem splicedSphere_splicedInl (C : T.HangAndSplice u l y q S V n p z)
    {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁} (W : ∀ a, (N a).ι → OnePoint ℂ → M) (r : C.R.ι) :
    C.splicedSphere W (C.splicedInl N r) = C.U r := by
  rw [splicedSphere_def, spliceAllNeckTreesSphere_spliceAllNeckTreesInl]

/-- On a level `x` of a neck tree `C.Rn r` that is not one of its leaves, the sphere of the
spliced tree is the constant sphere at the value of `C.U r` at `∞`. -/
@[simp]
theorem splicedSphere_splicedNeck (C : T.HangAndSplice u l y q S V n p z)
    {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁} (W : ∀ a, (N a).ι → OnePoint ℂ → M)
    (r : range (C.ιT ∘ n)) (x : (C.Rn r).ι) (hx : x ∉ range (C.en r)) :
    C.splicedSphere W (C.splicedNeck N r x hx) =
      fun _ ↦ C.U r ∞ := by
  rw [splicedSphere_def, spliceAllNeckTreesSphere_spliceAllNeckTreesNeck]

/-- On a level `k` of a tree `N a`, the sphere of the spliced tree is the sphere `W a k`. -/
@[simp]
theorem splicedSphere_splicedInr (C : T.HangAndSplice u l y q S V n p z)
    {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁} (W : ∀ a, (N a).ι → OnePoint ℂ → M) (a : t)
    (k : (N a).ι) :
    C.splicedSphere W (C.splicedInr N a k) = W a k := by
  rw [splicedSphere_def, spliceAllNeckTreesSphere_spliceAllNeckTreesInr]

/-- At the image of a level `a` of `T`, the sphere of the spliced tree is the sphere `u a`. -/
theorem splicedSphere_splicedInl_ιT (C : T.HangAndSplice u l y q S V n p z)
    {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁} (W : ∀ a, (N a).ι → OnePoint ℂ → M) (a : T.ι) :
    C.splicedSphere W (C.splicedInl N (C.ιT a)) = u a := by
  rw [splicedSphere_splicedInl, C.isHangEmbedding.inl.sphere_eq]

/-- At the image of a constant level `x` of a tree `C.P k` of rescaled differences, the sphere of
the spliced tree is the constant sphere at the value of `u k.1` at `k.2`. -/
theorem splicedSphere_splicedInl_ιP (C : T.HangAndSplice u l y q S V n p z)
    {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁} (W : ∀ a, (N a).ι → OnePoint ℂ → M) (k)
    (x : {x // x ∉ range (C.eP k)}) :
    C.splicedSphere W (C.splicedInl N (C.ιP k x)) =
      fun _ ↦ u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ) := by
  rw [splicedSphere_splicedInl, (C.isConstLevelsEmbedding_P k).sphere_eq]

/-- On a level `x` of the neck tree above `C.ιT (n a)` that is not one of its leaves, the sphere
of the spliced tree is the constant sphere at the value of `u (n a)` at `∞`. -/
theorem splicedSphere_splicedNeck_ιT (C : T.HangAndSplice u l y q S V n p z)
    {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁} (W : ∀ a, (N a).ι → OnePoint ℂ → M) (a : t)
    (x : (C.Rn ⟨C.ιT (n a), a, rfl⟩).ι) (hx : x ∉ range (C.en ⟨C.ιT (n a), a, rfl⟩)) :
    C.splicedSphere W (C.splicedNeck N ⟨C.ιT (n a), a, rfl⟩ x hx) = fun _ ↦ u (n a) ∞ := by
  rw [splicedSphere_splicedNeck, C.isHangEmbedding.inl.sphere_eq]

/-- Each tree `S b` is a full subtree of the spliced tree, with its spheres `V b`, by `C.ιS b`
followed by the inclusion of `C.R`. -/
theorem isFullSubtreeEmbedding_S (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    {N : t → BubbleLevelTree w₁} (W : ∀ a, (N a).ι → OnePoint ℂ → M) (b : s) :
    (C.splicedTree N).IsFullSubtreeEmbedding (C.splicedSphere W) (S b) (V b)
      ((C.ιS b).trans (C.splicedInlEmbedding N)) :=
  (C.isHangEmbedding.inr b).spliceAllNeckTrees fun j ⟨a, ha⟩ ↦
    C.isHangEmbedding.inr_ne_inl b j (n a) ha.symm

/-- Each tree `N a` is a full subtree of the spliced tree, with its spheres `W a`. -/
theorem isFullSubtreeEmbedding_N (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    {N : t → BubbleLevelTree w₁} (W : ∀ a, (N a).ι → OnePoint ℂ → M) (a : t) :
    (C.splicedTree N).IsFullSubtreeEmbedding (C.splicedSphere W) (N a) (W a)
      (C.splicedInrEmbedding N a) := by
  rw [splicedSphere_def]
  exact isFullSubtreeEmbedding_spliceAllNeckTreesInrEmbedding C.U W a

/-- **The root of the spliced tree is the image of the root of `T`** when no `n a` is the root
of `T`: then no neck tree is put above the root of `C.R`. -/
theorem splicedTree_root (C : T.HangAndSplice u l y q S V n p z) (hn : ∀ a, n a ≠ T.root)
    {w₁ : ℝ × ℝ} (N : t → BubbleLevelTree w₁) :
    (C.splicedTree N).root = C.splicedInl N (C.ιT T.root) :=
  C.isHangEmbedding.inl.spliceAllNeckTrees_root_of_forall_ne hn C.hleaf N

/-- **The neck tree above `C.ιT (n a)` in the spliced tree, with the places of its special
points.** When `m` is the parent of `n a` in `T`, the levels of the neck tree
`C.Rn ⟨C.ιT (n a), a, rfl⟩` other than its leaves `C.neckLeaves a` go into `C.splicedTree N`, with
the spheres `C.splicedSphere W`, as `IsPlacedConstLevelsMap` says: below the image of `C.ιT m`,
with the constant sphere at the value of `u (n a)` at `∞`, the image of `C.ιT (n a)` taking the
place of the centre `none` and the root of `N a'` that of the leaf `some a'`. -/
theorem isPlacedConstLevelsMap_splicedNeck (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) (W : ∀ a, (N a).ι → OnePoint ℂ → M) (a : t) {m : T.ι}
    (hm : T.parent (n a) = some m) :
    (C.splicedTree N).IsPlacedConstLevelsMap (C.splicedSphere W) (C.Rn ⟨C.ιT (n a), a, rfl⟩)
      (C.neckLeaves a) (some (C.splicedInl N (C.ιT m))) (u (n a) ∞)
      (fun x ↦ x.elim (C.splicedInl N (C.ιT (n a))) fun a' ↦ C.splicedInr N a'.val (N a'.val).root)
      (fun x ↦ C.splicedNeck N ⟨C.ιT (n a), a, rfl⟩ x.val (C.range_neckLeaves a ▸ x.property)) where
  injective _ _ h := Subtype.ext (eq_of_heq ((spliceAllNeckTreesNeck_inj ..).1 h).2)
  parent_eq_of_parent_eq_none x hx := by
    obtain ⟨x, hx'⟩ := x
    obtain rfl := ((C.Rn _).parent_eq_none_iff x).1 hx
    rw [splicedNeck_def, spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_root,
      C.isHangEmbedding.inl.parent_eq, hm, Option.map_some, Option.map_some]
  parent_eq_of_parent_eq_some _ _ hx :=
    spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_of_parent_eq_some _ hx
  sphere_eq _ := C.splicedSphere_splicedNeck_ιT W a _ _
  w_eq _ _ _ := spliceAllNeckTrees_w_spliceAllNeckTreesNeck ..
  leaf b _ hx := by
    cases b with
    | none =>
      rw [neckLeaves_none] at hx ⊢
      exact ⟨spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_mem _ hx,
        spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_mem (⟨C.ιT (n a), a, rfl⟩ : range (C.ιT ∘ n))⟩
    | some a' =>
      rw [neckLeaves_some] at hx ⊢
      exact ⟨spliceAllNeckTrees_parent_spliceAllNeckTreesInr_root hx,
        spliceAllNeckTrees_w_spliceAllNeckTreesInr_root (j := ⟨C.ιT (n a), a, rfl⟩) ⟨a'.val, _⟩⟩
  child _ r hr := by
    rcases spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesNeck_iff.1 hr with
      ⟨h, rfl⟩ | ⟨r', hr', h, rfl⟩ | ⟨a', h, rfl⟩
    · exact .inr ⟨none, h, rfl⟩
    · exact .inl ⟨⟨r', C.range_neckLeaves a ▸ hr'⟩, h, rfl⟩
    · exact .inr ⟨some ⟨a'.val, C.ιT.injective a'.property⟩, h, rfl⟩

/-- **A tree of rescaled differences on a level, in the spliced tree, with the places of its
special points.** When no constant level of `C.P k` goes by `C.ιP k` to the image of a level of
`T`, the constant levels of `C.P k` go into `C.splicedTree N` by `C.splicedInl N ∘ C.ιP k`, with
the spheres `C.splicedSphere W`, as `IsPlacedConstLevelsMap` says: below the image of
`C.ιT k.1`, with the constant sphere at the value of `u k.1` at `k.2`, the image of the root of
`S b` taking the place of the leaf of `b`. The hypothesis holds by `HangAndSplice.ιP_ne_ιT`. -/
theorem isPlacedConstLevelsMap_splicedInl_ιP (C : T.HangAndSplice u l y q S V n p z)
    {w₁ : ℝ × ℝ} (N : t → BubbleLevelTree w₁) (W : ∀ a, (N a).ι → OnePoint ℂ → M) (k)
    (hdisj : ∀ x a, C.ιP k x ≠ C.ιT a) :
    (C.splicedTree N).IsPlacedConstLevelsMap (C.splicedSphere W) (C.P k) (C.eP k)
      (some (C.splicedInl N (C.ιT k.val.1))) (u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ))
      (fun b ↦ C.splicedInl N (C.ιS b (S b).root)) (fun x ↦ C.splicedInl N (C.ιP k x)) := by
  have H := C.isPlacedConstLevelsMap_P k
  have hk (x) : C.ιP k x ∉ range (C.ιT ∘ n) := fun ⟨a, ha⟩ ↦ hdisj x (n a) ha.symm
  have hS (b : s) : C.ιS b (S b).root ∉ range (C.ιT ∘ n) := fun ⟨a, ha⟩ ↦
    C.isHangEmbedding.inr_ne_inl b _ (n a) ha.symm
  refine
    { injective := fun x x' h ↦ H.injective (spliceAllNeckTreesInl_injective _ _ _ _ h)
      parent_eq_of_parent_eq_none := fun x hx ↦ ?_
      parent_eq_of_parent_eq_some := fun x x' hx ↦ ?_
      sphere_eq := fun x ↦ C.splicedSphere_splicedInl_ιP W k x
      w_eq := fun x x' hx ↦ (spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_notMem (hk x)).trans
        (H.w_eq x x' hx)
      leaf := fun b x hx ↦ ?_
      child := fun x r hr ↦ ?_ }
  · rw [spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem (hk x),
      H.parent_eq_of_parent_eq_none x hx, Option.map_some]
  · rw [spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem (hk x),
      H.parent_eq_of_parent_eq_some x x' hx, Option.map_some]
  · obtain ⟨h, hw⟩ := H.leaf b x hx
    refine ⟨?_, (spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_notMem (hS b)).trans hw⟩
    rw [spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem (hS b), h, Option.map_some]
  · -- A child in `C.R` of the image of a constant level is the image of a constant level or the
    -- root of an `S b`, so it is outside the range of `C.ιT ∘ n` and is no neck.
    obtain ⟨c, h, ⟨-, rfl⟩ | ⟨hcn, -⟩⟩ :=
      spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_iff.1 hr
    · rcases H.child x c h with ⟨x', hx', rfl⟩ | ⟨b, hb, rfl⟩
      exacts [.inl ⟨x', hx', rfl⟩, .inr ⟨b, hb, rfl⟩]
    · rcases H.child x c h with ⟨x', -, rfl⟩ | ⟨b, -, rfl⟩
      exacts [(hk x' hcn).elim, (hS b hcn).elim]

/-- **The properties of the tree with trees `N a` put into the necks of a hang-and-splice
datum.** For trees `N a` with spheres `W a`, the predicate says that the tree `C.splicedTree N`,
with the spheres `C.splicedSphere W`:

* has attached spheres (`isAttached`);
* has at least two children at every inserted level of a neck (`two_le_natCard_neck`);
* has at least two children at a level `x` with a constant sphere, when this holds on every
  `S b`, on every `N a` and, if `x` is the image of a level of `T`, at that level of `T`
  (`two_le_natCard`);
* has as each of its spheres a constant map, a sphere of `T`, of some `S b` or of some `N a`
  (`exists_sphere_eq`);
* has as its non-constant spheres those of `T`, of the `S b` and of the `N a`, with the same maps
  (`hasSameSpheres`);
* has as each of its levels the image of a level of `T`, of a level of some `S b`, of a constant
  level of some `C.P k`, of a level of some neck tree outside the range of its `C.en`, or of a
  level of some `N a` (`exists_eq`).

The spheres at the images of the levels of `T`, at the constant levels of the `C.P k` and at the
kept levels of the neck trees, and the full subtrees `S b` and `N a`, are the same for every
datum: they are `HangAndSplice.splicedSphere_splicedInl_ιT`,
`HangAndSplice.splicedSphere_splicedInl_ιP`,
`HangAndSplice.splicedSphere_splicedNeck_ιT`,
`HangAndSplice.isFullSubtreeEmbedding_S` and `HangAndSplice.isFullSubtreeEmbedding_N`. -/
structure IsSplice (C : T.HangAndSplice u l y q S V n p z) {w₁ : ℝ × ℝ}
    (N : t → BubbleLevelTree w₁) (W : ∀ a, (N a).ι → OnePoint ℂ → M) : Prop where
  isAttached : (C.splicedTree N).IsAttached (C.splicedSphere W)
  two_le_natCard_neck : ∀ r k hk, 2 ≤ Nat.card {x //
    (C.splicedTree N).parent x =
      Option.some (C.splicedNeck N r k hk)}
  two_le_natCard : (∀ b, (S b).IsStable (V b)) → (∀ a, (N a).IsStable (W a)) →
    ∀ x, (∀ a, C.splicedInl N (C.ιT a) = x →
      (∀ z z', u a z = u a z') → 2 ≤ Nat.card {r // T.parent r = Option.some a}) →
    (∀ z z', C.splicedSphere W x z = C.splicedSphere W x z') →
    2 ≤ Nat.card {k // (C.splicedTree N).parent k = Option.some x}
  exists_sphere_eq : ∀ x : (C.splicedTree N).ι,
    (∃ m, C.splicedSphere W x = fun _ ↦ m) ∨ (∃ a, C.splicedSphere W x = u a) ∨
    (∃ b j, C.splicedSphere W x = V b j) ∨ ∃ a k, C.splicedSphere W x = W a k
  hasSameSpheres : HasSameSpheres (C.splicedSphere W)
    (Sum.elim (Sum.elim u (Sigma.uncurry V)) (Sigma.uncurry W))
  exists_eq : ∀ X : (C.splicedTree N).ι,
    (∃ a, C.splicedInl N (C.ιT a) = X) ∨
    (∃ b j, C.splicedInl N (C.ιS b j) = X) ∨
    (∃ k x, C.splicedInl N (C.ιP k x) = X) ∨
    (∃ a x hx,
      C.splicedNeck N ⟨C.ιT (n a), a, rfl⟩ x hx = X) ∨
    ∃ a k, C.splicedInr N a k = X

end HangAndSplice

/-- **Trees of spheres hung on levels and put into necks of a tree, along one subsequence.** Let
`T` carry attached spheres `u`.

* Let each `b` of a finite type `s` come with a level `l b` of `T`, points `y b ν → q b` such
  that for each `ν` two distinct `b` on one level have distinct points, where `q b` is the
  bubbling point of no child of `l b`, and a tree `S b` with attached spheres `V b` whose root
  sphere takes at `∞` the value of `u (l b)` at `q b` (`IsLevelData`).
* Let `n : t → T.ι`, for a finite type `t`, send each `a` to the level above whose neck it
  falls; let `p j ν` be the centre of the level `j` and `z a ν` the point of `a`, read in the
  coordinates of the level above `n a`, such that for every `ν` and `j` the point `p j ν` and the
  points `z a ν` with `n a = j` are pairwise distinct, and `p (n a)` and `z a` tend to
  `T.w (n a)` (`IsNeckData`).

Then there is a datum `C : T.HangAndSplice u l y q S V n p z`: along one subsequence, a tree with
the trees `S b` hung on the levels of `T`, trees of rescaled differences at the points where
several `y b` meet, and trees of rescaled differences of the centres and the points `z a` in the
necks above the levels `n a`. For all trees `N a` of attached spheres `W a` whose roots take at
`∞` the value of `u (n a)` at `∞`, the tree that puts the `N a` into these necks has the
properties of `HangAndSplice.IsSplice`. -/
theorem exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees {s t : Type}
    [Finite s] [Fintype t] (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u) (l : s → T.ι) {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ}
    {S : s → BubbleLevelTree 0} {V : ∀ b, (S b).ι → OnePoint ℂ → M}
    (hV : ∀ b, (S b).IsAttached (V b)) (hl : T.IsLevelData u l y q fun b ↦ V b (S b).root ∞)
    (n : t → T.ι) {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ}
    (hn : T.IsNeckData n p z) :
    ∃ C : T.HangAndSplice u l y q S V n p z, ∀ {w₁ : ℝ × ℝ} (N : t → BubbleLevelTree w₁)
      {W : ∀ a, (N a).ι → OnePoint ℂ → M}, (∀ a, (N a).IsAttached (W a)) →
      (∀ a, W a (N a).root ∞ = u (n a) ∞) → C.IsSplice N W := by
  classical
  -- Hang the trees of `s` on their levels.
  obtain ⟨φ₁, hφ₁, R, U, ιT, ιS, H, h9, ⟨P, eP, cP, εP, ιP, hP, hcov⟩, hstab, hU, hsame⟩ :=
    exists_strictMono_isRescalingTree_graft_levels T hu l hV hl
  -- The centres of the necks of `T`, read on the levels of `R` along `φ₁`.
  set p' : R.ι → ℕ → ℝ × ℝ := extend ιT (fun j ν ↦ p j (φ₁ ν)) fun _ _ ↦ 0
  have hp'T (j : T.ι) : p' (ιT j) = fun ν ↦ p j (φ₁ ν) := ιT.injective.extend_apply _ _ j
  -- Put the trees of `t` into the necks of `R` above the levels `ιT (n a)`.
  obtain ⟨φ₂, hφ₂, Rn, e, c, ε, hleaf, hRn, hneck⟩ :=
    exists_strictMono_isRescalingTree_spliceAllNeckTrees R (ιT ∘ n) (p := p')
      (y := fun a ν ↦ z a (φ₁ ν)) ((hn.comp hφ₁.tendsto_atTop).map ιT.injective H.inl.w_eq hp'T)
  refine ⟨
    { φ := φ₁ ∘ φ₂
      strictMono_φ := hφ₁.comp hφ₂
      R := R
      U := U
      ιT := ιT
      ιS := ιS
      isHangEmbedding := H
      parent_ιS_root := h9
      P := P
      eP := eP
      cP := cP
      εP := εP
      ιP := ιP
      isRescalingTree_P := fun k ↦ (hP k).1.comp_strictMono hφ₂
      isConstLevelsEmbedding_P := fun k ↦ (hP k).2.1
      child_P := fun k ↦ (hP k).2.2.child
      Rn := Rn
      en := e
      cn := fun r k m ↦ c r k (invFun φ₁ m)
      εn := fun r k m ↦ ε r k (invFun φ₁ m)
      hleaf := hleaf
      isRescalingTree_Rn := fun a ↦ ?_ }, fun N W hW hWroot ↦ ?_⟩
  · have := hRn ⟨ιT (n a), a, rfl⟩
    rw [hp'T] at this
    rw [← H.inl.w_eq]
    exact IsRescalingTree.of_comp
      (z := fun (x : Option {b // (ιT ∘ n) b = ιT (n a)}) ν ↦ x.elim (p (n a) ν) (z ·.val ν))
      hφ₁.injective this
  · have hWroot' (a : t) : W a (N a).root ∞ = U ((ιT ∘ n) a) ∞ := by
      rw [comp_apply, H.inl.sphere_eq]
      exact hWroot a
    obtain ⟨k1, k2, k3, kU⟩ := hneck N H.isAttached hW hWroot'
    refine
      { isAttached := k1
        two_le_natCard_neck := k2
        two_le_natCard := fun hS hN x hT ↦
          k3 hN x fun r hr ↦ hstab hS r fun a ha ↦ hT a (by rw [ha]; exact hr)
        exists_sphere_eq := fun x ↦ ?_
        hasSameSpheres := (hasSameSpheres_spliceAllNeckTrees U W).trans (hsame.sumElim .rfl)
        exists_eq := fun X ↦ ?_ }
    · -- A sphere of the new tree is constant, one of `R` or one of an `N a`; and a sphere of `R`
      -- is constant, one of `T` or one of an `S b`.
      obtain h | ⟨r, h⟩ | ⟨a, k, h⟩ := kU x
      · exact .inl h
      · obtain ⟨m, h'⟩ | ⟨a, h'⟩ | ⟨b, j, h'⟩ := hU r
        exacts [.inl ⟨m, h.trans h'⟩, .inr (.inl ⟨a, h.trans h'⟩),
          .inr (.inr (.inl ⟨b, j, h.trans h'⟩))]
      · exact .inr (.inr (.inr ⟨a, k, h⟩))
    · -- A level of the new tree is a level of `R`, of a neck tree or of an `N a`; and a level of
      -- `R` is a level of `T`, of an `S b` or a constant level of a `P k`.
      induction X using spliceAllNeckTrees_induction with
      | inl r =>
        obtain ⟨a, rfl⟩ | ⟨b, j, rfl⟩ | ⟨k, x, rfl⟩ := hcov r
        exacts [.inl ⟨a, rfl⟩, .inr (.inl ⟨b, j, rfl⟩), .inr (.inr (.inl ⟨k, x, rfl⟩))]
      | neck r x hx =>
        obtain ⟨_, a, rfl⟩ := r
        exact .inr (.inr (.inr (.inl ⟨a, x, hx, rfl⟩)))
      | inr a k => exact .inr (.inr (.inr (.inr ⟨a, k, rfl⟩)))

end SymplecticGeometry.Floer.BubbleLevelTree

end
