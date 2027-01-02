/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Necks
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevelSources

/-!
# Where the levels of a tree hung on the levels and in the necks of a tree come from

Let `C : BubbleLevelTree.HangAndSplice` be the datum of trees `S b` hung on the levels of a tree
`T` (`BubbleTreeHang/Necks.lean`), and let trees `N a` be put into its necks, so that
`HangAndSplice.IsSplice` holds. Each level of the spliced tree is then the image of a level of
`T`, of a level of some `S b` or `N a`, or of a constant level of a tree of rescaled differences,
either one at a point of a level of `T` or one in a neck. This file records that account as a
`BubbleLevelTree.LevelSources` (`BubbleTreeLevelSources.lean`), with the level of `T` at which
each tree of rescaled differences sits and the points it is built from.

The account serves both the contraction step
`BubbleLevelTree.exists_isStableAttached_hasSameSpheres_of_isLevelData_isNeckData`
(`BubbleTreeHang/Contract.lean`) and
`BubbleLevelTree.LevelsAndNecksSplice.exists_levelSources` (`SphereBubbleTree/Merge.lean`). Its
hypothesis that no constant level of a tree of rescaled differences hung at a point of a level of
`T` is the image of a level of `T` is `BubbleLevelTree.HangAndSplice.ιP_ne_ιT`, and the neck
trees enter with their leaves `BubbleLevelTree.HangAndSplice.neckLeaves`. Its hypothesis that no
point `q b` is the bubbling point of a child of the level `l b` is the field
`BubbleLevelTree.IsLevelData.w_ne`; with it, a tree hung at a point and a neck tree are never at
one level with one base point.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.IsSplice.levelSources`: where each
  level of the spliced tree of a hang-and-splice datum comes from, as a `LevelSources`.

## Main results

* `BubbleLevelTree.HangAndSplice.IsSplice.exists_eq_inr_of_levelSources_wP_eq`:
  a tree of the account whose base point is the bubbling point of a child of its level is the
  neck tree above that child.
* `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.IsSplice.exists_levelSources_zP_eq`:
  such a tree has the centre of that child among its points, and
  `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.IsSplice.levelSources_zP_eq_or_exists`:
  its points are that centre and the points of the children in the neck above that child.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Function Set
open Complex (equivRealProdCLM)
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*}

namespace HangAndSplice

variable {s t : Type} {T : BubbleLevelTree w₀} {u : T.ι → OnePoint ℂ → M} {l : s → T.ι}
  {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ} {S : s → BubbleLevelTree 0}
  {V : ∀ b, (S b).ι → OnePoint ℂ → M} {n : t → T.ι} {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ}
  [Fintype t]

/-- **Where the levels of the spliced tree come from.** For a hang-and-splice datum `C` and trees
`N a` put into its necks (`IsSplice`), the account (`LevelSources`) of the levels of
`C.splicedTree N` along `C.φ`: every level of `T`, sent to the image of its image in `C.R`; the
trees `S b` and `N a`, by their embeddings in the spliced tree; the trees `C.P k` of rescaled
differences at the levels `k.1`; and the neck trees above the levels `C.ιT (n a)`, at the parents
`m a` of the levels `n a`. The points of a tree at a level `c` of `T` are points `y b` with
`l b = c`, points `z a` with `m a = c`, and centres `p c'` of children `c'` of `c`. The
hypothesis `hdisj` holds by `HangAndSplice.ιP_ne_ιT`, and `hq`, that no point `q b` is the
bubbling point of a child of `l b`, by `IsLevelData.w_ne`. With `hq`, and since distinct children
of a level have distinct bubbling points, two trees at one level of `T` with one base point are
one tree. -/
@[expose] noncomputable def IsSplice.levelSources {C : T.HangAndSplice u l y q S V n p z}
    {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁} {W : ∀ a, (N a).ι → OnePoint ℂ → M}
    (K : C.IsSplice N W)
    (hdisj : ∀ k x a, C.ιP k x ≠ C.ιT a) (hq : ∀ b j, T.parent j = some (l b) → T.w j ≠ q b)
    {m : t → T.ι}
    (hm : ∀ a, T.parent (n a) = some (m a)) :
    (C.splicedTree N).LevelSources (C.splicedSphere W)
      T u (wS := Sum.elim (fun _ ↦ 0) fun _ ↦ w₁) (fun | .inl b => S b | .inr a => N a)
      (fun
        | .inl b => (C.ιS b).trans (C.splicedInlEmbedding N)
        | .inr a => C.splicedInrEmbedding N a) C.φ
      (fun c ↦ {x | (∃ b, l b = c ∧ x = y b) ∨ (∃ a, m a = c ∧ x = z a) ∨
        ∃ c', T.parent c' = some c ∧ x = p c'}) where
  D := univ
  ιT := ⟨fun c ↦ C.splicedInl N (C.ιT c.val),
    fun c c' h ↦ Subtype.ext (C.ιT.injective (spliceAllNeckTreesInl_injective _ _ _ _ h))⟩
  sphere_ιT c := C.splicedSphere_splicedInl_ιT W c.val
  κP := {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}} ⊕ t
  wP := Sum.elim (fun k ↦ k.val.2) fun a ↦ C.R.w (C.ιT (n a))
  P := fun | .inl k => C.P k | .inr a => C.Rn ⟨C.ιT (n a), a, rfl⟩
  level := Sum.elim (fun k ↦ k.val.1) m
  mP := Sum.elim (fun k ↦ {b // l b = k.val.1 ∧ q b = k.val.2}) fun a ↦ Option {a' // n a' = n a}
  eP := fun | .inl k => C.eP k | .inr a => C.neckLeaves a
  zP := fun
    | .inl _ => fun b ν ↦ y b.val ν
    | .inr a => fun x ν ↦ x.elim (p (n a) ν) (z ·.val ν)
  zP_mem := by
    rintro (k | a) i
    · exact Or.inl ⟨i.val, i.property.1, rfl⟩
    · rcases i with _ | ⟨a', ha'⟩
      · exact Or.inr (Or.inr ⟨n a, hm a, rfl⟩)
      · exact Or.inr (Or.inl ⟨a', Option.some_injective _
          ((hm a').symm.trans ((congrArg T.parent ha').trans (hm a))), rfl⟩)
  cP := fun | .inl k => C.cP k | .inr a => C.cn ⟨C.ιT (n a), a, rfl⟩
  εP := fun | .inl k => C.εP k | .inr a => C.εn ⟨C.ιT (n a), a, rfl⟩
  isRescalingTree := fun
    | .inl k => C.isRescalingTree_P k
    | .inr a => by
      -- The neck tree is built at `T.w (n a)`, which `C.ιT` keeps as a bubbling point.
      dsimp only [Sum.elim_inr]
      convert C.isRescalingTree_neckLeaves a using 1
      exact C.isHangEmbedding.inl.w_eq (n a)
  ιP := fun
    | .inl k => fun x ↦ C.splicedInl N (C.ιP k x)
    | .inr a => fun x ↦ C.splicedNeck N ⟨C.ιT (n a), a, rfl⟩
        x.val (C.range_neckLeaves a ▸ x.property)
  m := Sum.elim (fun k ↦ u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) fun a ↦ u (n a) ∞
  ρP := fun
    | .inl k => fun (b : {b // l b = k.val.1 ∧ q b = k.val.2}) ↦
        C.splicedInl N (C.ιS b (S b).root)
    | .inr a => fun (x : Option {a' // n a' = n a}) ↦
        x.elim (C.splicedInl N (C.ιT (n a))) fun a' ↦ C.splicedInr N a'.val (N a'.val).root
  isPlacedConstLevelsMap := fun
    | .inl k => by
      rw [dite_eq_left (mem_univ _)]
      exact C.isPlacedConstLevelsMap_splicedInl_ιP N W k (hdisj k)
    | .inr a => by
      rw [dite_eq_left (mem_univ _)]
      exact C.isPlacedConstLevelsMap_splicedNeck N W a (hm a)
  w_eq := fun
    | .inl k, x, _ => (spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_notMem
        fun ⟨a, ha⟩ ↦ hdisj k x (n a) ha.symm).trans ((C.isConstLevelsEmbedding_P k).w_eq x)
    | .inr _, _, _ => spliceAllNeckTrees_w_spliceAllNeckTreesNeck ..
  exists_eq X := by
    obtain ⟨c, h⟩ | ⟨b, j, h⟩ | ⟨k, x, h⟩ | ⟨a, x, hx, h⟩ | ⟨a, j, h⟩ := K.exists_eq X
    · exact .inl ⟨⟨c, trivial⟩, h⟩
    · exact .inr (.inl ⟨.inl b, j, (spliceAllNeckTreesInlEmbedding_apply ..).trans h⟩)
    · exact .inr (.inr ⟨.inl k, x, h⟩)
    · exact .inr (.inr ⟨.inr a, ⟨x, C.range_neckLeaves a ▸ hx⟩, h⟩)
    · exact .inr (.inl ⟨.inr a, j, (spliceAllNeckTreesInrEmbedding_apply ..).trans h⟩)
  range_ιP_eq := by
    have hT (a) : C.R.w (C.ιT (n a)) = T.w (n a) := C.isHangEmbedding.inl.w_eq (n a)
    -- A point where several `S b` hang is not the bubbling point of a child of its level.
    have hsep (k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}}) (a : t)
        (h : k.val.1 = m a) (h' : k.val.2 = C.R.w (C.ιT (n a))) : False := by
      obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.1 (Nat.zero_lt_of_lt k.property)).1
      exact hq b (n a) (by rw [hm, hb.1, h]) (by rw [← hT, ← h', hb.2])
    -- The constant levels of the neck tree above `C.ιT (n a)` depend only on that level.
    have hneck (a : t) :
        range (fun x : {x // x ∉ range (C.neckLeaves a)} ↦ C.splicedNeck N ⟨C.ιT (n a), a, rfl⟩
          x.val (C.range_neckLeaves a ▸ x.property)) =
        {X | ∃ x hx, C.splicedNeck N ⟨C.ιT (n a), a, rfl⟩ x hx = X} := by
      ext X
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, _, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, C.range_neckLeaves a ▸ hx⟩, rfl⟩
    rintro (k | a) (k' | a') h h'
    · obtain rfl : k = k' := Subtype.ext (Prod.ext h h')
      rfl
    · exact (hsep k a' h h').elim
    · exact (hsep k' a h.symm h'.symm).elim
    · -- Distinct children of `m a` have distinct bubbling points.
      have hn : n a = n a' := T.injOn_w (m a) (hm a) ((hm a').trans (congrArg some h.symm))
        ((hT a).symm.trans (h'.trans (hT a')))
      have hr : (⟨C.ιT (n a), a, rfl⟩ : range (C.ιT ∘ n)) = ⟨C.ιT (n a'), a', rfl⟩ :=
        Subtype.ext (congrArg C.ιT hn)
      refine (hneck a).trans (Eq.trans ?_ (hneck a').symm)
      rw [hr]

section levelSources

variable {C : T.HangAndSplice u l y q S V n p z} {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁}
  {W : ∀ a, (N a).ι → OnePoint ℂ → M} (K : C.IsSplice N W) (hdisj : ∀ k x a, C.ιP k x ≠ C.ιT a)
  (hq : ∀ b j, T.parent j = some (l b) → T.w j ≠ q b)
  {m : t → T.ι} (hm : ∀ a, T.parent (n a) = some (m a))

theorem IsSplice.levelSources_D : (K.levelSources hdisj hq hm).D = univ := rfl

@[simp] theorem IsSplice.mem_levelSources_D (c : T.ι) : c ∈ (K.levelSources hdisj hq hm).D :=
  mem_univ c

@[simp] theorem IsSplice.levelSources_κP :
    (K.levelSources hdisj hq hm).κP =
      ({k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}} ⊕ t) :=
  rfl

@[simp] theorem IsSplice.levelSources_wP_inl (k) :
    (K.levelSources hdisj hq hm).wP (.inl k) = k.val.2 :=
  rfl

@[simp] theorem IsSplice.levelSources_wP_inr (a : t) :
    (K.levelSources hdisj hq hm).wP (.inr a) = C.R.w (C.ιT (n a)) :=
  rfl

@[simp] theorem IsSplice.levelSources_level_inl (k) :
    (K.levelSources hdisj hq hm).level (.inl k) = k.val.1 :=
  rfl

@[simp] theorem IsSplice.levelSources_level_inr (a : t) :
    (K.levelSources hdisj hq hm).level (.inr a) = m a :=
  rfl

@[simp] theorem IsSplice.levelSources_P_inl (k) : (K.levelSources hdisj hq hm).P (.inl k) = C.P k :=
  rfl

@[simp] theorem IsSplice.levelSources_P_inr (a : t) :
    (K.levelSources hdisj hq hm).P (.inr a) = C.Rn ⟨C.ιT (n a), a, rfl⟩ :=
  rfl

@[simp] theorem IsSplice.levelSources_mP_inl (k) :
    (K.levelSources hdisj hq hm).mP (.inl k) = {b // l b = k.val.1 ∧ q b = k.val.2} :=
  rfl

@[simp] theorem IsSplice.levelSources_mP_inr (a : t) :
    (K.levelSources hdisj hq hm).mP (.inr a) = Option {a' // n a' = n a} :=
  rfl

-- `simp↓`: before the arguments of `eP _ x` are simplified. Afterwards `simp` has rewritten `mP`
-- and `P` in the types of the coercion but not in its `FunLike` instance, and the lemma no longer
-- matches.
@[simp↓] theorem IsSplice.levelSources_eP_inl
    (k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}})
    (b : {b // l b = k.val.1 ∧ q b = k.val.2}) :
    (K.levelSources hdisj hq hm).eP (.inl k) b = C.eP k b :=
  rfl

@[simp↓] theorem IsSplice.levelSources_eP_inr (a : t) (x : Option {a' // n a' = n a}) :
    (K.levelSources hdisj hq hm).eP (.inr a) x = C.neckLeaves a x :=
  rfl

@[simp] theorem IsSplice.levelSources_zP_inl
    (k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}})
    (b : {b // l b = k.val.1 ∧ q b = k.val.2}) (ν : ℕ) :
    (K.levelSources hdisj hq hm).zP (.inl k) b ν = y b.val ν :=
  rfl

@[simp] theorem IsSplice.levelSources_zP_inr (a : t) (x : Option {a' // n a' = n a}) (ν : ℕ) :
    (K.levelSources hdisj hq hm).zP (.inr a) x ν = x.elim (p (n a) ν) (z ·.val ν) :=
  rfl

@[simp] theorem IsSplice.levelSources_cP_inl (k) :
    (K.levelSources hdisj hq hm).cP (.inl k) = C.cP k :=
  rfl

@[simp] theorem IsSplice.levelSources_cP_inr (a : t) :
    (K.levelSources hdisj hq hm).cP (.inr a) = C.cn ⟨C.ιT (n a), a, rfl⟩ :=
  rfl

@[simp] theorem IsSplice.levelSources_εP_inl (k) :
    (K.levelSources hdisj hq hm).εP (.inl k) = C.εP k :=
  rfl

@[simp] theorem IsSplice.levelSources_εP_inr (a : t) :
    (K.levelSources hdisj hq hm).εP (.inr a) = C.εn ⟨C.ιT (n a), a, rfl⟩ :=
  rfl

@[simp] theorem IsSplice.levelSources_m_inl (k) :
    (K.levelSources hdisj hq hm).m (.inl k) = u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ) :=
  rfl

@[simp] theorem IsSplice.levelSources_m_inr (a : t) :
    (K.levelSources hdisj hq hm).m (.inr a) = u (n a) ∞ :=
  rfl

@[simp] theorem IsSplice.levelSources_ρP_inl
    (k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}})
    (b : {b // l b = k.val.1 ∧ q b = k.val.2}) :
    (K.levelSources hdisj hq hm).ρP (.inl k) b = C.splicedInl N (C.ιS b (S b).root) :=
  rfl

@[simp] theorem IsSplice.levelSources_ρP_inr (a : t) (x : Option {a' // n a' = n a}) :
    (K.levelSources hdisj hq hm).ρP (.inr a) x =
      x.elim (C.splicedInl N (C.ιT (n a))) fun a' ↦ C.splicedInr N a'.val (N a'.val).root :=
  rfl

@[simp] theorem IsSplice.levelSources_ιP_inl (k) (x) :
    (K.levelSources hdisj hq hm).ιP (.inl k) x = C.splicedInl N (C.ιP k x) :=
  rfl

@[simp] theorem IsSplice.levelSources_ιP_inr (a : t) (x) :
    (K.levelSources hdisj hq hm).ιP (.inr a) x =
      C.splicedNeck N ⟨C.ιT (n a), a, rfl⟩ x.val
        (C.range_neckLeaves a ▸ x.property) :=
  rfl

/-- The account of the levels of the spliced tree sends a level of `T` to the image of its image
in `C.R`. -/
@[simp] theorem IsSplice.levelSources_ιT (c : (K.levelSources hdisj hq hm).D) :
    (K.levelSources hdisj hq hm).ιT c = C.splicedInl N (C.ιT c) :=
  rfl

/-- **A tree at the bubbling point of a child is the neck tree above it.** If a tree `P k` of
rescaled differences of the account sits at a level of `T` with the bubbling point `T.w c₁` of a
child `c₁` of that level as its base point, then it is the neck tree `.inr a` of a child `a` of
the neck above `c₁`. By `hq`, such a tree is not hung at a point `q b`, and distinct children of a
level have distinct bubbling points. -/
theorem IsSplice.exists_eq_inr_of_levelSources_wP_eq (k : (K.levelSources hdisj hq hm).κP)
    (c₁ : T.ι) (hc₁ : T.parent c₁ = some ((K.levelSources hdisj hq hm).level k))
    (hw : (K.levelSources hdisj hq hm).wP k = T.w c₁) : ∃ a, k = .inr a ∧ n a = c₁ := by
  rcases k with k | a
  · -- A point where several `S b` hang is not the bubbling point of a child of its level.
    rw [levelSources_level_inl] at hc₁
    rw [levelSources_wP_inl] at hw
    obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.1 (Nat.zero_lt_of_lt k.property)).1
    exact (hq b c₁ (hc₁.trans (congrArg some hb.1.symm)) (hw.symm.trans hb.2.symm)).elim
  · -- Distinct children of `m a` have distinct bubbling points, so `c₁` is `n a`.
    rw [levelSources_level_inr] at hc₁
    rw [levelSources_wP_inr] at hw
    exact ⟨a, rfl, T.injOn_w (m a) (hm a) hc₁ ((C.isHangEmbedding.inl.w_eq (n a)).symm.trans hw)⟩

/-- **A tree at the bubbling point of a child holds the child's centre.** If a tree `P k` of
rescaled differences of the account sits at a level of `T` with the bubbling point `T.w c₁` of a
child `c₁` of that level as its base point, then the centres `p c₁` of `c₁` are among its points.
Such a tree is the neck tree above `c₁` (`exists_eq_inr_of_levelSources_wP_eq`), and the centre
is the point of its leaf `none`. -/
theorem IsSplice.exists_levelSources_zP_eq (k : (K.levelSources hdisj hq hm).κP) (c₁ : T.ι)
    (hc₁ : T.parent c₁ = some ((K.levelSources hdisj hq hm).level k))
    (hw : (K.levelSources hdisj hq hm).wP k = T.w c₁) :
    ∃ i, (K.levelSources hdisj hq hm).zP k i = p c₁ := by
  obtain ⟨a, rfl, rfl⟩ := K.exists_eq_inr_of_levelSources_wP_eq hdisj hq hm k c₁ hc₁ hw
  exact ⟨none, funext (K.levelSources_zP_inr hdisj hq hm a none)⟩

/-- **The points of a tree at the bubbling point of a child.** If a tree `P k` of rescaled
differences of the account sits at a level of `T` with the bubbling point `T.w c₁` of a child `c₁`
of that level as its base point, then each of its points is the centre `p c₁` of `c₁`, or the
point `z a` of a child `a` of the neck above `c₁`. -/
theorem IsSplice.levelSources_zP_eq_or_exists (k : (K.levelSources hdisj hq hm).κP) (c₁ : T.ι)
    (hc₁ : T.parent c₁ = some ((K.levelSources hdisj hq hm).level k))
    (hw : (K.levelSources hdisj hq hm).wP k = T.w c₁) (i : (K.levelSources hdisj hq hm).mP k) :
    (K.levelSources hdisj hq hm).zP k i = p c₁ ∨
      ∃ a, n a = c₁ ∧ (K.levelSources hdisj hq hm).zP k i = z a := by
  obtain ⟨a, rfl, rfl⟩ := K.exists_eq_inr_of_levelSources_wP_eq hdisj hq hm k c₁ hc₁ hw
  obtain _ | ⟨a', ha'⟩ := i
  · exact .inl (funext (K.levelSources_zP_inr hdisj hq hm a none))
  · exact .inr ⟨a', ha', funext (K.levelSources_zP_inr hdisj hq hm a (some ⟨a', ha'⟩))⟩

end levelSources

end HangAndSplice

end BubbleLevelTree

end SymplecticGeometry.Floer

end
