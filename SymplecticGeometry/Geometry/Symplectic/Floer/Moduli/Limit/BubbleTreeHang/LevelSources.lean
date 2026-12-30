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
trees enter with their leaves `BubbleLevelTree.HangAndSplice.neckLeaves`.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.IsSplice.levelSources`: where each
  level of the spliced tree of a hang-and-splice datum comes from, as a `LevelSources`.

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
`C.R.spliceAllNeckTrees (C.ιT ∘ n) C.hleaf N` along `C.φ`: every level of `T`, sent to the image of
its image in `C.R`; the trees `S b` and `N a`, by their embeddings in the spliced tree; the trees
`C.P k` of rescaled differences at the levels `k.1`; and the neck trees above the levels
`C.ιT (n a)`, at the parents `m a` of the levels `n a`. The points of a tree at a level `c` of `T`
are points `y b` with `l b = c`, points `z a` with `m a = c`, and centres `p c'` of children `c'`
of `c`. The hypothesis `hdisj` holds by `HangAndSplice.ιP_ne_ιT`. -/
@[expose] noncomputable def IsSplice.levelSources {C : T.HangAndSplice u l y q S V n p z}
    {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁} {W : ∀ a, (N a).ι → OnePoint ℂ → M}
    (K : C.IsSplice N W)
    (hdisj : ∀ k x a, C.ιP k x ≠ C.ιT a) {m : t → T.ι}
    (hm : ∀ a, T.parent (n a) = some (m a)) :
    (C.R.spliceAllNeckTrees (C.ιT ∘ n) C.hleaf N).LevelSources
      (replaceLeavesSphere (spliceNecksSphere C.U fun (r : range (C.ιT ∘ n)) _ _ ↦ C.U r ∞) W)
      T u (wS := Sum.elim (fun _ ↦ 0) fun _ ↦ w₁) (fun | .inl b => S b | .inr a => N a)
      (fun
        | .inl b => (C.ιS b).trans (C.R.spliceAllNeckTreesInlEmbedding (C.ιT ∘ n) C.hleaf N)
        | .inr a => C.R.spliceAllNeckTreesInrEmbedding (C.ιT ∘ n) C.hleaf N a) C.φ
      (fun c ↦ {x | (∃ b, l b = c ∧ x = y b) ∨ (∃ a, m a = c ∧ x = z a) ∨
        ∃ c', T.parent c' = some c ∧ x = p c'}) where
  D := univ
  ιT := ⟨fun c ↦ C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N (C.ιT c.val),
    fun c c' h ↦ Subtype.ext (C.ιT.injective (spliceAllNeckTreesInl_injective _ _ _ _ h))⟩
  sphere_ιT c := K.sphere_inl_ιT c.val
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
    | .inl k => fun x ↦ C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N (C.ιP k x)
    | .inr a => fun x ↦ C.R.spliceAllNeckTreesNeck (C.ιT ∘ n) C.hleaf N ⟨C.ιT (n a), a, rfl⟩
        x.val (C.range_neckLeaves a ▸ x.property)
  m := Sum.elim (fun k ↦ u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) fun a ↦ u (n a) ∞
  isConstLevelsMap := fun
    | .inl k => by
      have hk (x) : C.ιP k x ∉ range (C.ιT ∘ n) := fun ⟨a, ha⟩ ↦ hdisj k x (n a) ha.symm
      refine ⟨fun x x' h ↦ (C.isConstLevelsEmbedding_P k).injective
          (spliceAllNeckTreesInl_injective _ _ _ _ h), fun x hx ↦ ?_, fun x x' hx ↦ ?_,
        fun x ↦ K.sphere_inl_ιP k x⟩
      · rw [dite_eq_left (mem_univ _)]
        dsimp only
        rw [spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem (hk x),
          (C.isConstLevelsEmbedding_P k).parent_eq_of_parent_eq_none x hx]
        rfl
      · dsimp only
        rw [spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem (hk x),
          (C.isConstLevelsEmbedding_P k).parent_eq_of_parent_eq_some x x' hx, Option.map_some]
    | .inr a => by
      refine ⟨fun x x' h ↦ Subtype.ext (eq_of_heq ((spliceAllNeckTreesNeck_inj ..).1 h).2),
        fun x hx ↦ ?_, fun x x' hx ↦
          spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_of_parent_eq_some _ hx,
        fun x ↦ K.sphere_neck a _ _⟩
      rw [dite_eq_left (mem_univ _)]
      obtain ⟨x, hx'⟩ := x
      obtain rfl := ((C.Rn _).parent_eq_none_iff x).1 hx
      dsimp only
      rw [spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_root, C.isHangEmbedding.inl.parent_eq,
        hm a]
      rfl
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

section levelSources

variable {C : T.HangAndSplice u l y q S V n p z} {w₁ : ℝ × ℝ} {N : t → BubbleLevelTree w₁}
  {W : ∀ a, (N a).ι → OnePoint ℂ → M} (K : C.IsSplice N W) (hdisj : ∀ k x a, C.ιP k x ≠ C.ιT a)
  {m : t → T.ι} (hm : ∀ a, T.parent (n a) = some (m a))

theorem IsSplice.levelSources_D : (K.levelSources hdisj hm).D = univ := rfl

@[simp] theorem IsSplice.mem_levelSources_D (c : T.ι) : c ∈ (K.levelSources hdisj hm).D :=
  mem_univ c

@[simp] theorem IsSplice.levelSources_κP :
    (K.levelSources hdisj hm).κP =
      ({k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}} ⊕ t) :=
  rfl

@[simp] theorem IsSplice.levelSources_wP_inl (k) :
    (K.levelSources hdisj hm).wP (.inl k) = k.val.2 :=
  rfl

@[simp] theorem IsSplice.levelSources_wP_inr (a : t) :
    (K.levelSources hdisj hm).wP (.inr a) = C.R.w (C.ιT (n a)) :=
  rfl

@[simp] theorem IsSplice.levelSources_level_inl (k) :
    (K.levelSources hdisj hm).level (.inl k) = k.val.1 :=
  rfl

@[simp] theorem IsSplice.levelSources_level_inr (a : t) :
    (K.levelSources hdisj hm).level (.inr a) = m a :=
  rfl

@[simp] theorem IsSplice.levelSources_P_inl (k) : (K.levelSources hdisj hm).P (.inl k) = C.P k :=
  rfl

@[simp] theorem IsSplice.levelSources_P_inr (a : t) :
    (K.levelSources hdisj hm).P (.inr a) = C.Rn ⟨C.ιT (n a), a, rfl⟩ :=
  rfl

@[simp] theorem IsSplice.levelSources_mP_inl (k) :
    (K.levelSources hdisj hm).mP (.inl k) = {b // l b = k.val.1 ∧ q b = k.val.2} :=
  rfl

@[simp] theorem IsSplice.levelSources_mP_inr (a : t) :
    (K.levelSources hdisj hm).mP (.inr a) = Option {a' // n a' = n a} :=
  rfl

-- `simp↓`: before the arguments of `eP _ x` are simplified. Afterwards `simp` has rewritten `mP`
-- and `P` in the types of the coercion but not in its `FunLike` instance, and the lemma no longer
-- matches.
@[simp↓] theorem IsSplice.levelSources_eP_inl
    (k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}})
    (b : {b // l b = k.val.1 ∧ q b = k.val.2}) :
    (K.levelSources hdisj hm).eP (.inl k) b = C.eP k b :=
  rfl

@[simp↓] theorem IsSplice.levelSources_eP_inr (a : t) (x : Option {a' // n a' = n a}) :
    (K.levelSources hdisj hm).eP (.inr a) x = C.neckLeaves a x :=
  rfl

@[simp] theorem IsSplice.levelSources_zP_inl
    (k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}})
    (b : {b // l b = k.val.1 ∧ q b = k.val.2}) (ν : ℕ) :
    (K.levelSources hdisj hm).zP (.inl k) b ν = y b.val ν :=
  rfl

@[simp] theorem IsSplice.levelSources_zP_inr (a : t) (x : Option {a' // n a' = n a}) (ν : ℕ) :
    (K.levelSources hdisj hm).zP (.inr a) x ν = x.elim (p (n a) ν) (z ·.val ν) :=
  rfl

@[simp] theorem IsSplice.levelSources_cP_inl (k) :
    (K.levelSources hdisj hm).cP (.inl k) = C.cP k :=
  rfl

@[simp] theorem IsSplice.levelSources_cP_inr (a : t) :
    (K.levelSources hdisj hm).cP (.inr a) = C.cn ⟨C.ιT (n a), a, rfl⟩ :=
  rfl

@[simp] theorem IsSplice.levelSources_εP_inl (k) :
    (K.levelSources hdisj hm).εP (.inl k) = C.εP k :=
  rfl

@[simp] theorem IsSplice.levelSources_εP_inr (a : t) :
    (K.levelSources hdisj hm).εP (.inr a) = C.εn ⟨C.ιT (n a), a, rfl⟩ :=
  rfl

@[simp] theorem IsSplice.levelSources_m_inl (k) :
    (K.levelSources hdisj hm).m (.inl k) = u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ) :=
  rfl

@[simp] theorem IsSplice.levelSources_m_inr (a : t) :
    (K.levelSources hdisj hm).m (.inr a) = u (n a) ∞ :=
  rfl

@[simp] theorem IsSplice.levelSources_ιP_inl (k) (x) :
    (K.levelSources hdisj hm).ιP (.inl k) x =
      C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N (C.ιP k x) :=
  rfl

@[simp] theorem IsSplice.levelSources_ιP_inr (a : t) (x) :
    (K.levelSources hdisj hm).ιP (.inr a) x =
      C.R.spliceAllNeckTreesNeck (C.ιT ∘ n) C.hleaf N ⟨C.ιT (n a), a, rfl⟩ x.val
        (C.range_neckLeaves a ▸ x.property) :=
  rfl

/-- The account of the levels of the spliced tree sends a level of `T` to the image of its image
in `C.R`. -/
@[simp] theorem IsSplice.levelSources_ιT (c : (K.levelSources hdisj hm).D) :
    (K.levelSources hdisj hm).ιT c = C.R.spliceAllNeckTreesInl (C.ιT ∘ n) C.hleaf N (C.ιT c) :=
  rfl

end levelSources

end HangAndSplice

end BubbleLevelTree

end SymplecticGeometry.Floer

end
