/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeContraction

/-!
# Splicing a rooted tree of bubble levels into an edge of another, or above its root

Given a rooted tree of bubble levels `T : BubbleLevelTree w₀`, a level `j` of `T`, a tree
`R : BubbleLevelTree (T.w j)` pinned at the bubbling point of `j`, and a leaf `l` of `R`, the
spliced tree `SymplecticGeometry.Floer.BubbleLevelTree.splice` cuts the edge between `j` and its
parent `i` and puts `R` there. Its levels are those of `T` and those of `R` other than `l`. When
`l` is not the root of `R`, the root of `R` becomes a child of `i`, found at `T.w j`; the level
`j` takes the place of `l`, with the parent and the bubbling point that `l` has in `R`; every
other level keeps its parent and its bubbling point. When moreover `j` is the root of `T`, so
that `R` is pinned at `w₀`, the root of `R` becomes the root of the spliced tree, and the root of
`T` hangs where `l` was: this puts `R` above the root of `T`. When `l` is the root of `R`, for
any `j`, the leaf `l` is the only level of `R`, and the spliced tree is `T` again: every level,
`j` included, keeps its parent and its bubbling point.
This is how constant levels are put into a neck of a tree of spheres, in the proof of
Theorem 5.3.1 of McDuff and Salamon.

Grafting (`SymplecticGeometry.Floer.BubbleLevelTree.graft`) only adds children to a level, so it
cannot cut an edge of `T`. The spliced tree is built in two steps instead, both cases at once:

* `SymplecticGeometry.Floer.BubbleLevelTree.insertAt` has as levels those of `T` and of `R`; the
  root of `R` takes the parent of `j` in `T` (none when `j` is the root), and `j` becomes the
  only child of the leaf `l`. Its relation "is a child of" is well founded since it maps into
  the lexicographic product of that of `T`, read through the map sending the levels of `R` to
  `j`, and of that of `R`.
* `SymplecticGeometry.Floer.BubbleLevelTree.splice` takes `l` out of it with
  `SymplecticGeometry.Floer.BubbleLevelTree.erase`: its only child `j` takes its parent and its
  bubbling point.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.insertParent`,
  `SymplecticGeometry.Floer.BubbleLevelTree.insertRoot`: the parent map and the root of
  `insertAt`.
* `SymplecticGeometry.Floer.BubbleLevelTree.insertAt`: `R` put into the edge above `j`, with `j`
  hanging from `l`.
* `SymplecticGeometry.Floer.BubbleLevelTree.splice`: the same tree with `l` taken out.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceEquiv`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceInl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceInr`: its levels, as those of `T` and those of
  `R` other than `l`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceSphere`: the maps on the spheres of its levels
  given by maps `u` on those of `T` and `v` on those of `R`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_spliceInl_self`,
  `SymplecticGeometry.Floer.BubbleLevelTree.splice_w_spliceInl_self`,
  `SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_spliceInr_root`: `j` has the parent and
  the bubbling point of `l`, and the root of `R` has the parent of `j`; the other parents and
  bubbling points are kept (`splice_parent_spliceInl_of_ne`,
  `splice_parent_spliceInr_of_parent_eq_some`, `splice_w_spliceInl_of_ne`, `splice_w_spliceInr`).
  When `l` is the root of `R`, the level `j` keeps its parent in `T`
  (`splice_parent_spliceInl_self_of_eq_root`).
* `SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_eq_some_spliceInl_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_eq_some_spliceInr_iff`: the children of
  each level of the spliced tree, in terms of the parent maps of `T` and `R`.
* `SymplecticGeometry.Floer.BubbleLevelTree.splice_root`: the root is that of `R` when `j` is
  the root of `T` and `l` is not the root of `R`, and that of `T` otherwise; when `j` and `l`
  are both roots, `R` has the single level `l` and the root is `j`. The three cases are
  `splice_root_of_eq`, `splice_root_of_ne` and `splice_root_of_eq_of_eq`, which `simp` uses.
* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_spliceSphere`,
  `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_spliceSphere_const`: the spheres of the
  spliced tree are attached when those of `T` and `R` are and they agree at the two new nodes; in
  particular when the spheres of `R` are all constant at the value of the sphere of `j` at `∞`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceSphere_splice_root_of_eq`: when `j` is the root
  of `T`, the sphere of the new root is that of the root of `R`.
* `SymplecticGeometry.Floer.BubbleLevelTree.sum_spliceSphere`: a sum over the spheres of the
  spliced tree is the sum over those of `T` plus the sum over those of `R` other than `l`.
* `SymplecticGeometry.Floer.BubbleLevelTree.natCard_parent_eq_some_le_natCard_splice_inl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.natCard_parent_eq_some_le_natCard_splice_inr`,
  `SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_splice_of_spliceSphere_eq`: no level
  has fewer children than in `T` or in `R`, so a level with a constant sphere has at least two
  children when this holds on `T` and on `R`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Set
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} (T : BubbleLevelTree w₀) (j : T.ι) (R : BubbleLevelTree (T.w j)) (l : R.ι)

open Classical in
/-- **The parent map of `insertAt`**, on the levels of `T` and of `R`: the level `j` has the
parent `l`, the root of `R` has the parent of `j` in `T`, and every other level keeps its parent in
`T` or in `R`. -/
def insertParent : T.ι ⊕ R.ι → Option (T.ι ⊕ R.ι)
  | .inl a => if a = j then some (.inr l) else (T.parent a).map .inl
  | .inr r => (R.parent r).elim ((T.parent j).map .inl) fun r' ↦ some (.inr r')

/-- **The root of `insertAt`**: the root of `T` when `j` has a parent, and the root of `R` when
`j` is the root of `T`. -/
def insertRoot : T.ι ⊕ R.ι :=
  (T.parent j).elim (.inr R.root) fun _ ↦ .inl T.root

variable {T j R l}

/-- Under `insertParent`, the level `j` has the parent `l`. -/
@[simp]
theorem insertParent_inl_self : insertParent T j R l (.inl j) = some (.inr l) := by
  simp [insertParent]

/-- Under `insertParent`, a level of `T` other than `j` keeps its parent. -/
theorem insertParent_inl_of_ne {a : T.ι} (h : a ≠ j) :
    insertParent T j R l (.inl a) = (T.parent a).map .inl := by
  simp [insertParent, h]

/-- Under `insertParent`, the root of `R` has the parent of `j` in `T`. -/
@[simp]
theorem insertParent_inr_root : insertParent T j R l (.inr R.root) = (T.parent j).map .inl := by
  simp [insertParent]

/-- Under `insertParent`, a level of `R` with a parent in `R` keeps it. -/
theorem insertParent_inr_of_parent_eq_some {r r' : R.ι} (h : R.parent r = some r') :
    insertParent T j R l (.inr r) = some (.inr r') := by
  simp [insertParent, h]

/-- **The children of a level `a` of `T`** under `insertParent` are its children in `T` other
than `j`, and the root of `R` when `a` is the parent of `j`. -/
theorem insertParent_eq_some_inl_iff {x : T.ι ⊕ R.ι} {a : T.ι} :
    insertParent T j R l x = some (.inl a) ↔
      (∃ b, x = .inl b ∧ b ≠ j ∧ T.parent b = some a) ∨
        (x = .inr R.root ∧ T.parent j = some a) := by
  rcases x with b | r
  · by_cases hb : b = j
    · subst hb
      simp
    · simp [insertParent_inl_of_ne hb, hb]
  · cases hr : R.parent r with
    | none =>
      obtain rfl := (R.parent_eq_none_iff r).1 hr
      simp
    | some r' =>
      have : r ≠ R.root := by rintro rfl; simp at hr
      simp [insertParent_inr_of_parent_eq_some hr, this]

/-- **The children of a level `r'` of `R`** under `insertParent` are its children in `R`, and
`j` when `r'` is `l`. -/
theorem insertParent_eq_some_inr_iff {x : T.ι ⊕ R.ι} {r' : R.ι} :
    insertParent T j R l x = some (.inr r') ↔
      (∃ r, x = .inr r ∧ R.parent r = some r') ∨ (x = .inl j ∧ r' = l) := by
  rcases x with b | r
  · by_cases hb : b = j
    · subst hb
      simp [eq_comm]
    · simp [insertParent_inl_of_ne hb, hb]
  · cases hr : R.parent r with
    | none =>
      obtain rfl := (R.parent_eq_none_iff r).1 hr
      simp
    | some r'' => simp [insertParent_inr_of_parent_eq_some hr, hr]

/-- When `l` is a leaf of `R`, its only child under `insertParent` is `j`. -/
@[simp]
theorem insertParent_eq_some_inr_iff_eq_inl (hleaf : ∀ r, R.parent r ≠ some l)
    {x : T.ι ⊕ R.ι} : insertParent T j R l x = some (.inr l) ↔ x = .inl j := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact insertParent_inl_self⟩
  rcases insertParent_eq_some_inr_iff.1 h with ⟨r, -, hr⟩ | ⟨rfl, -⟩
  · exact absurd hr (hleaf r)
  · rfl

/-- The root of `insertAt` is the root of `T` when `j` is not the root of `T`. -/
theorem insertRoot_of_ne (h : j ≠ T.root) : insertRoot T j R = .inl T.root := by
  obtain ⟨i, hi⟩ := T.exists_parent_eq_some h
  rw [insertRoot, hi, Option.elim_some]

/-- The root of `insertAt` is the root of `R` when `j` is the root of `T`. -/
theorem insertRoot_of_eq (h : j = T.root) : insertRoot T j R = .inr R.root := by
  rw [insertRoot, (T.parent_eq_none_iff j).2 h, Option.elim_none]

/-- The relation on `Option R.ι` under which `none` lies below every `some r`, and `some r` below
`some r'` when `r` is a child of `r'` in `R`, is well founded. It is the second factor of the
lexicographic order that shows `insertParent` well founded. -/
private theorem wellFounded_optionBelow :
    WellFounded fun (x y : Option R.ι) ↦
      ∃ r', y = some r' ∧ (x = none ∨ ∃ r, x = some r ∧ R.parent r = some r') := by
  have hnone : Acc (fun (x y : Option R.ι) ↦
      ∃ r', y = some r' ∧ (x = none ∨ ∃ r, x = some r ∧ R.parent r = some r')) none :=
    ⟨_, fun _ ⟨_, h, _⟩ ↦ absurd h (Option.some_ne_none _).symm⟩
  refine ⟨fun y ↦ ?_⟩
  rcases y with _ | r'
  · exact hnone
  · induction r' using R.wellFounded_parent.induction with
    | _ r' ih =>
      refine ⟨_, fun x ⟨r'', h, hx⟩ ↦ ?_⟩
      obtain rfl := Option.some_injective _ h
      rcases hx with rfl | ⟨r, rfl, hr⟩
      · exact hnone
      · exact ih r hr

/-- **The relation "is a child of" given by `insertParent` is well founded.** A child of a level
under `insertParent` either lies below it in `T`, once the levels of `R` are read as `j`, or reads
as the same level of `T` and lies below it in `R`, `j` being read below every level of `R`. -/
theorem wellFounded_insertParent :
    WellFounded fun x y ↦ insertParent T j R l x = some y := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (fun a b ↦ T.parent a = some b)
      fun (x y : Option R.ι) ↦
        ∃ r', y = some r' ∧ (x = none ∨ ∃ r, x = some r ∧ R.parent r = some r'))
      fun x ↦ (Sum.elim id (fun _ ↦ j) x, Sum.elim (fun _ ↦ none) some x)) ?_
    (InvImage.wf _ (T.wellFounded_parent.prod_lex wellFounded_optionBelow))
  intro x y h
  rcases y with a | r'
  · rcases insertParent_eq_some_inl_iff.1 h with ⟨b, rfl, -, hb⟩ | ⟨rfl, hj⟩
    · exact Prod.Lex.left _ _ hb
    · exact Prod.Lex.left _ _ hj
  · rcases insertParent_eq_some_inr_iff.1 h with ⟨r, rfl, hr⟩ | ⟨rfl, rfl⟩
    · exact Prod.Lex.right _ ⟨r', rfl, .inr ⟨r, rfl, hr⟩⟩
    · exact Prod.Lex.right _ ⟨_, rfl, .inl rfl⟩

variable (T j R l)

/-- **The tree `R` put into the edge above the level `j` of `T`, with `j` hanging from the leaf
`l` of `R`.** Its levels are those of `T` and of `R`; the root of `R`, pinned at `T.w j`, takes the
parent of `j` in `T` and becomes the root when `j` is the root of `T`; `j` becomes the only child
of `l`; every other level keeps its parent and its bubbling point. The bubbling point of `j` is
kept too, which is harmless since it is the only child of `l`: `splice` takes `l` out, and `j`
then takes the bubbling point of `l`.

It is reducible, so that its levels are seen to be the sum `T.ι ⊕ R.ι`. -/
abbrev insertAt (hleaf : ∀ r, R.parent r ≠ some l) : BubbleLevelTree w₀ where
  ι := T.ι ⊕ R.ι
  root := insertRoot T j R
  parent := insertParent T j R l
  parent_eq_none_iff x := by
    by_cases hj : j = T.root
    · rw [insertRoot_of_eq hj]
      rcases x with a | r
      · by_cases ha : a = j
        · subst ha
          simp
        · simp [insertParent_inl_of_ne ha, hj ▸ ha]
      · cases hr : R.parent r with
        | none =>
          obtain rfl := (R.parent_eq_none_iff r).1 hr
          simp [hj]
        | some r' =>
          have : r ≠ R.root := by rintro rfl; simp at hr
          simp [insertParent_inr_of_parent_eq_some hr, this]
    · rw [insertRoot_of_ne hj]
      rcases x with a | r
      · by_cases ha : a = j
        · subst ha
          simp [hj]
        · simp [insertParent_inl_of_ne ha]
      · cases hr : R.parent r with
        | none =>
          obtain rfl := (R.parent_eq_none_iff r).1 hr
          simp [hj]
        | some r' => simp [insertParent_inr_of_parent_eq_some hr]
  wellFounded_parent := wellFounded_insertParent
  w := Sum.elim T.w R.w
  w_root := by
    by_cases hj : j = T.root
    · rw [insertRoot_of_eq hj, Sum.elim_inr, R.w_root, hj, T.w_root]
    · rw [insertRoot_of_ne hj, Sum.elim_inl, T.w_root]
  injOn_w y := by
    rintro x hx x' hx' h
    simp only [mem_ofPred_eq] at hx hx'
    rcases y with a | r'
    · rcases insertParent_eq_some_inl_iff.1 hx with ⟨b, rfl, hb, hba⟩ | ⟨rfl, hj⟩ <;>
        rcases insertParent_eq_some_inl_iff.1 hx' with ⟨b', rfl, hb', hba'⟩ | ⟨rfl, hj'⟩
      · rw [T.injOn_w a hba hba' h]
      · rw [Sum.elim_inl, Sum.elim_inr, w_root] at h
        exact absurd (T.injOn_w a hba hj' h) hb
      · rw [Sum.elim_inl, Sum.elim_inr, w_root] at h
        exact absurd (T.injOn_w a hba' hj h.symm) hb'
      · rfl
    · rcases insertParent_eq_some_inr_iff.1 hx with ⟨r, rfl, hr⟩ | ⟨rfl, rfl⟩ <;>
        rcases insertParent_eq_some_inr_iff.1 hx' with ⟨r₂, rfl, hr₂⟩ | ⟨rfl, hr'⟩
      · rw [R.injOn_w r' hr hr₂ h]
      · exact absurd (hr' ▸ hr) (hleaf r)
      · exact absurd hr₂ (hleaf r₂)
      · rfl

variable (hleaf : ∀ r, R.parent r ≠ some l)

/-- The root of `insertAt` is `insertRoot`. -/
theorem insertAt_root : (T.insertAt j R l hleaf).root = insertRoot T j R :=
  rfl

/-- The parent map of `insertAt` is `insertParent`. -/
theorem insertAt_parent : (T.insertAt j R l hleaf).parent = insertParent T j R l :=
  rfl

/-- **The tree `R` spliced into the edge above the level `j` of `T`, at the leaf `l` of `R`.**
Its levels are those of `T` and those of `R` other than `l`. When `l` is not the root of `R`, the
root of `R`, pinned at `T.w j`, becomes a child of the parent of `j`, found at `T.w j`, or the
root when `j` is the root of `T` (so that `R` is pinned at `w₀`); the level `j` takes the place
of `l`, with the parent and the bubbling point of `l` in `R`; every other level keeps its parent
and its bubbling point. When `l` is the root of `R`, for any `j`, the leaf `l` is the only level
of `R`, and the spliced tree is `T` again: every level, `j` included, keeps its parent and its
bubbling point.

It is `insertAt` with the level `l`, whose only child is `j`, taken out by `erase`. It is a plain
definition, so that `simp` does not unfold it: its levels are matched with the levels of
`T.ι ⊕ R.ι` other than `l` by `spliceEquiv`, and those of `T` and of `R` are seen in it through
`spliceInl` and `spliceInr`. -/
def splice : BubbleLevelTree w₀ :=
  (T.insertAt j R l hleaf).erase (.inr l)
    (fun _ _ hb hb' ↦ ((insertParent_eq_some_inr_iff_eq_inl hleaf).1 hb).trans
      ((insertParent_eq_some_inr_iff_eq_inl hleaf).1 hb').symm)
    fun _ ↦ ⟨.inl j, insertParent_inl_self⟩

/-- **The levels of the spliced tree** are the levels of `T` and those of `R` other than `l`. -/
def spliceEquiv : {x : T.ι ⊕ R.ι // x ≠ .inr l} ≃ (T.splice j R l hleaf).ι :=
  (eraseEquiv (T := T.insertAt j R l hleaf) (a := .inr l)).symm

/-- A level of `T`, as a level of the spliced tree. -/
def spliceInl (a : T.ι) : (T.splice j R l hleaf).ι :=
  T.spliceEquiv j R l hleaf ⟨.inl a, Sum.inl_ne_inr⟩

/-- A level of `R` other than `l`, as a level of the spliced tree. -/
def spliceInr (r : {r : R.ι // r ≠ l}) : (T.splice j R l hleaf).ι :=
  T.spliceEquiv j R l hleaf ⟨.inr r, fun h ↦ r.property (Sum.inr_injective h)⟩

/-- `spliceEquiv` is the inverse of `eraseEquiv` for the tree that `erase` takes out of
`insertAt`. Its statement unfolds `splice`, so it is private: the lemmas below that state the
fields of the spliced tree through `spliceEquiv` are the only ones that use it. -/
private theorem spliceEquiv_apply (x : {x : T.ι ⊕ R.ι // x ≠ .inr l}) :
    T.spliceEquiv j R l hleaf x = (eraseEquiv (T := T.insertAt j R l hleaf) (a := .inr l)).symm x :=
  (rfl)

/-- The inverse of `spliceEquiv` is `eraseEquiv`; private for the same reason as
`spliceEquiv_apply`. -/
private theorem spliceEquiv_symm_apply (x : (T.splice j R l hleaf).ι) :
    (T.spliceEquiv j R l hleaf).symm x = eraseEquiv (T := T.insertAt j R l hleaf) (a := .inr l) x :=
  (rfl)

@[simp]
theorem spliceEquiv_inl (a : T.ι) (h : (.inl a : T.ι ⊕ R.ι) ≠ .inr l) :
    T.spliceEquiv j R l hleaf ⟨.inl a, h⟩ = T.spliceInl j R l hleaf a :=
  (rfl)

@[simp]
theorem spliceEquiv_inr (r : R.ι) (h : (.inr r : T.ι ⊕ R.ι) ≠ .inr l) :
    T.spliceEquiv j R l hleaf ⟨.inr r, h⟩ =
      T.spliceInr j R l hleaf ⟨r, fun e ↦ h (congrArg Sum.inr e)⟩ :=
  (rfl)

@[simp]
theorem spliceEquiv_symm_spliceInl (a : T.ι) :
    (T.spliceEquiv j R l hleaf).symm (T.spliceInl j R l hleaf a) = ⟨.inl a, Sum.inl_ne_inr⟩ :=
  Equiv.symm_apply_apply _ _

@[simp]
theorem spliceEquiv_symm_spliceInr (r : {r : R.ι // r ≠ l}) :
    (T.spliceEquiv j R l hleaf).symm (T.spliceInr j R l hleaf r) =
      ⟨.inr r, fun h ↦ r.property (Sum.inr_injective h)⟩ :=
  Equiv.symm_apply_apply _ _

theorem spliceInl_injective : Function.Injective (T.spliceInl j R l hleaf) :=
  fun _ _ h ↦ Sum.inl_injective (congrArg Subtype.val ((T.spliceEquiv j R l hleaf).injective h))

theorem spliceInr_injective : Function.Injective (T.spliceInr j R l hleaf) :=
  fun _ _ h ↦ Subtype.ext <|
    Sum.inr_injective (congrArg Subtype.val ((T.spliceEquiv j R l hleaf).injective h))

@[simp]
theorem spliceInl_inj {a b : T.ι} :
    T.spliceInl j R l hleaf a = T.spliceInl j R l hleaf b ↔ a = b :=
  (T.spliceInl_injective j R l hleaf).eq_iff

@[simp]
theorem spliceInr_inj {r r' : {r : R.ι // r ≠ l}} :
    T.spliceInr j R l hleaf r = T.spliceInr j R l hleaf r' ↔ r = r' :=
  (T.spliceInr_injective j R l hleaf).eq_iff

@[simp]
theorem spliceInl_ne_spliceInr (a : T.ι) (r : {r : R.ι // r ≠ l}) :
    T.spliceInl j R l hleaf a ≠ T.spliceInr j R l hleaf r := fun h ↦
  Sum.inl_ne_inr (congrArg Subtype.val ((T.spliceEquiv j R l hleaf).injective h))

@[simp]
theorem spliceInr_ne_spliceInl (r : {r : R.ι // r ≠ l}) (a : T.ι) :
    T.spliceInr j R l hleaf r ≠ T.spliceInl j R l hleaf a :=
  (T.spliceInl_ne_spliceInr j R l hleaf a r).symm

variable {T j R l hleaf}

/-- **Induction on the levels of a spliced tree**: a property holds on all of them when it holds
on the levels of `T` and on those of `R` other than `l`. -/
@[elab_as_elim]
theorem splice_induction {motive : (T.splice j R l hleaf).ι → Prop}
    (inl : ∀ a, motive (T.spliceInl j R l hleaf a))
    (inr : ∀ r, motive (T.spliceInr j R l hleaf r)) (x : (T.splice j R l hleaf).ι) :
    motive x := by
  obtain ⟨⟨a | r, h⟩, rfl⟩ := (T.spliceEquiv j R l hleaf).surjective x
  · rw [spliceEquiv_inl]
    exact inl a
  · rw [spliceEquiv_inr]
    exact inr _

/-- The parent of a level of the spliced tree is `y` exactly when, read in `T.ι ⊕ R.ι` through
`spliceEquiv`, its parent under `insertParent` is `y`, or is `l` and the parent of `l` under
`insertParent` is `y`. -/
theorem splice_parent_eq_some_iff {x y : (T.splice j R l hleaf).ι} :
    (T.splice j R l hleaf).parent x = some y ↔
      insertParent T j R l ((T.spliceEquiv j R l hleaf).symm x).val =
          some ((T.spliceEquiv j R l hleaf).symm y).val ∨
        (insertParent T j R l ((T.spliceEquiv j R l hleaf).symm x).val = some (.inr l) ∧
          insertParent T j R l (.inr l) = some ((T.spliceEquiv j R l hleaf).symm y).val) := by
  simp only [spliceEquiv_symm_apply]
  exact erase_parent_eq_some_iff.trans (T.insertAt j R l hleaf).eraseParent_eq_some_iff

open Classical in
/-- **The bubbling points of the spliced tree**: the level `j` has that of `l` in `R`, and every
other level keeps its own. -/
theorem splice_w (x : (T.splice j R l hleaf).ι) :
    (T.splice j R l hleaf).w x =
      if ((T.spliceEquiv j R l hleaf).symm x).val = .inl j then R.w l
      else Sum.elim T.w R.w ((T.spliceEquiv j R l hleaf).symm x).val := by
  simp only [spliceEquiv_symm_apply]
  exact (erase_w x).trans <| by simp [hleaf]

/-- **The level `j` has in the spliced tree the bubbling point that `l` has in `R`.** -/
@[simp]
theorem splice_w_spliceInl_self : (T.splice j R l hleaf).w (T.spliceInl j R l hleaf j) = R.w l := by
  rw [splice_w, spliceEquiv_symm_spliceInl, ite_eq_left rfl]

/-- A level of `T` other than `j` keeps its bubbling point in the spliced tree. -/
@[simp]
theorem splice_w_spliceInl_of_ne {a : T.ι} (h : a ≠ j) :
    (T.splice j R l hleaf).w (T.spliceInl j R l hleaf a) = T.w a := by
  rw [splice_w, spliceEquiv_symm_spliceInl, ite_eq_right fun e ↦ h (Sum.inl_injective e),
    Sum.elim_inl]

/-- A level of `R` other than `l` keeps its bubbling point in the spliced tree. -/
@[simp]
theorem splice_w_spliceInr (r : {r : R.ι // r ≠ l}) :
    (T.splice j R l hleaf).w (T.spliceInr j R l hleaf r) = R.w r := by
  rw [splice_w, spliceEquiv_symm_spliceInr, ite_eq_right Sum.inr_ne_inl, Sum.elim_inr]

/-- **The root of the spliced tree is that of `T`** when `j` is not the root of `T`. -/
@[simp]
theorem splice_root_of_ne (hj : j ≠ T.root) :
    (T.splice j R l hleaf).root = T.spliceInl j R l hleaf T.root := by
  rw [spliceInl, spliceEquiv_apply]
  refine erase_root_eq_iff.2 <| Subtype.ext ?_
  rw [Equiv.apply_symm_apply]
  exact ((T.insertAt j R l hleaf).eraseRoot_val_of_ne (by
    rw [insertAt_root, insertRoot_of_ne hj]
    exact Sum.inr_ne_inl)).trans (insertRoot_of_ne hj)

/-- **The root of the spliced tree is that of `R`** when `j` is the root of `T` and `l` is not
the root of `R`. -/
@[simp]
theorem splice_root_of_eq (hl : l ≠ R.root) (hj : j = T.root) :
    (T.splice j R l hleaf).root = T.spliceInr j R l hleaf ⟨R.root, hl.symm⟩ := by
  rw [spliceInr, spliceEquiv_apply]
  refine erase_root_eq_iff.2 <| Subtype.ext ?_
  rw [Equiv.apply_symm_apply]
  exact ((T.insertAt j R l hleaf).eraseRoot_val_of_ne (by
    rw [insertAt_root, insertRoot_of_eq hj]
    exact fun h ↦ hl (Sum.inr_injective h))).trans (insertRoot_of_eq hj)

/-- **The root of the spliced tree is that of `T`** when `j` is the root of `T` and `l` is the
root of `R`. -/
@[simp]
theorem splice_root_of_eq_of_eq (hl : l = R.root) (hj : j = T.root) :
    (T.splice j R l hleaf).root = T.spliceInl j R l hleaf T.root := by
  rw [spliceInl, spliceEquiv_apply]
  refine erase_root_eq_iff.2 <| Subtype.ext ?_
  rw [Equiv.apply_symm_apply, ← hj]
  exact (insertParent_eq_some_inr_iff_eq_inl hleaf).1 <|
    (T.insertAt j R l hleaf).parent_eraseRoot_val_of_eq (by
      rw [insertAt_root, insertRoot_of_eq hj]
      exact congrArg _ hl)

open Classical in
/-- **The root of the spliced tree**: the root of `R` when `j` is the root of `T` and `l` is not
the root of `R`, and the root of `T` otherwise. -/
theorem splice_root :
    (T.splice j R l hleaf).root =
      if h : j = T.root ∧ l ≠ R.root then T.spliceInr j R l hleaf ⟨R.root, h.2.symm⟩
      else T.spliceInl j R l hleaf T.root := by
  split_ifs with h
  · exact splice_root_of_eq h.2 h.1
  · by_cases hj : j = T.root
    · exact splice_root_of_eq_of_eq (not_not.1 fun hl ↦ h ⟨hj, hl⟩) hj
    · exact splice_root_of_ne hj

/-- **The level `j` has in the spliced tree the parent that `l` has in `R`.** -/
theorem splice_parent_spliceInl_self {p : R.ι} (hp : R.parent l = some p) :
    (T.splice j R l hleaf).parent (T.spliceInl j R l hleaf j) =
      some (T.spliceInr j R l hleaf ⟨p, fun h ↦ R.parent_ne_some_self l (h ▸ hp)⟩) := by
  rw [splice_parent_eq_some_iff, spliceEquiv_symm_spliceInl, spliceEquiv_symm_spliceInr]
  exact .inr ⟨insertParent_inl_self, insertParent_inr_of_parent_eq_some hp⟩

/-- A level of `T` other than `j` keeps its parent in the spliced tree. -/
@[simp]
theorem splice_parent_spliceInl_of_ne {a : T.ι} (h : a ≠ j) :
    (T.splice j R l hleaf).parent (T.spliceInl j R l hleaf a) =
      (T.parent a).map (T.spliceInl j R l hleaf) := by
  cases ha : T.parent a with
  | none =>
    obtain rfl := (T.parent_eq_none_iff a).1 ha
    rw [Option.map_none, parent_eq_none_iff, splice_root_of_ne h.symm]
  | some b =>
    rw [Option.map_some, splice_parent_eq_some_iff, spliceEquiv_symm_spliceInl,
      spliceEquiv_symm_spliceInl, insertParent_inl_of_ne h, ha]
    exact .inl rfl

/-- **The root of `R` has in the spliced tree the parent that `j` has in `T`** (none when `j` is
the root of `T`). -/
@[simp]
theorem splice_parent_spliceInr_root (hl : R.root ≠ l) :
    (T.splice j R l hleaf).parent (T.spliceInr j R l hleaf ⟨R.root, hl⟩) =
      (T.parent j).map (T.spliceInl j R l hleaf) := by
  cases hj : T.parent j with
  | none =>
    rw [Option.map_none, parent_eq_none_iff,
      splice_root_of_eq hl.symm ((T.parent_eq_none_iff j).1 hj)]
  | some b =>
    rw [Option.map_some, splice_parent_eq_some_iff, spliceEquiv_symm_spliceInr,
      spliceEquiv_symm_spliceInl, insertParent_inr_root, hj]
    exact .inl rfl

/-- A level of `R` other than `l` with a parent in `R` keeps it in the spliced tree; that parent
is not `l`, since `l` is a leaf. -/
theorem splice_parent_spliceInr_of_parent_eq_some {r : {r : R.ι // r ≠ l}} {r' : R.ι}
    (h : R.parent r = some r') :
    (T.splice j R l hleaf).parent (T.spliceInr j R l hleaf r) =
      some (T.spliceInr j R l hleaf ⟨r', fun e ↦ hleaf r (e ▸ h)⟩) := by
  rw [splice_parent_eq_some_iff, spliceEquiv_symm_spliceInr, spliceEquiv_symm_spliceInr]
  exact .inl <| insertParent_inr_of_parent_eq_some h

/-- When `l` is the root of `R`, **the level `j` keeps in the spliced tree its parent in `T`**. -/
@[simp]
theorem splice_parent_spliceInl_self_of_eq_root (hl : l = R.root) :
    (T.splice j R l hleaf).parent (T.spliceInl j R l hleaf j) =
      (T.parent j).map (T.spliceInl j R l hleaf) := by
  cases hj : T.parent j with
  | none =>
    rw [Option.map_none, parent_eq_none_iff,
      splice_root_of_eq_of_eq hl ((T.parent_eq_none_iff j).1 hj), spliceInl_inj]
    exact (T.parent_eq_none_iff j).1 hj
  | some b =>
    rw [Option.map_some, splice_parent_eq_some_iff, spliceEquiv_symm_spliceInl,
      spliceEquiv_symm_spliceInl, insertParent_inl_self]
    refine .inr ⟨rfl, ?_⟩
    rw [hl, insertParent_inr_root, hj, Option.map_some]

/-- **The children of a level `a` of `T`** in the spliced tree are its children in `T` other than
`j`; and, when `a` is the parent of `j`, the root of `R` if it is not `l`, and `j` if it is. -/
theorem splice_parent_eq_some_spliceInl_iff {x : (T.splice j R l hleaf).ι} {a : T.ι} :
    (T.splice j R l hleaf).parent x = some (T.spliceInl j R l hleaf a) ↔
      (∃ b, x = T.spliceInl j R l hleaf b ∧ b ≠ j ∧ T.parent b = some a) ∨
        (∃ h : R.root ≠ l, x = T.spliceInr j R l hleaf ⟨R.root, h⟩ ∧ T.parent j = some a) ∨
          (x = T.spliceInl j R l hleaf j ∧ l = R.root ∧ T.parent j = some a) := by
  induction x using splice_induction with
  | inl c =>
    rw [splice_parent_eq_some_iff, spliceEquiv_symm_spliceInl, spliceEquiv_symm_spliceInl]
    simp [insertParent_eq_some_inl_iff, insertParent_eq_some_inr_iff_eq_inl hleaf]
  | inr r =>
    rw [splice_parent_eq_some_iff, spliceEquiv_symm_spliceInr, spliceEquiv_symm_spliceInl]
    simp only [insertParent_eq_some_inl_iff, insertParent_eq_some_inr_iff_eq_inl hleaf,
      Sum.inr.injEq, reduceCtorEq, false_and, exists_false, false_or, or_false, spliceInr_inj,
      spliceInr_ne_spliceInl, exists_and_right]
    exact and_congr_left fun _ ↦
      ⟨fun h ↦ ⟨fun e ↦ r.property (h.trans e), Subtype.ext h⟩, fun ⟨_, h⟩ ↦ congrArg Subtype.val h⟩

/-- **The children of a level `r` of `R` other than `l`** in the spliced tree are its children
in `R`, and `j` when `r` is the parent of `l`. -/
theorem splice_parent_eq_some_spliceInr_iff {x : (T.splice j R l hleaf).ι}
    {r : {r : R.ι // r ≠ l}} :
    (T.splice j R l hleaf).parent x = some (T.spliceInr j R l hleaf r) ↔
      (∃ r₀ : {r : R.ι // r ≠ l}, x = T.spliceInr j R l hleaf r₀ ∧ R.parent r₀ = some r.val) ∨
        (x = T.spliceInl j R l hleaf j ∧ R.parent l = some r.val) := by
  induction x using splice_induction with
  | inl c =>
    rw [splice_parent_eq_some_iff, spliceEquiv_symm_spliceInl, spliceEquiv_symm_spliceInr]
    simp [insertParent_eq_some_inr_iff, insertParent_eq_some_inr_iff_eq_inl hleaf, r.property]
  | inr r' =>
    rw [splice_parent_eq_some_iff, spliceEquiv_symm_spliceInr, spliceEquiv_symm_spliceInr]
    simp [insertParent_eq_some_inr_iff, insertParent_eq_some_inr_iff_eq_inl hleaf]

section Sphere

variable {M : Type*}

/-- **The spheres of the levels of a spliced tree**, given maps `u a` on the spheres of the levels
`a` of `T` and `v r` on those of the levels `r` of `R`. -/
def spliceSphere (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (x : (T.splice j R l hleaf).ι) : OnePoint ℂ → M :=
  Sum.elim u v ((T.spliceEquiv j R l hleaf).symm x).val

theorem spliceSphere_def (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (x : (T.splice j R l hleaf).ι) :
    spliceSphere u v x = Sum.elim u v ((T.spliceEquiv j R l hleaf).symm x).val :=
  (rfl)

/-- **The levels of `T` keep their spheres** in the spliced tree. -/
@[simp]
theorem spliceSphere_spliceInl (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M) (a : T.ι) :
    spliceSphere u v (T.spliceInl j R l hleaf a) = u a := by
  rw [spliceSphere_def, spliceEquiv_symm_spliceInl, Sum.elim_inl]

/-- The levels of `R` other than `l` keep their spheres in the spliced tree. -/
@[simp]
theorem spliceSphere_spliceInr (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (r : {r : R.ι // r ≠ l}) : spliceSphere u v (T.spliceInr j R l hleaf r) = v r := by
  rw [spliceSphere_def, spliceEquiv_symm_spliceInr, Sum.elim_inr]

/-- **The sphere of the root of the spliced tree** is that of the root of `T` when `j` is not the
root of `T`. -/
theorem spliceSphere_splice_root_of_ne (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (hj : j ≠ T.root) : spliceSphere u v (T.splice j R l hleaf).root = u T.root := by
  rw [splice_root_of_ne hj, spliceSphere_spliceInl]

/-- **The sphere of the root of the spliced tree is that of the root of `R`** when `j` is the root
of `T`; in particular it takes at `∞` the value of the sphere of the root of `R` at `∞`. -/
theorem spliceSphere_splice_root_of_eq (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (hl : l ≠ R.root) (hj : j = T.root) :
    spliceSphere u v (T.splice j R l hleaf).root = v R.root := by
  rw [splice_root_of_eq hl hj, spliceSphere_spliceInr]

/-- **The spheres of a spliced tree are attached** when those of `T` and of `R` are attached and
they agree at the two new nodes: the sphere of the root of `R` takes at `∞` the value of the
sphere of the parent of `j` at `T.w j`, and the sphere of the parent of `l` in `R` takes at
`R.w l` the value of the sphere of `j` at `∞`. -/
theorem isAttached_spliceSphere {u : T.ι → OnePoint ℂ → M} {v : R.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u) (hv : R.IsAttached v)
    (hroot : ∀ i, T.parent j = some i → v R.root ∞ = u i (equivRealProdCLM.symm (T.w j) : ℂ))
    (hl : ∀ p, R.parent l = some p → v p (equivRealProdCLM.symm (R.w l) : ℂ) = u j ∞) :
    (T.splice j R l hleaf).IsAttached (spliceSphere u v) := by
  refine isAttached_iff.2 fun x y hxy ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := (T.spliceEquiv j R l hleaf).surjective x
  obtain ⟨⟨y, hy⟩, rfl⟩ := (T.spliceEquiv j R l hleaf).surjective y
  rw [splice_parent_eq_some_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hxy
  rw [splice_w, spliceSphere_def, spliceSphere_def, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  dsimp only
  rcases hxy with h | ⟨h, h'⟩
  · have hxj : x ≠ .inl j := by
      rintro rfl
      exact hy (Option.some_injective _ (h.symm.trans insertParent_inl_self))
    rw [ite_eq_right hxj]
    rcases y with a | r'
    · rcases insertParent_eq_some_inl_iff.1 h with ⟨b, rfl, -, hb⟩ | ⟨rfl, hj⟩
      · exact hu.apply_infty hb
      · rw [Sum.elim_inr, Sum.elim_inr, R.w_root]
        exact hroot a hj
    · rcases insertParent_eq_some_inr_iff.1 h with ⟨r, rfl, hr⟩ | ⟨-, rfl⟩
      · exact hv.apply_infty hr
      · exact absurd rfl hy
  · obtain rfl := (insertParent_eq_some_inr_iff_eq_inl hleaf).1 h
    rw [ite_eq_left rfl, Sum.elim_inl]
    cases hp : R.parent l with
    | none =>
      obtain rfl := (R.parent_eq_none_iff l).1 hp
      rw [insertParent_inr_root] at h'
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h'
      rw [Sum.elim_inl, R.w_root]
      exact hu.apply_infty hi
    | some p =>
      rw [insertParent_inr_of_parent_eq_some hp, Option.some_inj] at h'
      subst h'
      exact (hl p hp).symm

/-- **Spheres of `R` that are all constant at the value of the sphere of `j` at `∞`** give,
with attached spheres on `T`, attached spheres on the spliced tree. -/
theorem isAttached_spliceSphere_const {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) :
    (T.splice j R l hleaf).IsAttached (spliceSphere u fun _ _ ↦ u j ∞) :=
  isAttached_spliceSphere hu (isAttached_const _ _) (fun _ hi ↦ hu.apply_infty hi)
    fun _ _ ↦ rfl

/-- **A sum over the spheres of a spliced tree** is the sum over the spheres of `T` plus the sum
over the spheres of the levels of `R` other than `l`.

The `Fintype` instance on the levels of the spliced tree is an implicit argument, so that the
lemma applies to a sum written with any instance on them, such as the tree's own instance
`(T.splice j R l hleaf).fintype`. -/
theorem sum_spliceSphere {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β)
    (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    {_ : Fintype (T.splice j R l hleaf).ι} [Fintype {r : R.ι // r ≠ l}] :
    ∑ x : (T.splice j R l hleaf).ι, f (spliceSphere u v x) =
      ∑ a, f (u a) + ∑ r : {r : R.ι // r ≠ l}, f (v r) := by
  refine ((Fintype.sum_bijective (Sum.elim (T.spliceInl j R l hleaf) (T.spliceInr j R l hleaf))
    ⟨(T.spliceInl_injective j R l hleaf).sumElim (T.spliceInr_injective j R l hleaf)
      (T.spliceInl_ne_spliceInr j R l hleaf), fun x ↦ ?_⟩
    (Sum.elim (fun a ↦ f (u a)) fun r ↦ f (v r)) _ ?_).symm.trans
    (Fintype.sum_sum_type _))
  · induction x using splice_induction with
    | inl a => exact ⟨.inl a, rfl⟩
    | inr r => exact ⟨.inr r, rfl⟩
  · rintro (a | r) <;> simp

end Sphere

/-- **A level of `T` keeps its children in the spliced tree**: it has there at least as many
children as in `T`, the root of `R` standing for `j` under the parent of `j`. -/
theorem natCard_parent_eq_some_le_natCard_splice_inl (hl : l ≠ R.root) (a : T.ι) :
    Nat.card {b // T.parent b = some a} ≤
      Nat.card {b // (T.splice j R l hleaf).parent b = some (T.spliceInl j R l hleaf a)} := by
  classical
  refine Nat.card_le_card_of_injective (fun b ↦ if h : b.val = j then
      ⟨T.spliceInr j R l hleaf ⟨R.root, hl.symm⟩, by
        have hb := b.property
        rw [h] at hb
        rw [splice_parent_spliceInr_root, hb, Option.map_some]⟩
    else ⟨T.spliceInl j R l hleaf b.val, by
      rw [splice_parent_spliceInl_of_ne h, b.property, Option.map_some]⟩) fun b b' e ↦ ?_
  have e := congrArg Subtype.val e
  by_cases hb : b.val = j <;> by_cases hb' : b'.val = j <;>
    simp only [hb, hb', dite_true, dite_false] at e
  · exact Subtype.ext (hb.trans hb'.symm)
  · exact absurd e (spliceInr_ne_spliceInl _ _ _ _ _ _ _)
  · exact absurd e (spliceInl_ne_spliceInr _ _ _ _ _ _ _)
  · exact Subtype.ext (spliceInl_injective _ _ _ _ _ e)

/-- **A level of `R` other than `l` keeps its children in the spliced tree**: it has there at
least as many children as in `R`, the level `j` standing for `l` under the parent of `l`. -/
theorem natCard_parent_eq_some_le_natCard_splice_inr (r : {r : R.ι // r ≠ l}) :
    Nat.card {b // R.parent b = some r.val} ≤
      Nat.card {b // (T.splice j R l hleaf).parent b = some (T.spliceInr j R l hleaf r)} := by
  classical
  refine Nat.card_le_card_of_injective (fun b ↦ if h : b.val = l then
      ⟨T.spliceInl j R l hleaf j, splice_parent_spliceInl_self (h ▸ b.property :)⟩
    else ⟨T.spliceInr j R l hleaf ⟨b.val, h⟩,
      splice_parent_spliceInr_of_parent_eq_some (r := ⟨b.val, h⟩) b.property⟩)
    fun b b' e ↦ ?_
  have e := congrArg Subtype.val e
  by_cases hb : b.val = l <;> by_cases hb' : b'.val = l <;>
    simp only [hb, hb', dite_true, dite_false] at e
  · exact Subtype.ext (hb.trans hb'.symm)
  · exact absurd e (spliceInl_ne_spliceInr _ _ _ _ _ _ _)
  · exact absurd e (spliceInr_ne_spliceInl _ _ _ _ _ _ _)
  · have e := spliceInr_injective _ _ _ _ _ e
    exact Subtype.ext (Subtype.mk.inj e)

/-- **A leaf of `R` other than `l` stays a leaf of the spliced tree.** -/
theorem splice_parent_ne_some_spliceInr {r : {r : R.ι // r ≠ l}}
    (hr : ∀ b, R.parent b ≠ some r.val) (b : (T.splice j R l hleaf).ι) :
    (T.splice j R l hleaf).parent b ≠ some (T.spliceInr j R l hleaf r) := by
  intro h
  rw [splice_parent_eq_some_iff, spliceEquiv_symm_spliceInr] at h
  rcases h with h | ⟨-, h⟩ <;>
    rcases insertParent_eq_some_inr_iff.1 h with ⟨b, -, hb⟩ | ⟨-, h⟩
  exacts [hr b hb, r.property h, hr b hb, r.property h]

/-- **Splicing keeps constant levels stable**: if every level of `T`, and every level of `R`
other than `l`, with a constant sphere has at least two children, so has every level of the
spliced tree, since no level has fewer children there than in `T` or in `R`. -/
theorem two_le_natCard_splice_of_spliceSphere_eq {M : Type*} (hl : l ≠ R.root)
    {u : T.ι → OnePoint ℂ → M} {v : R.ι → OnePoint ℂ → M}
    (hT : ∀ a, (∀ z z', u a z = u a z') → 2 ≤ Nat.card {b // T.parent b = some a})
    (hR : ∀ r, r ≠ l → (∀ z z', v r z = v r z') → 2 ≤ Nat.card {b // R.parent b = some r})
    (x : (T.splice j R l hleaf).ι)
    (hx : ∀ z z', spliceSphere u v x z = spliceSphere u v x z') :
    2 ≤ Nat.card {b // (T.splice j R l hleaf).parent b = some x} := by
  induction x using splice_induction with
  | inl a =>
    simp only [spliceSphere_spliceInl] at hx
    exact (hT a hx).trans (natCard_parent_eq_some_le_natCard_splice_inl hl a)
  | inr r =>
    simp only [spliceSphere_spliceInr] at hx
    exact (hR r r.property hx).trans (natCard_parent_eq_some_le_natCard_splice_inr r)

end SymplecticGeometry.Floer.BubbleLevelTree

end
