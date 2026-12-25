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
parent `i` and puts `R` there: its levels are those of `T` and those of `R` other than `l`; the
root of `R` becomes a child of `i`, found at `T.w j`; the level `j` takes the place of `l`, with
the parent and the bubbling point that `l` has in `R`; every other level keeps its parent and its
bubbling point. When `j` is the root of `T`, so that `R` is pinned at `w₀`, the root of `R`
becomes the root of the spliced tree, and the root of `T` hangs where `l` was: this puts `R`
above the root of `T`. This is how constant levels are put into a neck of a tree of spheres, in
the proof of Theorem 5.3.1 of McDuff and Salamon.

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
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceSphere`: the maps on the spheres of its levels
  given by maps `u` on those of `T` and `v` on those of `R`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_inl_self`,
  `SymplecticGeometry.Floer.BubbleLevelTree.splice_w_inl_self`,
  `SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_inr_root`: `j` has the parent and the
  bubbling point of `l`, and the root of `R` has the parent of `j`; the other parents and
  bubbling points are kept (`splice_parent_inl_of_ne`, `splice_parent_inr_of_parent_eq_some`,
  `splice_w_inl_of_ne`, `splice_w_inr`).
* `SymplecticGeometry.Floer.BubbleLevelTree.splice_root_of_ne`,
  `SymplecticGeometry.Floer.BubbleLevelTree.splice_root_of_eq`: the root is that of `T` when
  `j` is not its root, and that of `R` otherwise.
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

It is reducible, as `graft` is, so that its levels are seen to be the sum `T.ι ⊕ R.ι`. -/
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
Its levels are those of `T` and those of `R` other than `l`. The root of `R`, pinned at `T.w j`,
becomes a child of the parent of `j`, found at `T.w j`; when `j` is the root of `T` (so that `R`
is pinned at `w₀`), it becomes the root. The level `j` takes the place of `l`, with the parent and
the bubbling point of `l` in `R`. Every other level keeps its parent and its bubbling point.

It is `insertAt` with the level `l`, whose only child is `j`, taken out by `erase`. Its
levels are matched with the levels of `T.ι ⊕ R.ι` other than `l` by `eraseEquiv`. -/
abbrev splice : BubbleLevelTree w₀ :=
  (T.insertAt j R l hleaf).erase (.inr l)
    (fun _ _ hb hb' ↦ ((insertParent_eq_some_inr_iff_eq_inl hleaf).1 hb).trans
      ((insertParent_eq_some_inr_iff_eq_inl hleaf).1 hb').symm)
    fun _ ↦ ⟨.inl j, insertParent_inl_self⟩

variable {T j R l hleaf}

/-- The parent of a level of the spliced tree is `y` exactly when its parent under
`insertParent` is `y`, or is `l` and the parent of `l` under `insertParent` is `y`. -/
theorem splice_parent_eq_some_iff {x y : (T.splice j R l hleaf).ι} :
    (T.splice j R l hleaf).parent x = some y ↔
      insertParent T j R l (eraseEquiv x).val = some (eraseEquiv y).val ∨
        (insertParent T j R l (eraseEquiv x).val = some (.inr l) ∧
          insertParent T j R l (.inr l) = some (eraseEquiv y).val) :=
  erase_parent_eq_some_iff.trans (T.insertAt j R l hleaf).eraseParent_eq_some_iff

/-- **The level `j` has in the spliced tree the parent that `l` has in `R`.** -/
theorem splice_parent_inl_self {p : R.ι} (hp : R.parent l = some p) :
    (T.splice j R l hleaf).parent (eraseEquiv.symm ⟨.inl j, Sum.inl_ne_inr⟩) =
      some (eraseEquiv.symm ⟨.inr p, fun h ↦ R.parent_ne_some_self l (Sum.inr_injective h ▸ hp)⟩ :
        (T.splice j R l hleaf).ι) := by
  rw [splice_parent_eq_some_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact .inr ⟨insertParent_inl_self, insertParent_inr_of_parent_eq_some hp⟩

/-- **The level `j` has in the spliced tree the bubbling point that `l` has in `R`.** -/
theorem splice_w_inl_self :
    (T.splice j R l hleaf).w (eraseEquiv.symm ⟨.inl j, Sum.inl_ne_inr⟩) = R.w l := by
  simp

/-- A level of `T` other than `j` keeps its parent in the spliced tree. -/
theorem splice_parent_inl_of_ne {a : T.ι} (h : a ≠ j) :
    (T.splice j R l hleaf).parent (eraseEquiv.symm ⟨.inl a, Sum.inl_ne_inr⟩) =
      (T.parent a).map fun b ↦
        (eraseEquiv.symm ⟨.inl b, Sum.inl_ne_inr⟩ : (T.splice j R l hleaf).ι) := by
  cases ha : T.parent a with
  | none =>
    rw [Option.map_none, erase_parent_eq_none_iff, Equiv.apply_symm_apply, eraseParent_eq_none_iff,
      bypass_def]
    simp [insertParent_inl_of_ne h, ha]
  | some b =>
    rw [Option.map_some]
    exact splice_parent_eq_some_iff.2 <| .inl <| by simp [insertParent_inl_of_ne h, ha]

/-- A level of `T` other than `j` keeps its bubbling point in the spliced tree. -/
theorem splice_w_inl_of_ne {a : T.ι} (h : a ≠ j) :
    (T.splice j R l hleaf).w (eraseEquiv.symm ⟨.inl a, Sum.inl_ne_inr⟩) = T.w a := by
  simp [hleaf, h]

/-- **The root of `R` has in the spliced tree the parent that `j` has in `T`** (none when `j` is
the root of `T`). -/
theorem splice_parent_inr_root (hl : l ≠ R.root) :
    (T.splice j R l hleaf).parent
        (eraseEquiv.symm ⟨.inr R.root, fun h ↦ hl (Sum.inr_injective h).symm⟩) =
      (T.parent j).map fun b ↦
        (eraseEquiv.symm ⟨.inl b, Sum.inl_ne_inr⟩ : (T.splice j R l hleaf).ι) := by
  cases hj : T.parent j with
  | none =>
    rw [Option.map_none, erase_parent_eq_none_iff, Equiv.apply_symm_apply, eraseParent_eq_none_iff,
      bypass_def]
    simp [hj]
  | some b =>
    rw [Option.map_some]
    exact splice_parent_eq_some_iff.2 <| .inl <| by simp [hj]

/-- A level of `R` other than `l` with a parent in `R` keeps it in the spliced tree; that parent
is not `l`, since `l` is a leaf. -/
theorem splice_parent_inr_of_parent_eq_some {r r' : R.ι} (hr : r ≠ l)
    (h : R.parent r = some r') :
    (T.splice j R l hleaf).parent (eraseEquiv.symm ⟨.inr r, fun e ↦ hr (Sum.inr_injective e)⟩) =
      some (eraseEquiv.symm ⟨.inr r', fun e ↦ hleaf r (Sum.inr_injective e ▸ h)⟩ :
        (T.splice j R l hleaf).ι) := by
  rw [splice_parent_eq_some_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact .inl <| insertParent_inr_of_parent_eq_some h

/-- A level of `R` other than `l` keeps its bubbling point in the spliced tree. -/
theorem splice_w_inr {r : R.ι} (hr : r ≠ l) :
    (T.splice j R l hleaf).w (eraseEquiv.symm ⟨.inr r, fun e ↦ hr (Sum.inr_injective e)⟩) =
      R.w r := by
  simp [hleaf]

/-- **The root of the spliced tree is that of `T`** when `j` is not the root of `T`. -/
theorem splice_root_of_ne (hj : j ≠ T.root) :
    (T.splice j R l hleaf).root =
      (eraseEquiv.symm ⟨.inl T.root, Sum.inl_ne_inr⟩ : (T.splice j R l hleaf).ι) := by
  rw [erase_root_eq_iff, Equiv.apply_symm_apply]
  exact Subtype.ext <|
    ((T.insertAt j R l hleaf).eraseRoot_val_of_ne (by
      rw [insertAt_root, insertRoot_of_ne hj]
      exact Sum.inr_ne_inl)).trans (insertRoot_of_ne hj)

/-- **The root of the spliced tree is that of `R`** when `j` is the root of `T` and `l` is not
the root of `R`. -/
theorem splice_root_of_eq (hl : l ≠ R.root) (hj : j = T.root) :
    (T.splice j R l hleaf).root = (eraseEquiv.symm
      ⟨.inr R.root, fun h ↦ hl (Sum.inr_injective h).symm⟩ : (T.splice j R l hleaf).ι) := by
  rw [erase_root_eq_iff, Equiv.apply_symm_apply]
  exact Subtype.ext <|
    ((T.insertAt j R l hleaf).eraseRoot_val_of_ne (by
      rw [insertAt_root, insertRoot_of_eq hj]
      exact fun h ↦ hl (Sum.inr_injective h))).trans (insertRoot_of_eq hj)

section Sphere

variable {M : Type*}

/-- **The spheres of the levels of a spliced tree**, given maps `u a` on the spheres of the levels
`a` of `T` and `v r` on those of the levels `r` of `R`. -/
def spliceSphere (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (x : {x : T.ι ⊕ R.ι // x ≠ .inr l}) : OnePoint ℂ → M :=
  Sum.elim u v x.val

/-- **The levels of `T` keep their spheres** in the spliced tree. -/
@[simp]
theorem spliceSphere_inl (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M) (a : T.ι)
    (h : (.inl a : T.ι ⊕ R.ι) ≠ .inr l) : spliceSphere u v ⟨.inl a, h⟩ = u a :=
  (rfl)

/-- The levels of `R` other than `l` keep their spheres in the spliced tree. -/
@[simp]
theorem spliceSphere_inr (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M) (r : R.ι)
    (h : (.inr r : T.ι ⊕ R.ι) ≠ .inr l) : spliceSphere u v ⟨.inr r, h⟩ = v r :=
  (rfl)

/-- **The sphere of the root of the spliced tree** is that of the root of `T` when `j` is not the
root of `T`. -/
theorem spliceSphere_splice_root_of_ne (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (hj : j ≠ T.root) : spliceSphere u v (eraseEquiv (T.splice j R l hleaf).root) = u T.root := by
  rw [splice_root_of_ne hj, Equiv.apply_symm_apply, spliceSphere_inl]

/-- **The sphere of the root of the spliced tree is that of the root of `R`** when `j` is the root
of `T`; in particular it takes at `∞` the value of the sphere of the root of `R` at `∞`. -/
theorem spliceSphere_splice_root_of_eq (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (hl : l ≠ R.root) (hj : j = T.root) :
    spliceSphere u v (eraseEquiv (T.splice j R l hleaf).root) = v R.root := by
  rw [splice_root_of_eq hl hj, Equiv.apply_symm_apply, spliceSphere_inr]

/-- **The spheres of a spliced tree are attached** when those of `T` and of `R` are attached and
they agree at the two new nodes: the sphere of the root of `R` takes at `∞` the value of the
sphere of the parent of `j` at `T.w j`, and the sphere of the parent of `l` in `R` takes at
`R.w l` the value of the sphere of `j` at `∞`. -/
theorem isAttached_spliceSphere {u : T.ι → OnePoint ℂ → M} {v : R.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u) (hv : R.IsAttached v)
    (hroot : ∀ i, T.parent j = some i → v R.root ∞ = u i (equivRealProdCLM.symm (T.w j) : ℂ))
    (hl : ∀ p, R.parent l = some p → v p (equivRealProdCLM.symm (R.w l) : ℂ) = u j ∞) :
    (T.splice j R l hleaf).IsAttached fun x ↦ spliceSphere u v (eraseEquiv x) := by
  refine isAttached_iff.2 fun x y hxy ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := eraseEquiv.symm.surjective x
  obtain ⟨⟨y, hy⟩, rfl⟩ := eraseEquiv.symm.surjective y
  have hxy := splice_parent_eq_some_iff.1 hxy
  simp only [Equiv.apply_symm_apply, erase_w] at hxy ⊢
  rcases hxy with h | ⟨h, h'⟩
  · simp only [eraseW_apply]
    rw [ite_eq_right fun e ↦ hy (Option.some_injective _ (h.symm.trans e))]
    rcases y with a | r'
    · rcases insertParent_eq_some_inl_iff.1 h with ⟨b, rfl, -, hb⟩ | ⟨rfl, hj⟩
      · rw [spliceSphere_inl, spliceSphere_inl, Sum.elim_inl]
        exact hu.apply_infty hb
      · rw [spliceSphere_inr, spliceSphere_inl, Sum.elim_inr, R.w_root]
        exact hroot a hj
    · rcases insertParent_eq_some_inr_iff.1 h with ⟨r, rfl, hr⟩ | ⟨-, rfl⟩
      · rw [spliceSphere_inr, spliceSphere_inr, Sum.elim_inr]
        exact hv.apply_infty hr
      · exact absurd rfl hy
  · obtain rfl := (insertParent_eq_some_inr_iff_eq_inl hleaf).1 h
    simp only [eraseW_apply]
    rw [ite_eq_left h, Sum.elim_inr, spliceSphere_inl]
    cases hp : R.parent l with
    | none =>
      obtain rfl := (R.parent_eq_none_iff l).1 hp
      rw [insertParent_inr_root] at h'
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h'
      rw [spliceSphere_inl, R.w_root]
      exact hu.apply_infty hi
    | some p =>
      rw [insertParent_inr_of_parent_eq_some hp, Option.some_inj] at h'
      subst h'
      rw [spliceSphere_inr]
      exact (hl p hp).symm

/-- **Spheres of `R` that are all constant at the value of the sphere of `j` at `∞`** give,
with attached spheres on `T`, attached spheres on the spliced tree. -/
theorem isAttached_spliceSphere_const {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) :
    (T.splice j R l hleaf).IsAttached fun x ↦ spliceSphere u (fun _ _ ↦ u j ∞) (eraseEquiv x) :=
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
    ∑ x : (T.splice j R l hleaf).ι, f (spliceSphere u v (eraseEquiv x)) =
      ∑ a, f (u a) + ∑ r : {r : R.ι // r ≠ l}, f (v r) := by
  refine (Fintype.sum_equiv (eraseEquiv.trans <| Equiv.subtypeSum.trans
    (Equiv.sumCongr (Equiv.subtypeUnivEquiv fun _ ↦ Sum.inl_ne_inr)
      (Equiv.subtypeEquivRight fun _ ↦ not_congr Sum.inr.inj_iff))) _
    (Sum.elim (fun a ↦ f (u a)) fun r : {r : R.ι // r ≠ l} ↦ f (v r)) ?_).trans
    (Fintype.sum_sum_type (Sum.elim (fun a ↦ f (u a)) fun r : {r : R.ι // r ≠ l} ↦ f (v r)))
  -- `Equiv.subtypeSum` and `spliceSphere` are defined by cases on `Sum`, and Mathlib states no
  -- lemma for the values of the former, so both sides agree by `rfl` on each case.
  intro x
  obtain ⟨⟨a | r, h⟩, rfl⟩ := eraseEquiv.symm.surjective x
  all_goals simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  all_goals rfl

end Sphere

/-- **A level of `T` keeps its children in the spliced tree**: it has there at least as many
children as in `T`, the root of `R` standing for `j` under the parent of `j`. -/
theorem natCard_parent_eq_some_le_natCard_splice_inl (hl : l ≠ R.root) (a : T.ι) :
    Nat.card {b // T.parent b = some a} ≤
      Nat.card {b // (T.splice j R l hleaf).parent b =
        some (eraseEquiv.symm ⟨.inl a, Sum.inl_ne_inr⟩ : (T.splice j R l hleaf).ι)} := by
  classical
  refine Nat.card_le_card_of_injective (fun b ↦ if h : b.val = j then
      ⟨eraseEquiv.symm ⟨.inr R.root, fun e ↦ hl (Sum.inr_injective e).symm⟩,
        splice_parent_eq_some_iff.2 <| .inl <| by
          simpa only [Equiv.apply_symm_apply] using
            insertParent_eq_some_inl_iff.2 <| .inr ⟨rfl, h ▸ b.property⟩⟩
    else ⟨eraseEquiv.symm ⟨.inl b.val, Sum.inl_ne_inr⟩, splice_parent_eq_some_iff.2 <| .inl <| by
      simpa only [Equiv.apply_symm_apply] using
        insertParent_eq_some_inl_iff.2 <| .inl ⟨b.val, rfl, h, b.property⟩⟩) fun b b' e ↦ ?_
  have e := congrArg (fun c ↦ (eraseEquiv c.val).val) e
  by_cases hb : b.val = j <;> by_cases hb' : b'.val = j <;>
    simp only [hb, hb', dite_true, dite_false, Equiv.apply_symm_apply] at e
  · exact Subtype.ext (hb.trans hb'.symm)
  · exact absurd e Sum.inr_ne_inl
  · exact absurd e Sum.inl_ne_inr
  · exact Subtype.ext (Sum.inl_injective e)

/-- **A level of `R` other than `l` keeps its children in the spliced tree**: it has there at
least as many children as in `R`, the level `j` standing for `l` under the parent of `l`. -/
theorem natCard_parent_eq_some_le_natCard_splice_inr {r : R.ι} (hr : r ≠ l) :
    Nat.card {b // R.parent b = some r} ≤
      Nat.card {b // (T.splice j R l hleaf).parent b =
        some (eraseEquiv.symm ⟨.inr r, fun e ↦ hr (Sum.inr_injective e)⟩ :
          (T.splice j R l hleaf).ι)} := by
  classical
  refine Nat.card_le_card_of_injective (fun b ↦ if h : b.val = l then
      ⟨eraseEquiv.symm ⟨.inl j, Sum.inl_ne_inr⟩, splice_parent_eq_some_iff.2 <| .inr <| by
        simpa only [Equiv.apply_symm_apply] using
          ⟨insertParent_inl_self, insertParent_inr_of_parent_eq_some (h ▸ b.property)⟩⟩
    else ⟨eraseEquiv.symm ⟨.inr b.val, fun e ↦ h (Sum.inr_injective e)⟩,
      splice_parent_eq_some_iff.2 <| .inl <| by
        simpa only [Equiv.apply_symm_apply] using insertParent_inr_of_parent_eq_some b.property⟩)
    fun b b' e ↦ ?_
  have e := congrArg (fun c ↦ (eraseEquiv c.val).val) e
  by_cases hb : b.val = l <;> by_cases hb' : b'.val = l <;>
    simp only [hb, hb', dite_true, dite_false, Equiv.apply_symm_apply] at e
  · exact Subtype.ext (hb.trans hb'.symm)
  · exact absurd e Sum.inl_ne_inr
  · exact absurd e Sum.inr_ne_inl
  · exact Subtype.ext (Sum.inr_injective e)

/-- **A leaf of `R` other than `l` stays a leaf of the spliced tree.** -/
theorem splice_parent_ne_some_inr {r : R.ι} (hr : ∀ b, R.parent b ≠ some r) (hrl : r ≠ l)
    (b : (T.splice j R l hleaf).ι) :
    (T.splice j R l hleaf).parent b ≠
      some (eraseEquiv.symm ⟨.inr r, fun e ↦ hrl (Sum.inr_injective e)⟩ :
        (T.splice j R l hleaf).ι) := by
  intro h
  rw [splice_parent_eq_some_iff, Equiv.apply_symm_apply] at h
  rcases h with h | ⟨-, h⟩ <;>
    rcases insertParent_eq_some_inr_iff.1 h with ⟨b, -, hb⟩ | ⟨-, h⟩
  exacts [hr b hb, hrl h, hr b hb, hrl h]

/-- **Splicing keeps constant levels stable**: if every level of `T`, and every level of `R`
other than `l`, with a constant sphere has at least two children, so has every level of the
spliced tree, since no level has fewer children there than in `T` or in `R`. -/
theorem two_le_natCard_splice_of_spliceSphere_eq {M : Type*} (hl : l ≠ R.root)
    {u : T.ι → OnePoint ℂ → M} {v : R.ι → OnePoint ℂ → M}
    (hT : ∀ a, (∀ z z', u a z = u a z') → 2 ≤ Nat.card {b // T.parent b = some a})
    (hR : ∀ r, r ≠ l → (∀ z z', v r z = v r z') → 2 ≤ Nat.card {b // R.parent b = some r})
    (x : (T.splice j R l hleaf).ι)
    (hx : ∀ z z', spliceSphere u v (eraseEquiv x) z = spliceSphere u v (eraseEquiv x) z') :
    2 ≤ Nat.card {b // (T.splice j R l hleaf).parent b = some x} := by
  obtain ⟨⟨a | r, h⟩, rfl⟩ := eraseEquiv.symm.surjective x
  all_goals rw [Equiv.apply_symm_apply] at hx
  · exact (hT a hx).trans (natCard_parent_eq_some_le_natCard_splice_inl hl a)
  · have hr : r ≠ l := fun e ↦ h (congrArg _ e)
    exact (hR r hr hx).trans (natCard_parent_eq_some_le_natCard_splice_inr hr)

end SymplecticGeometry.Floer.BubbleLevelTree

end
