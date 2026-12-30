/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree

/-!
# Where the levels of a tree of bubble levels come from

In the proof of the bubble tree theorem, a tree `R` of spheres is put together from a tree `T`
of the limit of one component, the trees `S k` found at the points of other components, and the
constant levels of trees of rescaled differences of points where several of these meet. This
file records such an account of the levels of `R` as data, and carries it along the contraction
of an unstable root.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources`: an account of where each level of a
  tree `R` with spheres `U` comes from: a level of a set `D` of levels of `T` embedded by `ιT`
  with its sphere; a level of some `S k`, through given embeddings `ι k`; or a level other than a
  leaf of a tree `P k` of rescaled differences (`IsRescalingTree`) of points from a given set
  `Z` of sequences, embedded by `ιP k` with its parents, below the image of a level of `D` or at
  the root, with a constant sphere.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.parent_ιP_ne_none`: the images of the
  levels of a tree `P k` anchored at a level of `D` have parents.
* `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.exists_comap`: such an account passes
  to a tree `R'` along an injection `f` into `R` that keeps parents and whose range has every
  level but the root, as the contraction
  `SymplecticGeometry.Floer.BubbleLevelTree.exists_root_contraction` gives; only the levels of `D`
  sent to a level outside the range of `f` are lost. Its proof is the contraction step of
  `BubbleLevelTree.exists_isStableAttached_hasSameSpheres_of_isLevelData_isNeckData`
  (`BubbleTreeHang/Contract.lean`), with the parents of the trees of rescaled differences kept.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Function Set

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ w₁ : ℝ × ℝ} {M : Type*}

/-- **Where each level of a tree `R` with spheres `U` comes from.** Given a tree `T` with
spheres `u`, trees `S k` embedded in `R` by `ι k`, a reindexing `φ` and a set `Z` of sequences
of points, the data of a set `D` of levels of `T` embedded in `R` by `ιT` with their spheres,
and of trees `P k` of rescaled differences along `φ` (`IsRescalingTree`) of points `zP k i` of
`Z`, whose levels other than their leaves go into `R` by `ιP k`: injectively, the image of a
child being a child of the image of its parent, the root going below the image `ιT c` of its
anchor `c` in `D` or, without an anchor, to a level without a parent, and with one constant
sphere for each tree; such that every level of `R` is `ιT c`, `ι k j` or `ιP k x`. -/
structure LevelSources (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (T : BubbleLevelTree w₁) (u : T.ι → OnePoint ℂ → M) {κ : Type*} {wS : κ → ℝ × ℝ}
    (S : ∀ k, BubbleLevelTree (wS k)) (ι : ∀ k, (S k).ι ↪ R.ι) (φ : ℕ → ℕ)
    (Z : Set (ℕ → ℝ × ℝ)) where
  /-- The levels of `T` that are levels of `R`. -/
  D : Set T.ι
  /-- Where the levels of `D` go in `R`. -/
  ιT : D ↪ R.ι
  sphere_ιT : ∀ c, U (ιT c) = u c
  /-- The index type of the trees of rescaled differences. -/
  κP : Type
  /-- The base points of the trees of rescaled differences. -/
  wP : κP → ℝ × ℝ
  /-- The limits of the centres of the roots of the trees of rescaled differences. -/
  qP : κP → ℝ × ℝ
  /-- The trees of rescaled differences. -/
  P : ∀ k, BubbleLevelTree (wP k)
  /-- The index types of their leaves. -/
  mP : κP → Type
  /-- The leaves of the trees `P k`. -/
  eP : ∀ k, mP k ↪ (P k).ι
  /-- The points whose rescaled differences the trees `P k` describe. -/
  zP : ∀ k, mP k → ℕ → ℝ × ℝ
  zP_mem : ∀ k i, zP k i ∈ Z
  /-- The centres of the levels of the trees `P k`. -/
  cP : ∀ k, (P k).ι → ℕ → ℝ × ℝ
  /-- The scales of the levels of the trees `P k`. -/
  εP : ∀ k, (P k).ι → ℕ → ℝ
  isRescalingTree : ∀ k, (P k).IsRescalingTree (zP k) (qP k) φ (eP k) (cP k) (εP k)
  /-- Where the levels of the trees `P k` other than their leaves go in `R`. -/
  ιP : ∀ k, {x // x ∉ range (eP k)} → R.ι
  injective_ιP : ∀ k, Injective (ιP k)
  /-- The level of `D` below whose image the root of `P k` goes, if any. -/
  anchor : κP → Option D
  parent_ιP_of_parent_eq_none :
    ∀ k x, (P k).parent x.val = none → R.parent (ιP k x) = (anchor k).map ιT
  parent_ιP_of_parent_eq_some :
    ∀ k x x', (P k).parent x.val = some x'.val → R.parent (ιP k x) = some (ιP k x')
  exists_sphere_ιP : ∀ k, ∃ m, ∀ x, U (ιP k x) = fun _ ↦ m
  exists_eq : ∀ X, (∃ c, ιT c = X) ∨ (∃ k j, ι k j = X) ∨ ∃ k x, ιP k x = X

namespace LevelSources

variable {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {T : BubbleLevelTree w₁}
  {u : T.ι → OnePoint ℂ → M} {κ : Type*} {wS : κ → ℝ × ℝ} {S : ∀ k, BubbleLevelTree (wS k)}
  {ι : ∀ k, (S k).ι ↪ R.ι} {φ : ℕ → ℕ} {Z : Set (ℕ → ℝ × ℝ)}

/-- **The levels of an anchored tree of rescaled differences have parents.** When the root of
`P k` has an anchor in `D`, the image of each level of `P k` other than a leaf has a parent in
`R`. -/
theorem parent_ιP_ne_none (C : R.LevelSources U T u S ι φ Z) {k : C.κP} (hk : C.anchor k ≠ none)
    (x : {x // x ∉ range (C.eP k)}) : R.parent (C.ιP k x) ≠ none := by
  cases hx : (C.P k).parent x.val with
  | none =>
    rw [C.parent_ιP_of_parent_eq_none k x hx]
    exact fun h ↦ hk (Option.map_eq_none_iff.1 h)
  | some x' =>
    have hx' : x' ∉ range (C.eP k) := by
      rintro ⟨b, rfl⟩
      exact (C.isRescalingTree k).parent_ne_some_apply b x.val hx
    rw [C.parent_ιP_of_parent_eq_some k x ⟨x', hx'⟩ hx]
    exact Option.some_ne_none _

/-- **Where the levels come from, along a contraction.** Let `f` be an injection from the levels
of a tree `R'` into those of `R`, whose range has every level but the root, and such that a level
of `R'` is a child of another exactly when their images are, as
`exists_root_contraction` gives. Let no image of a level of a tree `P k` be the root of `R`, and
let the trees `S k` embed in `R'` by `ι' k`, over their embeddings in `R`. Then the account `C`
of the levels of `R` passes to one of the levels of `R'`, with the spheres `U ∘ f`, the same
trees `S k` and trees of rescaled differences of points of `Z`, and a level of `T` that `C` has
and the new account has not goes to a level of `R` outside the range of `f`. -/
theorem exists_comap (C : R.LevelSources U T u S ι φ Z) {w₂ : ℝ × ℝ} {R' : BubbleLevelTree w₂}
    {f : R'.ι → R.ι} (hf : Injective f) (hrange : ∀ X, X ≠ R.root → X ∈ range f)
    (hpar : ∀ b b', R'.parent b = some b' ↔ R.parent (f b) = some (f b'))
    (hP : ∀ k x, R.parent (C.ιP k x) ≠ none) {ι' : ∀ k, (S k).ι ↪ R'.ι}
    (hι' : ∀ k j, f (ι' k j) = ι k j) :
    ∃ C' : R'.LevelSources (fun b ↦ U (f b)) T u S ι' φ Z,
      ∀ c (hc : c ∈ C.D), c ∉ C'.D → C.ιT ⟨c, hc⟩ ∉ range f := by
  classical
  choose gP hgP using fun k x ↦ hrange (C.ιP k x) fun h ↦ hP k x (by rw [h, parent_root])
  let D' : Set T.ι := {c | ∃ hc : c ∈ C.D, C.ιT ⟨c, hc⟩ ∈ range f}
  choose gT hgT using fun c : D' ↦ c.property.2
  have hgT' : Injective gT := fun c c' h ↦ by
    have := C.ιT.injective ((hgT c).symm.trans ((congrArg f h).trans (hgT c')))
    exact Subtype.ext (Subtype.mk.inj this)
  refine ⟨{
    D := D', ιT := ⟨gT, hgT'⟩
    sphere_ιT := fun c ↦ (congrArg U (hgT c)).trans (C.sphere_ιT _)
    κP := C.κP, wP := C.wP, qP := C.qP, P := C.P, mP := C.mP, eP := C.eP, zP := C.zP
    zP_mem := C.zP_mem, cP := C.cP, εP := C.εP, isRescalingTree := C.isRescalingTree
    ιP := gP
    injective_ιP := fun k x x' h ↦ C.injective_ιP k (by rw [← hgP, ← hgP, h])
    anchor := fun k ↦ (C.anchor k).bind fun c ↦
      if h : C.ιT c ∈ range f then some ⟨c, c.property, h⟩ else none
    parent_ιP_of_parent_eq_none := fun k x hx ↦ ?_
    parent_ιP_of_parent_eq_some := fun k x x' hx ↦
      (hpar _ _).2 (by rw [hgP, hgP]; exact C.parent_ιP_of_parent_eq_some k x x' hx)
    exists_sphere_ιP := fun k ↦ by
      obtain ⟨m, hm⟩ := C.exists_sphere_ιP k
      exact ⟨m, fun x ↦ (congrArg U (hgP k x)).trans (hm x)⟩
    exists_eq := fun X ↦ ?_ }, fun c hc hc' h ↦ hc' ⟨hc, h⟩⟩
  · have h₀ := C.parent_ιP_of_parent_eq_none k x hx
    cases hA : C.anchor k with
    | none => exact absurd (by rw [h₀, hA, Option.map_none]) (hP k x)
    | some c =>
      rw [hA, Option.map_some] at h₀
      simp only [Option.bind_some]
      split_ifs with h
      · exact (hpar _ _).2 ((congrArg R.parent (hgP k x)).trans (h₀.trans
          (congrArg some (hgT ⟨c.val, c.property, h⟩).symm)))
      · rw [Option.map_none]
        cases hb : R'.parent (gP k x) with
        | none => rfl
        | some b' =>
          refine absurd ⟨b', Option.some_injective _ ?_⟩ h
          rw [← h₀, ← hgP k x]
          exact ((hpar _ _).1 hb).symm
  · rcases C.exists_eq (f X) with ⟨c, h⟩ | ⟨k, j, h⟩ | ⟨k, x, h⟩
    · exact .inl ⟨⟨c, c.property, X, h.symm⟩, hf ((hgT _).trans h)⟩
    · exact .inr (.inl ⟨k, j, hf ((hι' k j).trans h)⟩)
    · exact .inr (.inr ⟨k, x, hf ((hgP k x).trans h)⟩)

end LevelSources

end SymplecticGeometry.Floer.BubbleLevelTree

end
