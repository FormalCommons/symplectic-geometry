/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ReplaceLeavesEmbedding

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
  leaf of a tree `P k` of rescaled differences (`IsRescalingTree`), sitting at a level `level k`
  of `T`, of points from a given set `Z (level k)` of sequences, mapped into `R` by `ιP k` as
  `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsMap` says: below the image of
  `level k` when it is in `D`, at the root of `R` otherwise, with its bubbling points away from
  the root of `R`. The centres of the root of `P k` tend to its base point.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevel`: a level of a tree `R` that is
  the image of a level other than a leaf of a tree of rescaled differences, mapped into `R` as
  `SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsMap` says, whose points all come from
  one source. It is the third case of `LevelSources` for one level of `R`, without the level of
  `T` below which the tree sits and without the bubbling points.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.exists_comap`: such an account passes
  to a tree `R'` along an injection `f` into `R` that keeps parents and the bubbling points away
  from the root and whose range has every level but the root, as the contraction
  `SymplecticGeometry.Floer.BubbleLevelTree.exists_root_contraction` gives; only the levels of `D`
  sent to a level outside the range of `f` are lost. Its proof is the contraction step of
  `BubbleLevelTree.exists_isStableAttached_hasSameSpheres_of_isLevelData_isNeckData`
  (`BubbleTreeHang/Contract.lean`), with the parents of the trees of rescaled differences kept.
* `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.isConstRescaledLevel_ιP`: each level of
  `R` that an account gives as a level of a tree of rescaled differences satisfies
  `IsConstRescaledLevel`, with its points in `Z c` for one level `c` of `T`. Such a level stays
  one along a further
  subsequence (`IsConstRescaledLevel.comp_strictMono`), with its points read along a subsequence
  (`IsConstRescaledLevel.of_comp`), and along an embedding that keeps parents and spheres
  (`IsConstRescaledLevel.map_isLevelMap`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Function Set

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ w₁ : ℝ × ℝ} {M : Type*}

open Classical in
/-- **Where each level of a tree `R` with spheres `U` comes from.** Given a tree `T` with
spheres `u`, trees `S k` embedded in `R` by `ι k`, a reindexing `φ` and, for each level `c` of
`T`, a set `Z c` of sequences of points, the data of a set `D` of levels of `T` embedded in `R`
by `ιT` with their spheres, and of trees `P k` of rescaled differences along `φ`
(`IsRescalingTree`), each at a level `level k` of `T`, of points `zP k i` of `Z (level k)`, the
centres of its root tending to its base point `wP k`,
whose levels other than their leaves go into `R` by `ιP k` as `IsConstLevelsMap` says: below the
image of `level k` when it is in `D`, at the root of `R` otherwise, with the constant sphere at
`m k`, and with the bubbling points of `P k` away from the root of `R`; such that every level of
`R` is `ιT c`, `ι k j` or `ιP k x`. -/
structure LevelSources (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (T : BubbleLevelTree w₁) (u : T.ι → OnePoint ℂ → M) {κ : Type*} {wS : κ → ℝ × ℝ}
    (S : ∀ k, BubbleLevelTree (wS k)) (ι : ∀ k, (S k).ι ↪ R.ι) (φ : ℕ → ℕ)
    (Z : T.ι → Set (ℕ → ℝ × ℝ)) where
  /-- The levels of `T` that are levels of `R`. -/
  D : Set T.ι
  /-- Where the levels of `D` go in `R`. -/
  ιT : D ↪ R.ι
  /-- A level of `D` keeps its sphere in `R`. -/
  sphere_ιT : ∀ c, U (ιT c) = u c
  /-- The index type of the trees of rescaled differences. -/
  κP : Type
  /-- The base points of the trees of rescaled differences, the limits of the centres of their
  roots. -/
  wP : κP → ℝ × ℝ
  /-- The trees of rescaled differences. -/
  P : ∀ k, BubbleLevelTree (wP k)
  /-- The level of `T` at which the tree `P k` sits. -/
  level : κP → T.ι
  /-- The index types of their leaves. -/
  mP : κP → Type
  /-- The leaves of the trees `P k`. -/
  eP : ∀ k, mP k ↪ (P k).ι
  /-- The points whose rescaled differences the trees `P k` describe. -/
  zP : ∀ k, mP k → ℕ → ℝ × ℝ
  /-- The points of `P k` are sequences of `Z` at the level of `P k`. -/
  zP_mem : ∀ k i, zP k i ∈ Z (level k)
  /-- The centres of the levels of the trees `P k`. -/
  cP : ∀ k, (P k).ι → ℕ → ℝ × ℝ
  /-- The scales of the levels of the trees `P k`. -/
  εP : ∀ k, (P k).ι → ℕ → ℝ
  /-- Each `P k` is a tree of rescaled differences of its points along `φ`, the centres of its
  root tending to its base point `wP k`. -/
  isRescalingTree : ∀ k, (P k).IsRescalingTree (zP k) (wP k) φ (eP k) (cP k) (εP k)
  /-- Where the levels of the trees `P k` other than their leaves go in `R`. -/
  ιP : ∀ k, {x // x ∉ range (eP k)} → R.ι
  /-- The value of the constant spheres of the images of the levels of `P k`. -/
  m : κP → M
  /-- The levels of `P k` other than its leaves go into `R` injectively, with their parents and
  the constant sphere at `m k`, below the image of `level k` when it is in `D`, and at the root
  of `R` otherwise. -/
  isConstLevelsMap : ∀ k, R.IsConstLevelsMap U (P k) (eP k)
    (if h : level k ∈ D then some (ιT ⟨level k, h⟩) else none) (m k) (ιP k)
  /-- The image of a level of `P k` other than the root of `R` has the bubbling point of that
  level. -/
  w_eq : ∀ k x, R.parent (ιP k x) ≠ none → R.w (ιP k x) = (P k).w x.val
  /-- Every level of `R` comes from `D`, from some `S k` or from some `P k`. -/
  exists_eq : ∀ X, (∃ c, ιT c = X) ∨ (∃ k j, ι k j = X) ∨ ∃ k x, ιP k x = X

namespace LevelSources

variable {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {T : BubbleLevelTree w₁}
  {u : T.ι → OnePoint ℂ → M} {κ : Type*} {wS : κ → ℝ × ℝ} {S : ∀ k, BubbleLevelTree (wS k)}
  {ι : ∀ k, (S k).ι ↪ R.ι} {φ : ℕ → ℕ} {Z : T.ι → Set (ℕ → ℝ × ℝ)}

/-- **Where the levels come from, along a contraction.** Let `f` be an injection from the levels
of a tree `R'` into those of `R`, whose range has every level but the root, such that a level
of `R'` is a child of another exactly when their images are, and that keeps the bubbling points
of the levels other than the root of `R'`, as `exists_root_contraction` gives. Let no image of a
level of a tree `P k` be the root of `R`, and let the trees `S k` embed in `R'` by `ι' k`, over
their embeddings in `R`. Then the account `C` of the levels of `R` passes to one of the levels of
`R'`, with the spheres `U ∘ f` and the trees `S k` embedded by `ι'`, and a level of `T` that `C`
has and the new account has not goes to a level of `R` outside the range of `f`. -/
theorem exists_comap (C : R.LevelSources U T u S ι φ Z) {w₂ : ℝ × ℝ} {R' : BubbleLevelTree w₂}
    {f : R'.ι → R.ι} (hf : Injective f) (hrange : ∀ X, X ≠ R.root → X ∈ range f)
    (hpar : ∀ b b', R'.parent b = some b' ↔ R.parent (f b) = some (f b'))
    (hw : ∀ b, b ≠ R'.root → R'.w b = R.w (f b))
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
  -- The level of each tree of rescaled differences is a level of `D`, as its root has a parent.
  have hD (k) : C.level k ∈ C.D := by
    by_contra h
    obtain ⟨x, hx⟩ : ∃ x : {x // x ∉ range (C.eP k)}, (C.P k).parent x.val = none :=
      ⟨⟨(C.P k).root, fun ⟨b, hb⟩ ↦ (C.isRescalingTree k).apply_ne_root b hb⟩, (C.P k).parent_root⟩
    exact hP k x (by rw [(C.isConstLevelsMap k).parent_eq_of_parent_eq_none x hx, dite_eq_right h])
  refine ⟨{
    D := D', ιT := ⟨gT, hgT'⟩
    sphere_ιT := fun c ↦ (congrArg U (hgT c)).trans (C.sphere_ιT _)
    κP := C.κP, wP := C.wP, P := C.P, level := C.level, mP := C.mP, eP := C.eP
    zP := C.zP, zP_mem := C.zP_mem, cP := C.cP, εP := C.εP
    isRescalingTree := C.isRescalingTree, ιP := gP, m := C.m
    isConstLevelsMap := fun k ↦ ⟨fun x x' h ↦ (C.isConstLevelsMap k).injective
        (by rw [← hgP, ← hgP, h]), fun x hx ↦ ?_,
      fun x x' hx ↦ (hpar _ _).2 (by
        rw [hgP, hgP]; exact (C.isConstLevelsMap k).parent_eq_of_parent_eq_some x x' hx),
      fun x ↦ (congrArg U (hgP k x)).trans ((C.isConstLevelsMap k).sphere_eq x)⟩
    w_eq := fun k x hx ↦ by
      rw [hw _ fun h ↦ hx (by rw [h, parent_root]), hgP]
      exact C.w_eq k x (hP k x)
    exists_eq := fun X ↦ ?_ }, fun c hc hc' h ↦ hc' ⟨hc, h⟩⟩
  · have h₀ := (C.isConstLevelsMap k).parent_eq_of_parent_eq_none x hx
    rw [dite_eq_left (hD k)] at h₀
    split_ifs with h
    · exact (hpar _ _).2 ((congrArg R.parent (hgP k x)).trans (h₀.trans
        (congrArg some (hgT ⟨C.level k, h⟩).symm)))
    · cases hb : R'.parent (gP k x) with
      | none => rfl
      | some b' =>
        refine absurd ⟨hD k, b', Option.some_injective _ ?_⟩ h
        rw [← h₀, ← hgP k x]
        exact ((hpar _ _).1 hb).symm
  · rcases C.exists_eq (f X) with ⟨c, h⟩ | ⟨k, j, h⟩ | ⟨k, x, h⟩
    · exact .inl ⟨⟨c, c.property, X, h.symm⟩, hf ((hgT _).trans h)⟩
    · exact .inr (.inl ⟨k, j, hf ((hι' k j).trans h)⟩)
    · exact .inr (.inr ⟨k, x, hf ((hgP k x).trans h)⟩)

end LevelSources

/-! ### Constant levels of trees of rescaled differences -/

/-- **A constant level of a tree of rescaled differences.** A level `X` of a tree `R` with
spheres `U` is the image of a level other than a leaf of a tree `Q` of rescaled differences
(`IsRescalingTree`) along `φ`, under a map of these levels into `R` as `IsConstLevelsMap` says,
below some level or at the root of `R`, with a constant sphere; and every point of `Q` satisfies
`Y s` for one source `s`, the same for all the points of `Q`. -/
def IsConstRescaledLevel (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M) (φ : ℕ → ℕ)
    {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (X : R.ι) : Prop :=
  ∃ (s : σ) (wQ : ℝ × ℝ) (Q : BubbleLevelTree wQ) (τ : Type) (eQ : τ ↪ Q.ι)
    (zQ : τ → ℕ → ℝ × ℝ) (cQ : Q.ι → ℕ → ℝ × ℝ) (εQ : Q.ι → ℕ → ℝ)
    (ιQ : {x // x ∉ range eQ} → R.ι) (B : Option R.ι) (m : M),
    Q.IsRescalingTree zQ wQ φ eQ cQ εQ ∧ (∀ i, Y s (zQ i)) ∧ R.IsConstLevelsMap U Q eQ B m ιQ ∧
      X ∈ range ιQ

theorem isConstRescaledLevel_def (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
    (φ : ℕ → ℕ) {σ : Type*} (Y : σ → (ℕ → ℝ × ℝ) → Prop) (X : R.ι) :
    R.IsConstRescaledLevel U φ Y X ↔
      ∃ (s : σ) (wQ : ℝ × ℝ) (Q : BubbleLevelTree wQ) (τ : Type) (eQ : τ ↪ Q.ι)
        (zQ : τ → ℕ → ℝ × ℝ) (cQ : Q.ι → ℕ → ℝ × ℝ) (εQ : Q.ι → ℕ → ℝ)
        (ιQ : {x // x ∉ range eQ} → R.ι) (B : Option R.ι) (m : M),
        Q.IsRescalingTree zQ wQ φ eQ cQ εQ ∧ (∀ i, Y s (zQ i)) ∧
          R.IsConstLevelsMap U Q eQ B m ιQ ∧ X ∈ range ιQ :=
  Iff.rfl

variable {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {φ : ℕ → ℕ} {σ : Type*}
  {Y : σ → (ℕ → ℝ × ℝ) → Prop}

/-- The image of a level other than a leaf of a tree of rescaled differences along `φ`, whose
points all satisfy `Y s`, under a map as `IsConstLevelsMap` says, is a constant level of a tree
of rescaled differences. -/
theorem IsConstLevelsMap.isConstRescaledLevel {wQ : ℝ × ℝ} {Q : BubbleLevelTree wQ} {τ : Type}
    {eQ : τ ↪ Q.ι} {B : Option R.ι} {m : M} {ιQ : {x // x ∉ range eQ} → R.ι}
    (h : R.IsConstLevelsMap U Q eQ B m ιQ) {zQ : τ → ℕ → ℝ × ℝ} {cQ : Q.ι → ℕ → ℝ × ℝ}
    {εQ : Q.ι → ℕ → ℝ} (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ) {s : σ}
    (hY : ∀ i, Y s (zQ i)) (x : {x // x ∉ range eQ}) :
    R.IsConstRescaledLevel U φ Y (ιQ x) :=
  (isConstRescaledLevel_def ..).2 ⟨s, wQ, Q, τ, eQ, zQ, cQ, εQ, ιQ, B, m, hQ, hY, h, x, rfl⟩

/-- Each image `C.ιP k x` of a level of a tree of rescaled differences of an account `C` of the
levels of `R` is a constant level of a tree of rescaled differences along `φ`, whose points lie
in `Z c` for one level `c` of `T`. -/
theorem LevelSources.isConstRescaledLevel_ιP {T : BubbleLevelTree w₁}
    {u : T.ι → OnePoint ℂ → M} {κ : Type*} {wS : κ → ℝ × ℝ} {S : ∀ k, BubbleLevelTree (wS k)}
    {ι : ∀ k, (S k).ι ↪ R.ι} {Z : T.ι → Set (ℕ → ℝ × ℝ)} (C : R.LevelSources U T u S ι φ Z)
    (k : C.κP) (x : {x // x ∉ range (C.eP k)}) :
    R.IsConstRescaledLevel U φ (fun c z ↦ z ∈ Z c) (C.ιP k x) :=
  (C.isConstLevelsMap k).isConstRescaledLevel (Y := fun c z ↦ z ∈ Z c) (C.isRescalingTree k)
    (C.zP_mem k) x

namespace IsConstRescaledLevel

variable {X : R.ι}

/-- **Along a further subsequence.** A constant level of a tree of rescaled differences along `φ`
is one along `φ ∘ ψ`, for a strictly increasing `ψ`. -/
theorem comp_strictMono (h : R.IsConstRescaledLevel U φ Y X) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    R.IsConstRescaledLevel U (φ ∘ ψ) Y X := by
  obtain ⟨s, _, _, _, _, _, _, _, _, _, _, hQ, hY, hι, x, rfl⟩ :=
    (isConstRescaledLevel_def ..).1 h
  exact hι.isConstRescaledLevel (hQ.comp_strictMono hψ) hY x

/-- **Points of a subsequence.** If the points that the sources `Y s` allow are sequences
`z' ∘ φ₀`, for points `z'` that the sources `Y' (f s)` allow and an injective `φ₀`, then a
constant level of a tree of rescaled differences along `φ` with points from `Y` is one along
`φ₀ ∘ φ` with points from `Y'` (`IsRescalingTree.of_comp`). -/
theorem of_comp (h : R.IsConstRescaledLevel U φ Y X) {φ₀ : ℕ → ℕ} (hφ₀ : Injective φ₀)
    {σ' : Type*} {Y' : σ' → (ℕ → ℝ × ℝ) → Prop} (f : σ → σ')
    (hY : ∀ s z, Y s z → ∃ z', z = (fun ν ↦ z' (φ₀ ν)) ∧ Y' (f s) z') :
    R.IsConstRescaledLevel U (φ₀ ∘ φ) Y' X := by
  obtain ⟨s, _, _, _, _, zQ, _, _, _, _, _, hQ, hz, hι, x, rfl⟩ :=
    (isConstRescaledLevel_def ..).1 h
  choose z' hz' hY' using fun i ↦ hY s _ (hz i)
  obtain rfl : zQ = fun i ν ↦ z' i (φ₀ ν) := funext hz'
  exact hι.isConstRescaledLevel (hQ.of_comp hφ₀) hY' x

/-- **Along a map of levels.** A constant level of a tree of rescaled differences in `R₁` goes to
one in `R` under an embedding of `R₁` into `R` that keeps parents and spheres (`IsLevelMap`). -/
theorem map_isLevelMap {w₁ : ℝ × ℝ} {R₁ : BubbleLevelTree w₁} {U₁ : R₁.ι → OnePoint ℂ → M}
    {ι : R₁.ι ↪ R.ι} (hι : R.IsLevelMap U R₁ U₁ ι) {X : R₁.ι}
    (h : R₁.IsConstRescaledLevel U₁ φ Y X) : R.IsConstRescaledLevel U φ Y (ι X) := by
  obtain ⟨s, _, _, _, _, _, _, _, _, _, _, hQ, hY, hc, x, rfl⟩ :=
    (isConstRescaledLevel_def ..).1 h
  obtain ⟨B, hB⟩ := hc.exists_map_isLevelMap hι
  exact hB.isConstRescaledLevel hQ hY x

end IsConstRescaledLevel

end SymplecticGeometry.Floer.BubbleLevelTree

end
