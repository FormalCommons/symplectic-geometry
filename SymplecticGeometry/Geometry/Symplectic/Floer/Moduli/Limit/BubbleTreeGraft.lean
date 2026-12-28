/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum

/-!
# Grafting rooted trees of bubble levels onto the levels of another

Given a rooted tree of bubble levels `T : BubbleLevelTree w₀`, a finite type `κ` of grafts, and
for each graft `k` a level `site k` of `T`, a point `pt k ∈ ℝ × ℝ` of the plane of that level and
a tree `S k : BubbleLevelTree (pt k)`, the grafted tree
`SymplecticGeometry.Floer.BubbleLevelTree.graft` has as levels those of `T` and those of all the
`S k`. The parents and bubbling points of the levels of `T` and of the levels of `S k` other than
its root are those they have in `T` and in `S k`; the root of `S k` becomes a new child of
`site k`, found at its point `pt k`. For the bubbling points of the children of a level to stay
distinct, the points of the grafts at one level are distinct and differ from the points `T.w b`
of the children `b` of that level in `T`. A finite set `P a` of points at each level `a`, with a
tree at each of them, is the case `κ = Σ a, P a`.

This is how the trees of a limit of pseudoholomorphic curves are merged, in the proof of
Theorem 5.3.1 of McDuff and Salamon, where the limit of a component found at a bubbling point of
another level becomes a tree hanging from that level: grafting only adds children, so the levels
of a grafted tree keep the children they had, and the spheres of the levels, their energies and
the stability of the constant levels pass to the grafted tree.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.graftParent`: the parent map of the grafted tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.graft`: the tree obtained by grafting the trees
  `S k` onto the levels `site k` of `T` at the points `pt k`.
* `SymplecticGeometry.Floer.BubbleLevelTree.graftEquiv`,
  `SymplecticGeometry.Floer.BubbleLevelTree.graftInl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.graftInr`: its levels are those of `T` and those of
  the `S k`; the lemmas on its root, parents and bubbling points are stated through these maps.
* `SymplecticGeometry.Floer.BubbleLevelTree.graftSphere`: the maps on the spheres of its levels
  given by maps `u` on those of `T` and `v k` on those of `S k`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.graft_parent_eq_some_graftInl_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.graft_parent_eq_some_graftInr_iff`: the children of a
  level of `T` in the grafted tree are its children in `T` and the roots of the trees grafted
  onto it; those of a level of `S k` are its children in `S k`.
* `SymplecticGeometry.Floer.BubbleLevelTree.wellFounded_graftParent`: no level of the grafted
  tree is its own ancestor.
* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_graftSphere`: the spheres of the grafted
  tree are attached when those of `T` and of every `S k` are, and the sphere of the root of
  `S k` takes at `∞` the value of the sphere of `site k` at `pt k`.
* `SymplecticGeometry.Floer.BubbleLevelTree.sum_graftSphere`: a sum over the spheres of the
  grafted tree is the sum over those of `T` plus the sums over those of the `S k`.
* `SymplecticGeometry.Floer.BubbleLevelTree.hasSameSpheres_graftSphere`: the non-constant spheres
  of the grafted tree are those of `T` together with those of the `S k`, with the same maps.
* `SymplecticGeometry.Floer.BubbleLevelTree.isFullSubtreeEmbedding_graftInr`: each grafted tree
  `S k` is a full subtree of the grafted tree (`IsFullSubtreeEmbedding`), hanging under `site k`.
* `SymplecticGeometry.Floer.BubbleLevelTree.forall_graftSphere_of_forall`: a property of the
  spheres of `T` and of every `S k` holds for the spheres of the grafted tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_graft_of_graftSphere_eq`: a level `x` of
  the grafted tree with a constant sphere has at least two children when this holds on every
  `S k` and at the level of `T` that is `x`, if there is one.
* `SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_graft_single_parent_eq_some`,
  `SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_graft_single_of_graftSphere_eq`: when
  at least two trees are grafted onto a single level at distinct points, that level has at least
  two children, whatever its sphere, and the previous result holds without a hypothesis on it.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Set
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} (T : BubbleLevelTree w₀) {κ : Type}
  (site : κ → T.ι) (pt : κ → ℝ × ℝ) (S : (k : κ) → BubbleLevelTree (pt k))

/-- **The parent map of a grafted tree** (`graft`), on the levels of `T` and of the trees `S k`: a
level of `T` keeps its parent, a level of `S k` other than its root keeps its parent, and the root
of `S k` has the parent `site k`. -/
def graftParent : T.ι ⊕ (Σ k, (S k).ι) → Option (T.ι ⊕ (Σ k, (S k).ι))
  | .inl i => (T.parent i).map .inl
  | .inr ⟨k, j⟩ => ((S k).parent j).elim (some (.inl (site k))) fun j' ↦ some (.inr ⟨k, j'⟩)

variable {T site pt S}

/-- A level of `T` keeps its parent under `graftParent`. -/
@[simp]
theorem graftParent_inl (i : T.ι) : graftParent T site pt S (.inl i) = (T.parent i).map .inl :=
  (rfl)

/-- A level `j` of a grafted tree `S k` keeps its parent in `S k` under `graftParent`; if `j` is
the root of `S k`, its parent is `site k`. -/
@[simp]
theorem graftParent_inr (k : κ) (j : (S k).ι) :
    graftParent T site pt S (.inr ⟨k, j⟩) =
      ((S k).parent j).elim (some (.inl (site k))) fun j' ↦ some (.inr ⟨k, j'⟩) :=
  (rfl)

/-- The root of a grafted tree `S k` has the parent `site k` under `graftParent`. -/
theorem graftParent_inr_root (k : κ) :
    graftParent T site pt S (.inr ⟨k, (S k).root⟩) = some (.inl (site k)) := by
  rw [graftParent_inr, parent_root, Option.elim_none]

/-- A level of a grafted tree `S k` with a parent in `S k` keeps it under `graftParent`. -/
theorem graftParent_inr_of_parent_eq_some {k : κ} {j j' : (S k).ι}
    (h : (S k).parent j = some j') :
    graftParent T site pt S (.inr ⟨k, j⟩) = some (.inr ⟨k, j'⟩) := by
  rw [graftParent_inr, h, Option.elim_some]

/-- Under `graftParent`, every level of a grafted tree `S k` has a parent. -/
theorem graftParent_inr_ne_none (k : κ) (j : (S k).ι) :
    graftParent T site pt S (.inr ⟨k, j⟩) ≠ none := by
  rw [graftParent_inr]
  cases (S k).parent j <;> simp

/-- **The children of a level of a grafted tree `S k`** under `graftParent` are its children in
`S k`. -/
theorem graftParent_eq_some_inr_iff {x : T.ι ⊕ (Σ k, (S k).ι)} {k : κ} {j : (S k).ι} :
    graftParent T site pt S x = some (.inr ⟨k, j⟩) ↔
      ∃ j', x = .inr ⟨k, j'⟩ ∧ (S k).parent j' = some j := by
  rcases x with i | ⟨k', j'⟩
  · simp [graftParent]
  · constructor
    · intro h
      cases hj : (S k').parent j' with
      | none => simp [graftParent, hj] at h
      | some j'' =>
        simp only [graftParent, hj, Option.elim_some, Option.some.injEq, Sum.inr.injEq,
          Sigma.mk.inj_iff] at h
        obtain ⟨rfl, h⟩ := h
        exact ⟨j', rfl, by rw [hj, eq_of_heq h]⟩
    · rintro ⟨j₁, hx, hj₁⟩
      obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective hx)
      obtain rfl := eq_of_heq hx
      exact graftParent_inr_of_parent_eq_some hj₁

/-- **The children of a level of `T`** under `graftParent` are its children in `T` and the roots
of the trees grafted onto it. -/
theorem graftParent_eq_some_inl_iff {x : T.ι ⊕ (Σ k, (S k).ι)} {a : T.ι} :
    graftParent T site pt S x = some (.inl a) ↔
      (∃ i, x = .inl i ∧ T.parent i = some a) ∨
        ∃ k, site k = a ∧ x = .inr ⟨k, (S k).root⟩ := by
  rcases x with i | ⟨k, j⟩
  · simp [graftParent]
  · constructor
    · intro h
      cases hj : (S k).parent j with
      | none =>
        simp only [graftParent, hj, Option.elim_none, Option.some.injEq, Sum.inl.injEq] at h
        exact .inr ⟨k, h, by rw [(S k).parent_eq_none_iff j |>.1 hj]⟩
      | some j' => simp [graftParent, hj] at h
    · rintro (⟨i, hx, -⟩ | ⟨k', rfl, hx⟩)
      · exact absurd hx Sum.inr_ne_inl
      · obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective hx)
        obtain rfl := eq_of_heq hx
        exact graftParent_inr_root k

/-- Every level of a grafted tree `S k` is accessible for the relation "is a child of" given by
`graftParent`. -/
private theorem acc_graftParent_inr (k : κ) (j : (S k).ι) :
    Acc (fun x y ↦ graftParent T site pt S x = some y) (.inr ⟨k, j⟩) := by
  induction j using (S k).wellFounded_parent.induction with
  | _ j ih =>
    refine ⟨_, fun x hx ↦ ?_⟩
    obtain ⟨j', rfl, hj'⟩ := graftParent_eq_some_inr_iff.1 hx
    exact ih j' hj'

/-- **The relation "is a child of" given by `graftParent` is well founded**, as those of `T` and
of every `S k` are. -/
theorem wellFounded_graftParent :
    WellFounded fun x y ↦ graftParent T site pt S x = some y := by
  refine ⟨fun x ↦ ?_⟩
  rcases x with a | ⟨k, j⟩
  · induction a using T.wellFounded_parent.induction with
    | _ a ih =>
      refine ⟨_, fun x hx ↦ ?_⟩
      rcases graftParent_eq_some_inl_iff.1 hx with ⟨i, rfl, hi⟩ | ⟨k, -, rfl⟩
      · exact ih i hi
      · exact acc_graftParent_inr k _
  · exact acc_graftParent_inr k j

variable (T site pt S) [Fintype κ]

/-- **The tree obtained by grafting trees onto the levels of a tree of bubble levels.** Its
levels are those of `T` and those of the trees `S k`; the root of `S k`, pinned at `pt k`, becomes
a child of the level `site k` of `T`, found at the point `pt k`, and every other level keeps its
parent and its bubbling point. The root is that of `T`. The hypotheses keep the bubbling points of
the children of a level distinct: two grafts at one level are at distinct points (`hpt`), and no
graft is at the point of a child of its level in `T` (`hw`).

Its levels are the sum `T.ι ⊕ Σ k, (S k).ι` (`graftEquiv`); the levels of `T` and of `S k` are
seen in it through `graftInl` and `graftInr`, and maps on the spheres of its levels are given by
`graftSphere`. -/
def graft (hpt : ∀ k k', site k = site k' → pt k = pt k' → k = k')
    (hw : ∀ k b, T.parent b = some (site k) → T.w b ≠ pt k) : BubbleLevelTree w₀ where
  ι := T.ι ⊕ (Σ k, (S k).ι)
  root := .inl T.root
  parent := graftParent T site pt S
  parent_eq_none_iff x := by
    rcases x with i | ⟨k, j⟩
    · simp
    · simpa using graftParent_inr_ne_none k j
  wellFounded_parent := wellFounded_graftParent
  w := Sum.elim T.w fun x ↦ (S x.1).w x.2
  w_root := T.w_root
  injOn_w x := by
    rcases x with a | ⟨k, j⟩
    · rintro y hy y' hy' h
      simp only [mem_ofPred_eq] at hy hy'
      rcases graftParent_eq_some_inl_iff.1 hy with ⟨i, rfl, hi⟩ | ⟨k, rfl, rfl⟩ <;>
        rcases graftParent_eq_some_inl_iff.1 hy' with ⟨i', rfl, hi'⟩ | ⟨k', hk', rfl⟩
      · rw [T.injOn_w a hi hi' h]
      · simp only [Sum.elim_inl, Sum.elim_inr, w_root] at h
        exact absurd h (hw k' i (hk' ▸ hi))
      · simp only [Sum.elim_inl, Sum.elim_inr, w_root] at h
        exact absurd h.symm (hw k i' hi')
      · simp only [Sum.elim_inr, w_root] at h
        obtain rfl := hpt k k' hk'.symm h
        rfl
    · rintro y hy y' hy' h
      simp only [mem_ofPred_eq] at hy hy'
      obtain ⟨j₁, rfl, hj₁⟩ := graftParent_eq_some_inr_iff.1 hy
      obtain ⟨j₂, rfl, hj₂⟩ := graftParent_eq_some_inr_iff.1 hy'
      rw [(S k).injOn_w j hj₁ hj₂ h]

variable (hpt : ∀ k k', site k = site k' → pt k = pt k' → k = k')
  (hw : ∀ k b, T.parent b = some (site k) → T.w b ≠ pt k)

/-- **The levels of the grafted tree** are the levels of `T` and those of the trees `S k`. -/
def graftEquiv : T.ι ⊕ (Σ k, (S k).ι) ≃ (T.graft site pt S hpt hw).ι :=
  Equiv.refl _

/-- A level of `T`, as a level of the grafted tree. -/
def graftInl (a : T.ι) : (T.graft site pt S hpt hw).ι :=
  T.graftEquiv site pt S hpt hw (.inl a)

/-- A level of the tree `S k`, as a level of the grafted tree. -/
def graftInr (k : κ) (j : (S k).ι) : (T.graft site pt S hpt hw).ι :=
  T.graftEquiv site pt S hpt hw (.inr ⟨k, j⟩)

@[simp]
theorem graftEquiv_inl (a : T.ι) :
    T.graftEquiv site pt S hpt hw (.inl a) = T.graftInl site pt S hpt hw a :=
  (rfl)

@[simp]
theorem graftEquiv_inr (k : κ) (j : (S k).ι) :
    T.graftEquiv site pt S hpt hw (.inr ⟨k, j⟩) = T.graftInr site pt S hpt hw k j :=
  (rfl)

@[simp]
theorem graftEquiv_symm_graftInl (a : T.ι) :
    (T.graftEquiv site pt S hpt hw).symm (T.graftInl site pt S hpt hw a) = .inl a :=
  (rfl)

@[simp]
theorem graftEquiv_symm_graftInr (k : κ) (j : (S k).ι) :
    (T.graftEquiv site pt S hpt hw).symm (T.graftInr site pt S hpt hw k j) = .inr ⟨k, j⟩ :=
  (rfl)

theorem graftInl_injective : Function.Injective (T.graftInl site pt S hpt hw) :=
  (T.graftEquiv site pt S hpt hw).injective.comp Sum.inl_injective

@[simp]
theorem graftInl_inj {a b : T.ι} :
    T.graftInl site pt S hpt hw a = T.graftInl site pt S hpt hw b ↔ a = b :=
  (T.graftInl_injective site pt S hpt hw).eq_iff

/-- Two levels of the trees `S k` are equal in the grafted tree exactly when they are levels of
the same tree `S k` and equal there. -/
@[simp]
theorem graftInr_inj {k k' : κ} {j : (S k).ι} {j' : (S k').ι} :
    T.graftInr site pt S hpt hw k j = T.graftInr site pt S hpt hw k' j' ↔ k = k' ∧ j ≍ j' := by
  rw [← graftEquiv_inr, ← graftEquiv_inr, Equiv.apply_eq_iff_eq, Sum.inr.injEq,
    Sigma.mk.inj_iff]

theorem graftInr_injective (k : κ) : Function.Injective (T.graftInr site pt S hpt hw k) :=
  fun _ _ h ↦ eq_of_heq ((T.graftInr_inj site pt S hpt hw).1 h).2

@[simp]
theorem graftInl_ne_graftInr (a : T.ι) (k : κ) (j : (S k).ι) :
    T.graftInl site pt S hpt hw a ≠ T.graftInr site pt S hpt hw k j := by
  rw [← graftEquiv_inl, ← graftEquiv_inr, Ne, Equiv.apply_eq_iff_eq]
  exact Sum.inl_ne_inr

@[simp]
theorem graftInr_ne_graftInl (k : κ) (j : (S k).ι) (a : T.ι) :
    T.graftInr site pt S hpt hw k j ≠ T.graftInl site pt S hpt hw a :=
  (T.graftInl_ne_graftInr site pt S hpt hw a k j).symm

variable {T site pt S hpt hw} in
/-- **Induction on the levels of a grafted tree**: a property holds on all of them when it holds
on the levels of `T` and on those of every tree `S k`. -/
@[elab_as_elim]
theorem graft_induction {motive : (T.graft site pt S hpt hw).ι → Prop}
    (inl : ∀ a, motive (T.graftInl site pt S hpt hw a))
    (inr : ∀ k j, motive (T.graftInr site pt S hpt hw k j)) (x : (T.graft site pt S hpt hw).ι) :
    motive x := by
  obtain ⟨a | ⟨k, j⟩, rfl⟩ := (T.graftEquiv site pt S hpt hw).surjective x
  · rw [graftEquiv_inl]
    exact inl a
  · rw [graftEquiv_inr]
    exact inr k j

/-- The root of the grafted tree is the root of `T`. -/
@[simp]
theorem graft_root : (T.graft site pt S hpt hw).root = T.graftInl site pt S hpt hw T.root :=
  (rfl)

/-- The parent map of the grafted tree is `graftParent`, through `graftEquiv`. -/
theorem graft_parent (x : T.ι ⊕ (Σ k, (S k).ι)) :
    (T.graft site pt S hpt hw).parent (T.graftEquiv site pt S hpt hw x) =
      (graftParent T site pt S x).map (T.graftEquiv site pt S hpt hw) :=
  Option.map_id'.symm

/-- A level of `T` keeps its parent in the grafted tree. -/
@[simp]
theorem graft_parent_graftInl (i : T.ι) :
    (T.graft site pt S hpt hw).parent (T.graftInl site pt S hpt hw i) =
      (T.parent i).map (T.graftInl site pt S hpt hw) := by
  rw [← graftEquiv_inl, graft_parent, graftParent_inl]
  cases T.parent i <;> simp

/-- A level `j` of a grafted tree `S k` keeps its parent in `S k` in the grafted tree; if `j` is
the root of `S k`, its parent is `site k`. -/
@[simp]
theorem graft_parent_graftInr (k : κ) (j : (S k).ι) :
    (T.graft site pt S hpt hw).parent (T.graftInr site pt S hpt hw k j) =
      ((S k).parent j).elim (some (T.graftInl site pt S hpt hw (site k)))
        fun j' ↦ some (T.graftInr site pt S hpt hw k j') := by
  rw [← graftEquiv_inr, graft_parent, graftParent_inr]
  cases (S k).parent j <;> simp

/-- The root of a grafted tree `S k` has the parent `site k` in the grafted tree. -/
theorem graft_parent_graftInr_root (k : κ) :
    (T.graft site pt S hpt hw).parent (T.graftInr site pt S hpt hw k (S k).root) =
      some (T.graftInl site pt S hpt hw (site k)) := by
  simp

variable {T site pt S hpt hw}

/-- A level of a grafted tree `S k` with a parent in `S k` keeps it in the grafted tree. -/
theorem graft_parent_graftInr_of_parent_eq_some {k : κ} {j j' : (S k).ι}
    (h : (S k).parent j = some j') :
    (T.graft site pt S hpt hw).parent (T.graftInr site pt S hpt hw k j) =
      some (T.graftInr site pt S hpt hw k j') := by
  simp [h]

/-- **The children of a level of `T`** in the grafted tree are its children in `T` and the roots
of the trees grafted onto it. -/
theorem graft_parent_eq_some_graftInl_iff {x : (T.graft site pt S hpt hw).ι} {a : T.ι} :
    (T.graft site pt S hpt hw).parent x = some (T.graftInl site pt S hpt hw a) ↔
      (∃ i, x = T.graftInl site pt S hpt hw i ∧ T.parent i = some a) ∨
        ∃ k, site k = a ∧ x = T.graftInr site pt S hpt hw k (S k).root := by
  obtain ⟨x, rfl⟩ := (T.graftEquiv site pt S hpt hw).surjective x
  rw [graft_parent, ← graftEquiv_inl, Option.map_eq_some_iff]
  simp only [Equiv.apply_eq_iff_eq, exists_eq_right, graftParent_eq_some_inl_iff,
    ← graftEquiv_inl, ← graftEquiv_inr]

/-- **The children of a level of a grafted tree `S k`** in the grafted tree are its children in
`S k`. -/
theorem graft_parent_eq_some_graftInr_iff {x : (T.graft site pt S hpt hw).ι} {k : κ}
    {j : (S k).ι} :
    (T.graft site pt S hpt hw).parent x = some (T.graftInr site pt S hpt hw k j) ↔
      ∃ j', x = T.graftInr site pt S hpt hw k j' ∧ (S k).parent j' = some j := by
  obtain ⟨x, rfl⟩ := (T.graftEquiv site pt S hpt hw).surjective x
  rw [graft_parent, ← graftEquiv_inr, Option.map_eq_some_iff]
  simp only [Equiv.apply_eq_iff_eq, exists_eq_right, graftParent_eq_some_inr_iff,
    ← graftEquiv_inr]

variable (T site pt S hpt hw)

/-- A level of `T` keeps its bubbling point in the grafted tree. -/
@[simp]
theorem graft_w_graftInl (i : T.ι) :
    (T.graft site pt S hpt hw).w (T.graftInl site pt S hpt hw i) = T.w i :=
  (rfl)

/-- A level of a grafted tree `S k` keeps its bubbling point in the grafted tree; that of the
root of `S k` is `pt k`. -/
@[simp]
theorem graft_w_graftInr (k : κ) (j : (S k).ι) :
    (T.graft site pt S hpt hw).w (T.graftInr site pt S hpt hw k j) = (S k).w j :=
  (rfl)

/-- **The roots of the trees grafted onto a level are children of it**: a level `a` of `T` has in
the grafted tree at least as many children as there are grafts at `a`. -/
theorem natCard_le_natCard_graft_parent_eq_some_inl (a : T.ι) :
    Nat.card {k // site k = a} ≤ Nat.card
      {b // (T.graft site pt S hpt hw).parent b = some (T.graftInl site pt S hpt hw a)} := by
  refine Nat.card_le_card_of_injective
    (fun k ↦ ⟨T.graftInr site pt S hpt hw k.val (S k.val).root, by
      rw [graft_parent_graftInr_root, k.property]⟩)
    fun k k' h ↦ ?_
  exact Subtype.ext ((T.graftInr_inj site pt S hpt hw).1 (congrArg Subtype.val h)).1

/-- **A level of `T` keeps its children**: it has in the grafted tree at least as many children
as in `T`. -/
theorem natCard_parent_eq_some_le_natCard_graft (a : T.ι) :
    Nat.card {b // T.parent b = some a} ≤ Nat.card
      {b // (T.graft site pt S hpt hw).parent b = some (T.graftInl site pt S hpt hw a)} :=
  Nat.card_le_card_of_injective _ <| Subtype.coind_injective
    (f := fun b : {b // T.parent b = some a} ↦ T.graftInl site pt S hpt hw b.val)
    (fun b ↦ by rw [graft_parent_graftInl, b.property, Option.map_some])
    fun _ _ h ↦ Subtype.ext (T.graftInl_injective site pt S hpt hw h)

/-- **A level of a grafted tree `S k` keeps its children**: it has in the grafted tree at least as
many children as in `S k`. -/
theorem natCard_parent_eq_some_le_natCard_graft_inr (k : κ) (j : (S k).ι) :
    Nat.card {b // (S k).parent b = some j} ≤ Nat.card
      {b // (T.graft site pt S hpt hw).parent b = some (T.graftInr site pt S hpt hw k j)} :=
  Nat.card_le_card_of_injective _ <| Subtype.coind_injective
    (f := fun b : {b // (S k).parent b = some j} ↦ T.graftInr site pt S hpt hw k b.val)
    (fun b ↦ graft_parent_graftInr_of_parent_eq_some b.property)
    fun _ _ h ↦ Subtype.ext (T.graftInr_injective site pt S hpt hw k h)

section Sphere

variable {T site pt S hpt hw} {M : Type*}

/-- **The spheres of the levels of a grafted tree**, given maps `u a` on the spheres of the levels
`a` of `T` and `v k j` on those of the levels `j` of each grafted tree `S k`. -/
def graftSphere (u : T.ι → OnePoint ℂ → M) (v : (k : κ) → (S k).ι → OnePoint ℂ → M) :
    (T.graft site pt S hpt hw).ι → OnePoint ℂ → M :=
  Sum.elim u (fun x ↦ v x.1 x.2) ∘ (T.graftEquiv site pt S hpt hw).symm

theorem graftSphere_def (u : T.ι → OnePoint ℂ → M) (v : (k : κ) → (S k).ι → OnePoint ℂ → M) :
    (graftSphere u v : (T.graft site pt S hpt hw).ι → OnePoint ℂ → M) =
      Sum.elim u (fun x ↦ v x.1 x.2) ∘ (T.graftEquiv site pt S hpt hw).symm :=
  (rfl)

/-- The sphere of a level of `T` in the grafted tree is its sphere `u a`. -/
@[simp]
theorem graftSphere_graftInl (u : T.ι → OnePoint ℂ → M)
    (v : (k : κ) → (S k).ι → OnePoint ℂ → M) (a : T.ι) :
    graftSphere u v (T.graftInl site pt S hpt hw a) = u a := by
  simp [graftSphere_def]

/-- The sphere of a level of a grafted tree `S k` in the grafted tree is its sphere `v k j`. -/
@[simp]
theorem graftSphere_graftInr (u : T.ι → OnePoint ℂ → M)
    (v : (k : κ) → (S k).ι → OnePoint ℂ → M) (k : κ) (j : (S k).ι) :
    graftSphere u v (T.graftInr site pt S hpt hw k j) = v k j := by
  simp [graftSphere_def]

/-- **The spheres of a grafted tree are attached** when those of `T` and of every grafted tree
`S k` are, and the sphere of the root of each `S k` takes at `∞` the value of the sphere of the
level `site k` at the point `pt k`. -/
theorem isAttached_graftSphere {u : T.ι → OnePoint ℂ → M}
    {v : (k : κ) → (S k).ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hv : ∀ k, (S k).IsAttached (v k))
    (hroot : ∀ k, v k (S k).root ∞ = u (site k) (equivRealProdCLM.symm (pt k) : ℂ)) :
    (T.graft site pt S hpt hw).IsAttached (graftSphere u v) := by
  refine isAttached_iff.2 fun x y hxy ↦ ?_
  induction y using graft_induction with
  | inl a =>
    rcases graft_parent_eq_some_graftInl_iff.1 hxy with ⟨i, rfl, hi⟩ | ⟨k, rfl, rfl⟩
    · simpa using hu.apply_infty hi
    · simpa using hroot k
  | inr k j =>
    obtain ⟨j', rfl, hj'⟩ := graft_parent_eq_some_graftInr_iff.1 hxy
    simpa using (hv k).apply_infty hj'

/-- **A sum over the spheres of a grafted tree** is the sum over the spheres of `T` plus the sums
over the spheres of the grafted trees `S k`; so the energies of the spheres add up. It holds for
any `Fintype` instance on the levels of the grafted tree. -/
theorem sum_graftSphere {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β)
    (u : T.ι → OnePoint ℂ → M) (v : (k : κ) → (S k).ι → OnePoint ℂ → M)
    {_ : Fintype (T.graft site pt S hpt hw).ι} :
    ∑ x : (T.graft site pt S hpt hw).ι, f (graftSphere u v x) =
      ∑ a, f (u a) + ∑ k, ∑ j, f (v k j) := by
  rw [← Fintype.sum_equiv (T.graftEquiv site pt S hpt hw)
    (Sum.elim (fun a ↦ f (u a)) fun x ↦ f (v x.1 x.2)) (fun x ↦ f (graftSphere u v x))
    (by rintro (a | ⟨k, j⟩) <;> simp), Fintype.sum_sum_type, Fintype.sum_sigma]
  simp

/-- **The non-constant spheres of a grafted tree** are those of `T` together with those of the
grafted trees `S k`, with the same maps (`HasSameSpheres`). -/
theorem hasSameSpheres_graftSphere (u : T.ι → OnePoint ℂ → M)
    (v : (k : κ) → (S k).ι → OnePoint ℂ → M) :
    HasSameSpheres (graftSphere u v : (T.graft site pt S hpt hw).ι → OnePoint ℂ → M)
      (Sum.elim u (Sigma.uncurry v)) := by
  rw [graftSphere_def]
  exact hasSameSpheres_comp_equiv _ _

/-- **Grafting keeps constant levels stable**: if every level of every grafted tree `S k` with
a constant sphere has at least two children, so has a level `x` of the grafted tree with a
constant sphere, provided that this holds for the level of `T` that is `x`, if there is one;
grafting only adds children. -/
theorem two_le_natCard_graft_of_graftSphere_eq {u : T.ι → OnePoint ℂ → M}
    {v : (k : κ) → (S k).ι → OnePoint ℂ → M} (x : (T.graft site pt S hpt hw).ι)
    (hT : ∀ a, T.graftInl site pt S hpt hw a = x → (∀ z z', u a z = u a z') →
      2 ≤ Nat.card {b // T.parent b = some a})
    (hS : ∀ k, (S k).IsStable (v k))
    (hx : ∀ z z', graftSphere u v x z = graftSphere u v x z') :
    2 ≤ Nat.card {b // (T.graft site pt S hpt hw).parent b = some x} := by
  induction x using graft_induction with
  | inl a =>
    exact (hT a rfl (by simpa using hx)).trans
      (natCard_parent_eq_some_le_natCard_graft T site pt S hpt hw a)
  | inr k j =>
    exact ((hS k).two_le_natCard j (by simpa using hx)).trans
      (natCard_parent_eq_some_le_natCard_graft_inr T site pt S hpt hw k j)

/-- **A property of every sphere passes to the spheres of the grafted tree**: if it holds for
each sphere `u a` of a level of `T` and each sphere `v k j` of a level of a grafted tree `S k`,
it holds for each sphere `graftSphere u v x`. -/
theorem forall_graftSphere_of_forall {P : (OnePoint ℂ → M) → Prop} {u : T.ι → OnePoint ℂ → M}
    {v : (k : κ) → (S k).ι → OnePoint ℂ → M} (hu : ∀ a, P (u a)) (hv : ∀ k j, P (v k j))
    (x : (T.graft site pt S hpt hw).ι) : P (graftSphere u v x) := by
  induction x using graft_induction with
  | inl a => simpa using hu a
  | inr k j => simpa using hv k j

/-- **A grafted tree `S k` is a full subtree of the grafted tree**: through `graftInr k`, the
levels of `S k` keep their parents and their spheres `v k`, those other than the root keep
their bubbling points, and the children in the grafted tree of the image of a level of `S k`
are the images of its children there. The image of the root of `S k` hangs under `site k`
(`graft_parent_graftInr_root`) at the point `pt k` (`(S k).w_root` with `graft_w_graftInr`). -/
theorem isFullSubtreeEmbedding_graftInr (u : T.ι → OnePoint ℂ → M)
    (v : (k : κ) → (S k).ι → OnePoint ℂ → M) (k : κ) :
    (T.graft site pt S hpt hw).IsFullSubtreeEmbedding (graftSphere u v) (S k) (v k)
      ⟨T.graftInr site pt S hpt hw k, T.graftInr_injective site pt S hpt hw k⟩ where
  parent_eq _ _ h := graft_parent_graftInr_of_parent_eq_some h
  exists_eq_of_parent_eq_some _ _ h := by
    obtain ⟨j', rfl, hj'⟩ := graft_parent_eq_some_graftInr_iff.1 h
    exact ⟨j', hj', rfl⟩
  w_eq j _ := graft_w_graftInr T site pt S hpt hw k j
  sphere_eq := graftSphere_graftInr u v k

end Sphere

/-- **The junction of several trees under one level**: when at least two trees are grafted, at
distinct points, onto the tree with a single level, that level has at least two children. With a
constant sphere at a point `m` on that level, the spheres of the grafted tree are attached
(`isAttached_graftSphere`, `isAttached_const`) when those of the grafted trees are and their roots
all take the value `m` at `∞`. -/
theorem two_le_natCard_graft_single_parent_eq_some {pt : κ → ℝ × ℝ}
    {S : (k : κ) → BubbleLevelTree (pt k)} (hκ : 2 ≤ Nat.card κ) (hpt : pt.Injective) :
    2 ≤ Nat.card {b // ((single w₀).graft (fun _ ↦ ()) pt S (fun _ _ _ h ↦ hpt h)
      (fun _ _ h ↦ nomatch h)).parent b = some ((single w₀).graftInl (fun _ ↦ ()) pt S
        (fun _ _ _ h ↦ hpt h) (fun _ _ h ↦ nomatch h) ())} :=
  hκ.trans <| (Nat.card_congr (Equiv.subtypeUnivEquiv
    (p := fun k : κ ↦ (fun _ ↦ ()) k = ()) fun _ ↦ rfl)).ge.trans <|
    natCard_le_natCard_graft_parent_eq_some_inl (single w₀) (fun _ ↦ ()) pt S _ _ ()

/-- **Grafting several trees onto a single level keeps constant levels stable**: when at least
two trees are grafted, at distinct points, onto the tree with a single level, every level of the
grafted tree with a constant sphere has at least two children, provided that this holds on every
grafted tree. -/
theorem two_le_natCard_graft_single_of_graftSphere_eq {M : Type*} {pt : κ → ℝ × ℝ}
    {S : (k : κ) → BubbleLevelTree (pt k)} (hκ : 2 ≤ Nat.card κ) (hpt : pt.Injective)
    {u : (single w₀).ι → OnePoint ℂ → M} {v : (k : κ) → (S k).ι → OnePoint ℂ → M}
    (hS : ∀ k, (S k).IsStable (v k))
    (x : ((single w₀).graft (fun _ ↦ ()) pt S (fun _ _ _ h ↦ hpt h)
      (fun _ _ h ↦ nomatch h)).ι)
    (hx : ∀ z z', graftSphere u v x z = graftSphere u v x z') :
    2 ≤ Nat.card {b // ((single w₀).graft (fun _ ↦ ()) pt S (fun _ _ _ h ↦ hpt h)
      (fun _ _ h ↦ nomatch h)).parent b = some x} := by
  induction x using graft_induction with
  | inl a => exact two_le_natCard_graft_single_parent_eq_some hκ hpt
  | inr k j =>
    exact ((hS k).two_le_natCard j (by simpa using hx)).trans
      (natCard_parent_eq_some_le_natCard_graft_inr _ _ _ _ _ _ k j)

end SymplecticGeometry.Floer.BubbleLevelTree

end
