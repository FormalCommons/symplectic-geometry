/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Basic

/-!
# Hanging trees of spheres on several levels of a tree, along one subsequence

Let `T : BubbleLevelTree w₀` carry attached spheres `u`. Each `b` of a finite type `s` comes with
a level `l b` of `T`, points `y b ν` of the plane of `l b` with `y b ν → q b`, where `q b` is not
the bubbling point of a child of `l b`, and a tree `S b : BubbleLevelTree 0` with attached spheres
whose root sphere takes at `∞` the value of `u (l b)` at `q b`. For each `ν`, the points `y b ν`
of the `b` on one level are pairwise distinct.

`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels` hangs
all the trees `S b` on their levels `l b` at once, along one subsequence: the conclusion is that
of `SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_graft`, which hangs
trees on a single level, with `l b` in place of that level, and with the levels that are no
`l b` in place of the levels other than it.

The proof is an induction on the number of elements of `s`; with no trees to hang, `T` itself
does. Otherwise the trees on one level are hung by the one-level theorem, and the others, by
induction, on the tree that it returns, whose levels contain those of `T` with their parents,
bubbling points and spheres, and whose levels other than the one just used have no new children.
The trees of rescaled differences of the first step are passed to the later subsequence by
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.comp_strictMono`, and those of the
induction to the composed subsequence by
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.of_comp`; both are reindexed by
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.comp_equiv`. The embeddings of their
constant levels are moved to the final tree by
`SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding.exists_map_equiv`.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsLevelData`: these data of the points `y b` on the
  levels `l b`, with the values `v b` of the spheres there at `q b`; it is kept along a
  reindexing that tends to `∞` (`IsLevelData.comp`).

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels`: the
  trees `S b` hung on the levels `l b` of `T` at the limits of the points `y b`.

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

/-- **Points on levels of a tree.** Each `b` of `s` lies on the level `l b` of `T`: for each `ν`,
two distinct `b` on one level have distinct points `y b ν`; the points `y b ν` tend to `q b`, which
is the bubbling point of no child of `l b`; and `v b` is the value of the sphere `U (l b)` at
`q b`. -/
structure IsLevelData (T : BubbleLevelTree w₀) (U : T.ι → OnePoint ℂ → X) {s : Type*}
    (l : s → T.ι) (y : s → ℕ → ℝ × ℝ) (q : s → ℝ × ℝ) (v : s → X) : Prop where
  injective : ∀ ν b b', l b = l b' → y b ν = y b' ν → b = b'
  tendsto : ∀ b, Tendsto (y b) atTop (𝓝 (q b))
  w_ne : ∀ b j, T.parent j = some (l b) → T.w j ≠ q b
  value : ∀ b, v b = U (l b) (equivRealProdCLM.symm (q b) : ℂ)

/-- Level data stay level data along a reindexing `ψ` that tends to `∞`. -/
theorem IsLevelData.comp {s : Type*} {l : s → T.ι} {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ}
    {v : s → X} (h : T.IsLevelData U l y q v) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    T.IsLevelData U l (fun b ν ↦ y b (ψ ν)) q v where
  injective ν := h.injective (ψ ν)
  tendsto b := (h.tendsto b).comp hψ
  w_ne := h.w_ne
  value := h.value

end Data

/-- **Trees of spheres hung on several levels of a tree, along one subsequence.** Let `T` carry
attached spheres `u`, and let each `b` of a finite type `s` come with a level `l b` of `T`, points
`y b ν → q b` such that for each `ν` two distinct `b` on one level have distinct points, where
`q b` is the bubbling point of no child of `l b`, and a tree `S b` with attached spheres `V b`
whose root sphere takes at `∞` the value of `u (l b)` at `q b` (`IsLevelData`).

Then along a subsequence `φ` there are a tree `R` with spheres `U`, and embeddings `ιT` of the
levels of `T` and `ιS b` of those of each `S b` into the levels of `R`, such that

* `T` is a subtree of `R` containing its root, with its parents, bubbling points and spheres;
* a level of `T` that is no `l b` has no other children in `R` than its children in `T`;
* each `S b` is a subtree of `R`, with the parents and spheres of its levels and the bubbling
  points of those other than its root;
* the images of the trees `S b` meet neither the image of `T` nor each other, and each is a full
  subtree of `R`: the children in `R` of a level of `S b` are the images of its children in `S b`;
* the spheres `U` are attached;
* when `y b` is the only point of a `b'` on the level `l b` tending to `q b`, the root of `S b` is
  a child of `l b` found at `q b`;
* at a point `p` that is the limit of the points `y b` of several `b` on one level `a`, there is
  a tree `P` of rescaled differences of these points along `φ` (`IsRescalingTree`) whose constant
  levels embed in `R` through `ιP` (`IsConstLevelsEmbedding`): its root as a child of `a`, found
  at `p`, with its parents and bubbling points, each with the constant sphere at the value of
  `u a` at `p` and with at least two children; and the root of each such `S b` takes the place
  of the leaf of `b` in `P`;
* a level `x` of `R` with a constant sphere has at least two children when this holds in every
  `S b` and, if `x` is the image of a level of `T`, at that level of `T`; so every level of `R`
  other than its root has this property when every level of `T` other than its root has it;
* the sum over the spheres of `R` of a function that vanishes on constant maps is the sum over
  the spheres of `T` plus the sums over those of the `S b`. -/
theorem exists_strictMono_isRescalingTree_graft_levels {s : Type} [Fintype s]
    (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) (l : s → T.ι)
    {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ} {S : s → BubbleLevelTree 0}
    {V : ∀ b, (S b).ι → OnePoint ℂ → M} (hV : ∀ b, (S b).IsAttached (V b))
    (hl : T.IsLevelData u l y q fun b ↦ V b (S b).root ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
      (ιT : T.ι ↪ R.ι) (ιS : ∀ b, (S b).ι ↪ R.ι),
      R.root = ιT T.root ∧ (∀ a, R.parent (ιT a) = (T.parent a).map ιT) ∧
      (∀ a, R.w (ιT a) = T.w a) ∧ (∀ a, U (ιT a) = u a) ∧
      (∀ r a, R.parent r = some (ιT a) → (∀ b, l b ≠ a) → ∃ j, r = ιT j ∧ T.parent j = some a) ∧
      (∀ b j j', (S b).parent j = some j' → R.parent (ιS b j) = some (ιS b j')) ∧
      (∀ b j, j ≠ (S b).root → R.w (ιS b j) = (S b).w j) ∧ (∀ b j, U (ιS b j) = V b j) ∧
      (∀ b j c, ιS b j ≠ ιT c) ∧ (∀ b b' j j', ιS b j = ιS b' j' → b = b') ∧
      (∀ b j r, R.parent r = some (ιS b j) → ∃ j', (S b).parent j' = some j ∧ r = ιS b j') ∧
      R.IsAttached U ∧
      (∀ b, (∀ b', l b' = l b → q b' = q b → b' = b) →
        R.parent (ιS b (S b).root) = some (ιT (l b)) ∧ R.w (ιS b (S b).root) = q b) ∧
      (∀ a p, 1 < Nat.card {b // l b = a ∧ q b = p} →
        ∃ (P : BubbleLevelTree p) (e : {b // l b = a ∧ q b = p} ↪ P.ι)
          (c : P.ι → ℕ → ℝ × ℝ) (ε : P.ι → ℕ → ℝ),
          P.IsRescalingTree (fun (b : {b // l b = a ∧ q b = p}) ν ↦ y b ν) p φ e c ε ∧
          ∃ ιP, R.IsConstLevelsEmbedding U P e (ιT a) (u a (equivRealProdCLM.symm p : ℂ))
            (fun b ↦ ιS b (S b).root) ιP) ∧
      ((∀ b j, (∀ z z', V b j z = V b j z') → 2 ≤ Nat.card {r // (S b).parent r = some j}) →
        ∀ x, (∀ a, ιT a = x → (∀ z z', u a z = u a z') →
          2 ≤ Nat.card {r // T.parent r = some a}) →
          (∀ z z', U x z = U x z') → 2 ≤ Nat.card {r // R.parent r = some x}) ∧
      ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), (∀ m, f (fun _ ↦ m) = 0) →
        ∑ x, f (U x) = ∑ a, f (u a) + ∑ b, ∑ j, f (V b j) := by
  classical
  induction hn : Fintype.card s using Nat.strong_induction_on
    generalizing s T u l y q S V with
  | _ n ih =>
  obtain ⟨hy, hq, hqw, hVq⟩ := hl
  obtain hs | hs := isEmpty_or_nonempty s
  · refine ⟨id, strictMono_id, T, u, Embedding.refl _, fun b ↦ isEmptyElim b,
      by simp, fun a ↦ by simp [Embedding.coe_refl], fun _ ↦ by simp, fun _ ↦ by simp,
      fun r a hr _ ↦ ⟨r, by simp, by simpa using hr⟩,
      fun b ↦ isEmptyElim b, fun b ↦ isEmptyElim b, fun b ↦ isEmptyElim b,
      fun b ↦ isEmptyElim b, fun b ↦ isEmptyElim b, fun b ↦ isEmptyElim b, hu,
      fun b ↦ isEmptyElim b, fun a p hp ↦ ?_, fun _ x hT ↦ hT x rfl, fun f _ ↦ by simp⟩
    simp at hp
  obtain ⟨b₀⟩ := hs
  obtain ⟨a₀, ha₀⟩ : ∃ a, l b₀ = a := ⟨_, rfl⟩
  -- Hang the trees on the level `a₀`.
  obtain ⟨φ₁, hφ₁, R₁, U₁, ιT₁, ιS₁, h1, h2, h3, h4, hcov, h5, h6, h7, hd, hi, hf, h8, h9, h10,
      h11, h12⟩ :=
    exists_strictMono_isRescalingTree_graft (s := {b // l b = a₀}) T hu a₀
      (y := fun b ↦ y b)
      (fun ν b b' h ↦ Subtype.ext (hy ν b b' (b.property.trans b'.property.symm) h))
      (fun b ↦ hq b) (fun b j hj ↦ hqw b j (hj.trans (congrArg some b.property.symm)))
      (S := fun b ↦ S b) (fun b ↦ hV b)
      (fun b ↦ (hVq b).trans (congrArg (fun a ↦ u a _) b.property))
  -- Hang the others, on the tree `R₁`.
  have hlt : Fintype.card {b // l b ≠ a₀} < n :=
    hn ▸ Fintype.card_subtype_lt (p := fun b ↦ l b ≠ a₀) (x := b₀) (by simp [ha₀])
  obtain ⟨φ₂, hφ₂, R, U, ιT₂, ιS₂, g1, g2, g3, g4, gcov, g5, g6, g7, gd, gi, gf, g8, g9, g10,
      g11, g12⟩ :=
    ih _ hlt R₁ h8 (fun b : {b // l b ≠ a₀} ↦ ιT₁ (l b)) (y := fun b ν ↦ y b (φ₁ ν))
      (q := fun b ↦ q b) (S := fun b ↦ S b) (fun b ↦ hV b)
      { injective := fun ν b b' h h' ↦ Subtype.ext (hy _ b b' (ιT₁.injective h) h')
        tendsto := fun b ↦ (hq b).comp hφ₁.tendsto_atTop
        w_ne := fun b r hr ↦ by
          obtain ⟨j, rfl, hj⟩ := hcov r (l b) hr b.property
          rw [h3]
          exact hqw b j hj
        value := fun b ↦ by rw [h4]; exact hVq b } rfl
  obtain ⟨ιS, hS₁, hS₂⟩ : ∃ ιS : ∀ b, (S b).ι ↪ R.ι,
      (∀ b (h : l b = a₀) j, ιS b j = ιT₂ (ιS₁ ⟨b, h⟩ j)) ∧
        ∀ b (h : l b ≠ a₀) j, ιS b j = ιS₂ ⟨b, h⟩ j :=
    ⟨fun b ↦ if h : l b = a₀ then (ιS₁ ⟨b, h⟩).trans ιT₂ else ιS₂ ⟨b, h⟩,
      fun b h j ↦ by simp [h], fun b h j ↦ by simp [h]⟩
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, R, U, ιT₁.trans ιT₂, ιS, by simp [g1, h1],
    fun a ↦ by simp [g2, h2, Option.map_map], fun a ↦ by simp [g3, h3],
    fun a ↦ by simp [g4, h4], fun r a hr hl ↦ ?_, fun b j j' hj ↦ ?_, fun b j hj ↦ ?_,
    fun b j ↦ ?_, fun b j c ↦ ?_, fun b b' j j' h ↦ ?_, fun b j r hr ↦ ?_, g8, fun b hb ↦ ?_,
    fun a p hp ↦ ?_,
    fun hS x hT ↦ g11 (fun b ↦ hS b) x fun a₁ ha₁ ↦ h11 (fun b ↦ hS b) a₁ fun a ha ↦
      hT a (by rw [Embedding.trans_apply, ha, ha₁]), fun f hf ↦ ?_⟩
  · obtain ⟨j, rfl, hj⟩ := gcov r (ιT₁ a) hr fun b h ↦ hl b (ιT₁.injective h)
    obtain ⟨j', rfl, hj'⟩ := hcov j a hj fun h ↦ hl b₀ (ha₀.trans h.symm)
    exact ⟨j', rfl, hj'⟩
  · by_cases h : l b = a₀
    · rw [hS₁ b h, hS₁ b h, g2, h5 ⟨b, h⟩ j j' hj, Option.map_some]
    · rw [hS₂ b h, hS₂ b h]
      exact g5 ⟨b, h⟩ j j' hj
  · by_cases h : l b = a₀
    · rw [hS₁ b h, g3, h6 ⟨b, h⟩ j hj]
    · rw [hS₂ b h]
      exact g6 ⟨b, h⟩ j hj
  · by_cases h : l b = a₀
    · rw [hS₁ b h, g4, h7 ⟨b, h⟩ j]
    · rw [hS₂ b h]
      exact g7 ⟨b, h⟩ j
  · by_cases h : l b = a₀
    · rw [hS₁ b h, Embedding.trans_apply, Ne, ιT₂.injective.eq_iff]
      exact hd ⟨b, h⟩ j c
    · rw [hS₂ b h, Embedding.trans_apply]
      exact gd ⟨b, h⟩ j (ιT₁ c)
  · by_cases hb : l b = a₀ <;> by_cases hb' : l b' = a₀
    · rw [hS₁ b hb, hS₁ b' hb', ιT₂.injective.eq_iff] at h
      exact congrArg Subtype.val (hi _ _ _ _ h)
    · rw [hS₁ b hb, hS₂ b' hb'] at h
      exact (gd _ _ _ h.symm).elim
    · rw [hS₂ b hb, hS₁ b' hb'] at h
      exact (gd _ _ _ h).elim
    · rw [hS₂ b hb, hS₂ b' hb'] at h
      exact congrArg Subtype.val (gi _ _ _ _ h)
  · -- A level of a tree hung on `a₀` is no level `ιT₁ (l b')`, so its children in `R` come from
    -- `R₁`.
    by_cases h : l b = a₀
    · rw [hS₁ b h] at hr
      obtain ⟨r₁, rfl, hr₁⟩ := gcov r (ιS₁ ⟨b, h⟩ j) hr fun b' hb' ↦ hd ⟨b, h⟩ j _ hb'.symm
      obtain ⟨j', hj', rfl⟩ := hf ⟨b, h⟩ j r₁ hr₁
      exact ⟨j', hj', (hS₁ b h j').symm⟩
    · rw [hS₂ b h] at hr
      obtain ⟨j', hj', rfl⟩ := gf ⟨b, h⟩ j r hr
      exact ⟨j', hj', (hS₂ b h j').symm⟩
  · by_cases h : l b = a₀
    · obtain ⟨e1, e2⟩ := h9 ⟨b, h⟩ fun b' hb' ↦ Subtype.ext (hb b' (b'.property.trans h.symm) hb')
      rw [hS₁ b h, g2, e1, g3, e2, Option.map_some, h]
      exact ⟨rfl, rfl⟩
    · rw [hS₂ b h]
      exact g9 ⟨b, h⟩ fun b' hb' hq' ↦ Subtype.ext (hb b' (ιT₁.injective hb') hq')
  · by_cases ha : a = a₀
    · subst ha
      let σ := Equiv.subtypeSubtypeEquivSubtypeInter (fun b ↦ l b = a) (fun b ↦ q b = p)
      obtain ⟨P, e, c, ε, hR, ιP, hP⟩ := h10 p (by rwa [Nat.card_congr σ])
      exact ⟨P, σ.symm.toEmbedding.trans e, c, ε, (hR.comp_equiv σ.symm).comp_strictMono hφ₂,
        hP.exists_map_equiv ιT₂ g2 g3 g4 σ
          (fun b ↦ by rw [Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, hS₁ _ b.val.property])⟩
    · let σ : {b : {b // l b ≠ a₀} // ιT₁ (l b) = ιT₁ a ∧ q b = p} ≃ {b // l b = a ∧ q b = p} :=
        (Equiv.subtypeEquivRight fun _ ↦ by rw [ιT₁.injective.eq_iff]).trans
        (Equiv.subtypeSubtypeEquivSubtype fun h ↦ h.1.trans_ne ha)
      obtain ⟨P, e, c, ε, hR, ιP, hP⟩ := g10 (ιT₁ a) p (by rwa [Nat.card_congr σ])
      rw [h4] at hP
      exact ⟨P, σ.symm.toEmbedding.trans e, _, _,
        (hR.of_comp (z := fun b ν ↦ y b.val.val ν) hφ₁.injective).comp_equiv σ.symm,
        hP.exists_map_equiv (Embedding.refl _) (fun _ ↦ by simp [Embedding.coe_refl])
          (fun _ ↦ by simp) (fun _ ↦ by simp) σ
          (fun b ↦ by
            rw [Equiv.trans_apply, Equiv.subtypeSubtypeEquivSubtype_apply_coe,
              Equiv.subtypeEquivRight_apply_coe, hS₂ _ b.val.property, Embedding.coe_refl, id])⟩
  · rw [g12 f hf, h12 f hf, add_assoc,
      Fintype.sum_subtype_add_sum_subtype (fun b ↦ l b = a₀) fun b ↦ ∑ j, f (V b j)]

end SymplecticGeometry.Floer.BubbleLevelTree

end
