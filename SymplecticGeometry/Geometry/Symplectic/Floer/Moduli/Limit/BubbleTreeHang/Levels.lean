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
bubbling points and spheres, and whose levels other than the one just used have no new children;
the two steps together hang all the trees
(`SymplecticGeometry.Floer.BubbleLevelTree.IsHangEmbedding.trans`).
The trees of rescaled differences of the first step are passed to the later subsequence by
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.comp_strictMono`, and those of the
induction to the composed subsequence by
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.of_comp`; both are reindexed by
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.comp_equiv`. The embeddings of their
constant levels are moved to the final tree, with their images, by
`SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding.exists_map_equiv`, and the places
of their special points (`SymplecticGeometry.Floer.BubbleLevelTree.IsPlacedConstLevelsMap`) by
`SymplecticGeometry.Floer.BubbleLevelTree.IsPlacedConstLevelsMap.map_equiv`: a constant level of a
tree of the first step is no level of `T`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding.apply_ne_apply`), so it is not
among the levels on which the second step hangs trees, and gets no new children there.
The level data (`SymplecticGeometry.Floer.BubbleLevelTree.IsLevelData`) of the trees on the first
level are those of `T` restricted to it (`IsLevelData.subtype_level_eq`), and those of the
others are restricted to them (`IsLevelData.comp_injective`), moved to the tree of the first step
(`IsLevelData.map`) and passed to its subsequence (`IsLevelData.comp`).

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

/-- **Trees of spheres hung on several levels of a tree, along one subsequence.** Let `T` carry
attached spheres `u`, and let each `b` of a finite type `s` come with a level `l b` of `T`, points
`y b ν → q b` such that for each `ν` two distinct `b` on one level have distinct points, where
`q b` is the bubbling point of no child of `l b`, and a tree `S b` with attached spheres `V b`
whose root sphere takes at `∞` the value of `u (l b)` at `q b` (`IsLevelData`).

Then along a subsequence `φ` there are a tree `R` with spheres `U`, and embeddings `ιT` of the
levels of `T` and `ιS b` of those of each `S b` into the levels of `R`, such that

* `ιT` and `ιS` hang the trees `S b` on `T` inside `R`, a level of `T` that is no `l b` getting
  no new children (`IsHangEmbedding`);
* when `y b` is the only point of a `b'` on the level `l b` tending to `q b`, the root of `S b` is
  a child of `l b` found at `q b`;
* at each point `p` that is the limit of the points `y b` of several `b` on one level `a`, there
  is a tree `P (a, p)` of rescaled differences of these points along `φ` (`IsRescalingTree`)
  whose constant levels embed in `R` through `ιP (a, p)` (`IsConstLevelsEmbedding`): its root as
  a child of `a`, found at `p`, with its parents and bubbling points, each with the constant
  sphere at the value of `u a` at `p` and with at least two children; and the root of each such
  `S b` takes the place of the leaf of `b` in `P (a, p)`; moreover `ιP (a, p)` places these
  levels as `IsPlacedConstLevelsMap` says, so that the children in `R` of the image of a constant
  level `x` are the images of the constant children of `x` and the roots of the `S b` whose leaf
  is a child of `x`;
* every level of `R` is the image of a level of `T` under `ιT`, of a level of some `S b` under
  `ιS b`, or of a constant level of some `P (a, p)` under `ιP (a, p)`;
* a level `x` of `R` with a constant sphere has at least two children when this holds in every
  `S b` and, if `x` is the image of a level of `T`, at that level of `T`; so every level of `R`
  other than its root has this property when every level of `T` other than its root has it;
* every sphere of `R` is constant, a sphere of `T` or a sphere of some `S b`, so that a property
  of spheres that the constant maps have passes to `R`;
* the non-constant spheres of `R` are those of `T` together with those of the `S b`, with the
  same maps (`HasSameSpheres`). -/
theorem exists_strictMono_isRescalingTree_graft_levels {s : Type} [Finite s]
    (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) (l : s → T.ι)
    {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ} {S : s → BubbleLevelTree 0}
    {V : ∀ b, (S b).ι → OnePoint ℂ → M} (hV : ∀ b, (S b).IsAttached (V b))
    (hl : T.IsLevelData u l y q fun b ↦ V b (S b).root ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
      (ιT : T.ι ↪ R.ι) (ιS : ∀ b, (S b).ι ↪ R.ι), R.IsHangEmbedding U T u (range l) V ιT ιS ∧
      (∀ b, (∀ b', l b' = l b → q b' = q b → b' = b) →
        R.parent (ιS b (S b).root) = some (ιT (l b)) ∧ R.w (ιS b (S b).root) = q b) ∧
      (∃ (P : ∀ k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}},
          BubbleLevelTree k.val.2)
        (e : ∀ k, {b // l b = k.val.1 ∧ q b = k.val.2} ↪ (P k).ι)
        (c : ∀ k, (P k).ι → ℕ → ℝ × ℝ) (ε : ∀ k, (P k).ι → ℕ → ℝ)
        (ιP : ∀ k, {x // x ∉ range (e k)} → R.ι),
        (∀ k, (P k).IsRescalingTree (fun (b : {b // l b = k.val.1 ∧ q b = k.val.2}) ν ↦ y b ν)
            k.val.2 φ (e k) (c k) (ε k) ∧
          R.IsConstLevelsEmbedding U (P k) (e k) (some (ιT k.val.1))
            (u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) (fun b ↦ ιS b (S b).root) (ιP k) ∧
          R.IsPlacedConstLevelsMap U (P k) (e k) (some (ιT k.val.1))
            (u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) (fun b ↦ ιS b (S b).root) (ιP k)) ∧
        ∀ x, (∃ a, ιT a = x) ∨ (∃ b j, ιS b j = x) ∨ ∃ k z, ιP k z = x) ∧
      ((∀ b, (S b).IsStable (V b)) →
        ∀ x, (∀ a, ιT a = x → (∀ z z', u a z = u a z') →
          2 ≤ Nat.card {r // T.parent r = some a}) →
          (∀ z z', U x z = U x z') → 2 ≤ Nat.card {r // R.parent r = some x}) ∧
      (∀ x, (∃ m, U x = fun _ ↦ m) ∨ (∃ a, U x = u a) ∨ ∃ b j, U x = V b j) ∧
      HasSameSpheres U (Sum.elim u (Sigma.uncurry V)) := by
  classical
  induction hn : Nat.card s using Nat.strong_induction_on
    generalizing s T u l y q S V with
  | _ n ih =>
  obtain hs | hs := isEmpty_or_nonempty s
  · refine ⟨id, strictMono_id, T, u, Embedding.refl _, fun b ↦ isEmptyElim b,
      { inl := .refl T u
        exists_eq_inl_of_parent_eq_some := fun r a hr _ ↦ ⟨r, by simp, by simpa using hr⟩
        inr := fun b ↦ isEmptyElim b
        inr_ne_inl := fun b ↦ isEmptyElim b
        eq_of_inr_eq := fun b ↦ isEmptyElim b
        isAttached := hu },
      fun b ↦ isEmptyElim b, ?_, fun _ x hT ↦ hT x rfl,
      fun x ↦ .inr (.inl ⟨x, rfl⟩),
      (hasSameSpheres_sumElim_of_forall_const u fun x ↦ isEmptyElim x.1).symm⟩
    -- With no trees to hang, there is no point of collision.
    have : IsEmpty {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}} :=
      ⟨fun k ↦ by simpa using k.property⟩
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      fun x ↦ .inl ⟨x, rfl⟩⟩
  obtain ⟨b₀⟩ := hs
  obtain ⟨a₀, ha₀⟩ : ∃ a, l b₀ = a := ⟨_, rfl⟩
  -- Hang the trees on the level `a₀`.
  obtain ⟨φ₁, hφ₁, R₁, U₁, ιT₁, ιS₁, H, h9, ⟨P₁, e₁, c₁, ε₁, ιP₁, hP₁, hcov₁⟩, h11, hU₁, h12'⟩ :=
    exists_strictMono_isRescalingTree_graft (s := {b // l b = a₀}) T hu a₀
      (S := fun b ↦ S b) (fun b ↦ hV b) (hl.subtype_level_eq a₀)
  -- Hang the others, on the tree `R₁`.
  have hlt : Nat.card {b // l b ≠ a₀} < n :=
    hn ▸ Finite.card_subtype_lt (p := fun b ↦ l b ≠ a₀) (x := b₀) (by simp [ha₀])
  obtain ⟨φ₂, hφ₂, R, U, ιT₂, ιS₂, G, g9, ⟨P₂, e₂, c₂, ε₂, ιP₂, hP₂, hcov₂⟩, g11, hU, g12'⟩ :=
    ih _ hlt R₁ H.isAttached (fun b : {b // l b ≠ a₀} ↦ ιT₁ (l b)) (S := fun b ↦ S b)
      (fun b ↦ hV b)
      (((hl.comp_injective Subtype.val_injective).map ιT₁.injective H.inl.w_eq H.inl.sphere_eq
        fun b r hr ↦ H.exists_eq_inl_of_parent_eq_some r (l b) hr
          (notMem_singleton_iff.2 b.property)).comp hφ₁.tendsto_atTop) rfl
  obtain ⟨ιS, hS₁, hS₂⟩ : ∃ ιS : ∀ b, (S b).ι ↪ R.ι,
      (∀ b (h : l b = a₀) j, ιS b j = ιT₂ (ιS₁ ⟨b, h⟩ j)) ∧
        ∀ b (h : l b ≠ a₀) j, ιS b j = ιS₂ ⟨b, h⟩ j :=
    ⟨fun b ↦ if h : l b = a₀ then (ιS₁ ⟨b, h⟩).trans ιT₂ else ιS₂ ⟨b, h⟩,
      fun b h j ↦ by simp [h], fun b h j ↦ by simp [h]⟩
  -- The spheres of `R` are those of `R₁` and of the trees off `a₀`; and those of `R₁` are those of
  -- `T` and of the trees on `a₀`.
  have hsame : HasSameSpheres U (Sum.elim u (Sigma.uncurry V)) := by
    exact (g12'.trans (h12'.sumElim .rfl)).trans ((hasSameSpheres_sumElim_assoc ..).trans
      (HasSameSpheres.rfl.sumElim (hasSameSpheres_sumElim_sigma_subtype V fun b ↦ l b = a₀)))
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, R, U, ιT₁.trans ιT₂, ιS,
    H.trans (fun b ↦ l b = a₀) G (singleton_subset_iff.2 ⟨b₀, ha₀⟩)
      (range_subset_iff.2 fun b ↦ ⟨l b, mem_range_self _, rfl⟩) hS₁ hS₂, fun b hb ↦ ?_,
    ?_, fun hS x hT ↦ g11 (fun b ↦ hS b) x fun a₁ ha₁ ↦ h11 (fun b ↦ hS b) a₁ fun a ha ↦
      hT a (by rw [Embedding.trans_apply, ha, ha₁]), fun x ↦ ?_, hsame⟩
  · by_cases h : l b = a₀
    · obtain ⟨e1, e2⟩ := h9 ⟨b, h⟩ fun b' hb' ↦ Subtype.ext (hb b' (b'.property.trans h.symm) hb')
      rw [hS₁ b h, G.inl.parent_eq, e1, G.inl.w_eq, e2, Option.map_some, h]
      exact ⟨rfl, rfl⟩
    · rw [hS₂ b h]
      exact g9 ⟨b, h⟩ fun b' hb' hq' ↦ Subtype.ext (hb b' (ιT₁.injective hb') hq')
  · -- The tree of rescaled differences at a point of collision on `a₀` is one of the first step,
    -- and one on another level is one of the second; the images of their constant levels are
    -- those of the step they come from, moved to `R`.
    have key : ∀ k : {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // l b = k.1 ∧ q b = k.2}},
        ∃ (Pk : BubbleLevelTree k.val.2) (ek : {b // l b = k.val.1 ∧ q b = k.val.2} ↪ Pk.ι)
          (ck : Pk.ι → ℕ → ℝ × ℝ) (εk : Pk.ι → ℕ → ℝ) (ιPk : {x // x ∉ range ek} → R.ι),
          (Pk.IsRescalingTree (fun (b : {b // l b = k.val.1 ∧ q b = k.val.2}) ν ↦ y b ν)
              k.val.2 (φ₁ ∘ φ₂) ek ck εk ∧
            R.IsConstLevelsEmbedding U Pk ek (some ((ιT₁.trans ιT₂) k.val.1))
              (u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) (fun b ↦ ιS b (S b).root) ιPk ∧
            R.IsPlacedConstLevelsMap U Pk ek (some ((ιT₁.trans ιT₂) k.val.1))
              (u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) (fun b ↦ ιS b (S b).root) ιPk) ∧
          (∀ k₁, k.val = (a₀, Subtype.val k₁) → ιT₂ '' range (ιP₁ k₁) ⊆ range ιPk) ∧
          ∀ k₂, Subtype.val k₂ = (ιT₁ k.val.1, k.val.2) → range (ιP₂ k₂) ⊆ range ιPk := by
      rintro ⟨⟨a, p⟩, hp⟩
      dsimp only at hp ⊢
      by_cases ha : a = a₀
      · subst ha
        let σ := Equiv.subtypeSubtypeEquivSubtypeInter (fun b ↦ l b = a) (fun b ↦ q b = p)
        let k₁ : {p : ℝ × ℝ // 1 < Nat.card {b : {b // l b = a} // q b = p}} :=
          ⟨p, by rwa [Nat.card_congr σ]⟩
        obtain ⟨hR, hP, hPl⟩ := hP₁ k₁
        have hρ (b) : ιS (σ b) (S (σ b)).root = ιT₂ (ιS₁ b (S b).root) := by
          rw [Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, hS₁ _ b.val.property]
        obtain ⟨ιP', hP', hιP', hrange⟩ := hP.exists_map_equiv G.inl σ
          (ρ := fun b ↦ ιS b (S b).root) hρ
        -- The constant levels of `P₁ k₁` are no levels of `T`, so the second step hangs nothing
        -- on them.
        have hchild (x) (r) (hr : R.parent r = some (ιT₂ (ιP₁ k₁ x))) : r ∈ range ιT₂ := by
          obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.1 (zero_lt_one.trans k₁.property)).1
          refine (G.exists_eq_inl_of_parent_eq_some r _ hr ?_).imp fun j hj ↦ hj.1.symm
          rintro ⟨b', hb'⟩
          refine hP.apply_ne_apply H.inl hR.parent_ne_some_apply (fun j hj ↦ ?_) x _ hb'.symm
          rw [← hb]
          exact hl.w_ne b j (by rw [b.property]; exact hj)
        refine ⟨P₁ k₁, σ.symm.toEmbedding.trans (e₁ k₁), c₁ k₁, ε₁ k₁, ιP',
          ⟨(hR.comp_equiv σ.symm).comp_strictMono hφ₂, hP',
            hPl.map_equiv G.inl σ (ρ := fun b ↦ ιS b (S b).root) hρ hP' hιP' hchild⟩,
          fun k₁' hk ↦ ?_, fun k₂ hk ↦ ?_⟩
        · obtain rfl : k₁' = k₁ := Subtype.ext (Prod.ext_iff.1 hk).2.symm
          exact hrange.ge
        · -- No tree of the second step hangs on `a`.
          obtain ⟨⟨⟨b, hb⟩, hb₁, -⟩⟩ := (Nat.card_pos_iff.1 (zero_lt_one.trans k₂.property)).1
          rw [hk] at hb₁
          exact (hb (ιT₁.injective hb₁)).elim
      · let σ : {b : {b // l b ≠ a₀} // ιT₁ (l b) = ιT₁ a ∧ q b = p} ≃ {b // l b = a ∧ q b = p} :=
          (Equiv.subtypeEquivRight fun _ ↦ by rw [ιT₁.injective.eq_iff]).trans
          (Equiv.subtypeSubtypeEquivSubtype fun h ↦ h.1.trans_ne ha)
        let k₂ : {k : R₁.ι × (ℝ × ℝ) //
            1 < Nat.card {b : {b // l b ≠ a₀} // ιT₁ (l b) = k.1 ∧ q b = k.2}} :=
          ⟨(ιT₁ a, p), by rwa [Nat.card_congr σ]⟩
        obtain ⟨hR, hP, hPl⟩ := hP₂ k₂
        rw [H.inl.sphere_eq] at hP hPl
        have hρ (b) : ιS (σ b) (S (σ b)).root = Embedding.refl R.ι (ιS₂ b (S b).root) := by
          rw [Equiv.trans_apply, Equiv.subtypeSubtypeEquivSubtype_apply_coe,
            Equiv.subtypeEquivRight_apply_coe, hS₂ _ b.val.property, Embedding.coe_refl, id]
        obtain ⟨ιP', hP', hιP', hrange⟩ := hP.exists_map_equiv (.refl R U) σ
          (ρ := fun b ↦ ιS b (S b).root) hρ
        refine ⟨P₂ k₂, σ.symm.toEmbedding.trans (e₂ k₂), _, _, ιP',
          ⟨(hR.of_comp (z := fun b ν ↦ y b.val.val ν) hφ₁.injective).comp_equiv σ.symm, hP',
            hPl.map_equiv (.refl R U) σ (ρ := fun b ↦ ιS b (S b).root) hρ hP' hιP'
              fun _ r _ ↦ ⟨r, by rw [Embedding.coe_refl, id]⟩⟩,
          fun k₁ hk ↦ (ha (Prod.ext_iff.1 hk).1).elim, fun k₂' hk ↦ ?_⟩
        obtain rfl : k₂' = k₂ := Subtype.ext hk
        rw [hrange, Embedding.coe_refl, image_id]
    choose P e c ε ιP hP hc₁ hc₂ using key
    refine ⟨P, e, c, ε, ιP, hP, fun x ↦ ?_⟩
    -- A level of `R` is a level of `R₁`, of a tree off `a₀` or a constant level of the second
    -- step; and a level of `R₁` is a level of `T`, of a tree on `a₀` or a constant level of the
    -- first step.
    obtain ⟨r, rfl⟩ | ⟨b, j, rfl⟩ | ⟨k₂, z, rfl⟩ := hcov₂ x
    · obtain ⟨a, rfl⟩ | ⟨b, j, rfl⟩ | ⟨k₁, z, rfl⟩ := hcov₁ r
      · exact .inl ⟨a, rfl⟩
      · exact .inr (.inl ⟨b.val, j, hS₁ b.val b.property j⟩)
      · let σ := Equiv.subtypeSubtypeEquivSubtypeInter (fun b ↦ l b = a₀) (fun b ↦ q b = k₁.val)
        obtain ⟨z', hz'⟩ := hc₁ ⟨(a₀, k₁.val), lt_of_lt_of_eq k₁.property (Nat.card_congr σ)⟩ k₁
          rfl (mem_image_of_mem _ (mem_range_self z))
        exact .inr (.inr ⟨_, z', hz'⟩)
    · exact .inr (.inl ⟨b.val, j, hS₂ b.val b.property j⟩)
    · -- A point of collision of the second step is on the image of a level other than `a₀`.
      obtain ⟨⟨⟨b, hb⟩, hb₁, -⟩⟩ := (Nat.card_pos_iff.1 (zero_lt_one.trans k₂.property)).1
      let σ : {b' : {b // l b ≠ a₀} // ιT₁ (l b') = k₂.val.1 ∧ q b' = k₂.val.2} ≃
          {b' // l b' = l b ∧ q b' = k₂.val.2} :=
        (Equiv.subtypeEquivRight fun _ ↦ by rw [← hb₁, ιT₁.injective.eq_iff]).trans
        (Equiv.subtypeSubtypeEquivSubtype fun h ↦ h.1.trans_ne hb)
      obtain ⟨z', hz'⟩ := hc₂ ⟨(l b, k₂.val.2), lt_of_lt_of_eq k₂.property (Nat.card_congr σ)⟩
        k₂ (Prod.ext hb₁.symm rfl) (mem_range_self z)
      exact .inr (.inr ⟨_, z', hz'⟩)
  · -- A sphere of `R` is constant, one of `R₁` or one of a tree off `a₀`; and a sphere of `R₁`
    -- is constant, one of `T` or one of a tree on `a₀`.
    obtain h | ⟨a₁, h⟩ | ⟨b, j, h⟩ := hU x
    · exact .inl h
    · obtain ⟨m, h'⟩ | ⟨a, h'⟩ | ⟨b, j, h'⟩ := hU₁ a₁
      exacts [.inl ⟨m, h.trans h'⟩, .inr (.inl ⟨a, h.trans h'⟩),
        .inr (.inr ⟨b, j, h.trans h'⟩)]
    · exact .inr (.inr ⟨b, j, h⟩)

end SymplecticGeometry.Floer.BubbleLevelTree

end
