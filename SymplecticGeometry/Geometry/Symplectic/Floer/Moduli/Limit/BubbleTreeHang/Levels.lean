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
constant levels are moved to the final tree by
`SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding.exists_map_equiv`.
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
* at a point `p` that is the limit of the points `y b` of several `b` on one level `a`, there is
  a tree `P` of rescaled differences of these points along `φ` (`IsRescalingTree`) whose constant
  levels embed in `R` through `ιP` (`IsConstLevelsEmbedding`): its root as a child of `a`, found
  at `p`, with its parents and bubbling points, each with the constant sphere at the value of
  `u a` at `p` and with at least two children; and the root of each such `S b` takes the place
  of the leaf of `b` in `P`;
* a level `x` of `R` with a constant sphere has at least two children when this holds in every
  `S b` and, if `x` is the image of a level of `T`, at that level of `T`; so every level of `R`
  other than its root has this property when every level of `T` other than its root has it;
* every sphere of `R` is constant, a sphere of `T` or a sphere of some `S b`, so that a property
  of spheres that the constant maps have passes to `R`;
* the non-constant spheres of `R` are those of `T` together with those of the `S b`, with the
  same maps (`HasSameSpheres`);
* the sum over the spheres of `R` of a function that vanishes on constant maps is the sum over
  the spheres of `T` plus the sums over those of the `S b`. -/
theorem exists_strictMono_isRescalingTree_graft_levels {s : Type} [Fintype s]
    (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) (l : s → T.ι)
    {y : s → ℕ → ℝ × ℝ} {q : s → ℝ × ℝ} {S : s → BubbleLevelTree 0}
    {V : ∀ b, (S b).ι → OnePoint ℂ → M} (hV : ∀ b, (S b).IsAttached (V b))
    (hl : T.IsLevelData u l y q fun b ↦ V b (S b).root ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
      (ιT : T.ι ↪ R.ι) (ιS : ∀ b, (S b).ι ↪ R.ι), R.IsHangEmbedding U T u (range l) V ιT ιS ∧
      (∀ b, (∀ b', l b' = l b → q b' = q b → b' = b) →
        R.parent (ιS b (S b).root) = some (ιT (l b)) ∧ R.w (ιS b (S b).root) = q b) ∧
      (∀ a p, 1 < Nat.card {b // l b = a ∧ q b = p} →
        ∃ (P : BubbleLevelTree p) (e : {b // l b = a ∧ q b = p} ↪ P.ι)
          (c : P.ι → ℕ → ℝ × ℝ) (ε : P.ι → ℕ → ℝ),
          P.IsRescalingTree (fun (b : {b // l b = a ∧ q b = p}) ν ↦ y b ν) p φ e c ε ∧
          ∃ ιP, R.IsConstLevelsEmbedding U P e (ιT a) (u a (equivRealProdCLM.symm p : ℂ))
            (fun b ↦ ιS b (S b).root) ιP) ∧
      ((∀ b, (S b).IsStable (V b)) →
        ∀ x, (∀ a, ιT a = x → (∀ z z', u a z = u a z') →
          2 ≤ Nat.card {r // T.parent r = some a}) →
          (∀ z z', U x z = U x z') → 2 ≤ Nat.card {r // R.parent r = some x}) ∧
      (∀ x, (∃ m, U x = fun _ ↦ m) ∨ (∃ a, U x = u a) ∨ ∃ b j, U x = V b j) ∧
      HasSameSpheres U (Sum.elim u (Sigma.uncurry V)) ∧
      HasSphereSum U fun f ↦ ∑ a, f (u a) + ∑ b, ∑ j, f (V b j) := by
  classical
  induction hn : Fintype.card s using Nat.strong_induction_on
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
      fun b ↦ isEmptyElim b, fun a p hp ↦ ?_, fun _ x hT ↦ hT x rfl,
      fun x ↦ .inr (.inl ⟨x, rfl⟩),
      (hasSameSpheres_sumElim_of_forall_const u fun x ↦ isEmptyElim x.1).symm,
      hasSphereSum_iff.2 fun f _ ↦ by simp⟩
    simp at hp
  obtain ⟨b₀⟩ := hs
  obtain ⟨a₀, ha₀⟩ : ∃ a, l b₀ = a := ⟨_, rfl⟩
  -- Hang the trees on the level `a₀`.
  obtain ⟨φ₁, hφ₁, R₁, U₁, ιT₁, ιS₁, H, h9, h10, h11, hU₁, h12', -⟩ :=
    -- The universe of its sum identity, which is not used, is fixed.
    exists_strictMono_isRescalingTree_graft.{_, 0} (s := {b // l b = a₀}) T hu a₀
      (S := fun b ↦ S b) (fun b ↦ hV b) (hl.subtype_level_eq a₀)
  -- Hang the others, on the tree `R₁`.
  have hlt : Fintype.card {b // l b ≠ a₀} < n :=
    hn ▸ Fintype.card_subtype_lt (p := fun b ↦ l b ≠ a₀) (x := b₀) (by simp [ha₀])
  obtain ⟨φ₂, hφ₂, R, U, ιT₂, ιS₂, G, g9, g10, g11, hU, g12', -⟩ :=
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
    refine (g12'.trans (h12'.sumElim .rfl)).trans
      ((hasSameSpheres_comp_equiv _ (Equiv.sumAssoc _ _ _).symm).symm.trans ?_)
    convert (HasSameSpheres.rfl (U := u)).sumElim
      (hasSameSpheres_sumElim_sigma_subtype V fun b ↦ l b = a₀) using 1
    funext x
    rcases x with x | x | x <;> rfl
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, R, U, ιT₁.trans ιT₂, ιS,
    H.trans (fun b ↦ l b = a₀) G (singleton_subset_iff.2 ⟨b₀, ha₀⟩)
      (range_subset_iff.2 fun b ↦ ⟨l b, mem_range_self _, rfl⟩) hS₁ hS₂, fun b hb ↦ ?_,
    fun a p hp ↦ ?_,
    fun hS x hT ↦ g11 (fun b ↦ hS b) x fun a₁ ha₁ ↦ h11 (fun b ↦ hS b) a₁ fun a ha ↦
      hT a (by rw [Embedding.trans_apply, ha, ha₁]), fun x ↦ ?_, hsame,
    hsame.hasSphereSum_sumElim_sigma⟩
  · by_cases h : l b = a₀
    · obtain ⟨e1, e2⟩ := h9 ⟨b, h⟩ fun b' hb' ↦ Subtype.ext (hb b' (b'.property.trans h.symm) hb')
      rw [hS₁ b h, G.inl.parent_eq, e1, G.inl.w_eq, e2, Option.map_some, h]
      exact ⟨rfl, rfl⟩
    · rw [hS₂ b h]
      exact g9 ⟨b, h⟩ fun b' hb' hq' ↦ Subtype.ext (hb b' (ιT₁.injective hb') hq')
  · by_cases ha : a = a₀
    · subst ha
      let σ := Equiv.subtypeSubtypeEquivSubtypeInter (fun b ↦ l b = a) (fun b ↦ q b = p)
      obtain ⟨P, e, c, ε, hR, ιP, hP⟩ := h10 p (by rwa [Nat.card_congr σ])
      exact ⟨P, σ.symm.toEmbedding.trans e, c, ε, (hR.comp_equiv σ.symm).comp_strictMono hφ₂,
        hP.exists_map_equiv G.inl σ
          (fun b ↦ by rw [Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, hS₁ _ b.val.property])⟩
    · let σ : {b : {b // l b ≠ a₀} // ιT₁ (l b) = ιT₁ a ∧ q b = p} ≃ {b // l b = a ∧ q b = p} :=
        (Equiv.subtypeEquivRight fun _ ↦ by rw [ιT₁.injective.eq_iff]).trans
        (Equiv.subtypeSubtypeEquivSubtype fun h ↦ h.1.trans_ne ha)
      obtain ⟨P, e, c, ε, hR, ιP, hP⟩ := g10 (ιT₁ a) p (by rwa [Nat.card_congr σ])
      rw [H.inl.sphere_eq] at hP
      exact ⟨P, σ.symm.toEmbedding.trans e, _, _,
        (hR.of_comp (z := fun b ν ↦ y b.val.val ν) hφ₁.injective).comp_equiv σ.symm,
        hP.exists_map_equiv (.refl R U) σ
          (fun b ↦ by
            rw [Equiv.trans_apply, Equiv.subtypeSubtypeEquivSubtype_apply_coe,
              Equiv.subtypeEquivRight_apply_coe, hS₂ _ b.val.property, Embedding.coe_refl, id])⟩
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
