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
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.comp_equiv`.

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

/-- A step of the proof of `exists_strictMono_isRescalingTree_graft_levels`: the embedding of
the constant levels of a tree `P` of rescaled differences into `R₁`, moved along an embedding `ι`
of `R₁` into `R` that keeps parents, bubbling points and spheres, and along an equivalence `σ`
of the index types of the points. -/
private theorem exists_injective_comp_of_equiv {R₁ R : BubbleLevelTree w₀}
    {U₁ : R₁.ι → OnePoint ℂ → M} {U : R.ι → OnePoint ℂ → M} (ι : R₁.ι ↪ R.ι)
    (hpar : ∀ r, R.parent (ι r) = (R₁.parent r).map ι) (hw : ∀ r, R.w (ι r) = R₁.w r)
    (hU : ∀ r, U (ι r) = U₁ r) {p : ℝ × ℝ} {P : BubbleLevelTree p} {t t' : Type*}
    {e : t ↪ P.ι} (σ : t ≃ t') {A : R₁.ι} {m : M} {ρ₁ : t → R₁.ι} {ρ : t' → R.ι}
    (hρ : ∀ b, ρ (σ b) = ι (ρ₁ b))
    (h : ∃ ιP : {x // x ∉ range e} → R₁.ι, Injective ιP ∧
      (∀ x, P.parent x.val = none → R₁.parent (ιP x) = some A) ∧
      (∀ x x', P.parent x.val = some x'.val → R₁.parent (ιP x) = some (ιP x')) ∧
      (∀ x, R₁.w (ιP x) = P.w x.val) ∧ (∀ x, U₁ (ιP x) = fun _ ↦ m) ∧
      (∀ x, 2 ≤ Nat.card {r // R₁.parent r = some (ιP x)}) ∧
      ∀ b x, P.parent (e b) = some x.val → R₁.parent (ρ₁ b) = some (ιP x) ∧
        R₁.w (ρ₁ b) = P.w (e b)) :
    ∃ ιP : {x // x ∉ range (σ.symm.toEmbedding.trans e)} → R.ι, Injective ιP ∧
      (∀ x, P.parent x.val = none → R.parent (ιP x) = some (ι A)) ∧
      (∀ x x', P.parent x.val = some x'.val → R.parent (ιP x) = some (ιP x')) ∧
      (∀ x, R.w (ιP x) = P.w x.val) ∧ (∀ x, U (ιP x) = fun _ ↦ m) ∧
      (∀ x, 2 ≤ Nat.card {r // R.parent r = some (ιP x)}) ∧
      ∀ b x, P.parent ((σ.symm.toEmbedding.trans e) b) = some x.val →
        R.parent (ρ b) = some (ιP x) ∧ R.w (ρ b) = P.w ((σ.symm.toEmbedding.trans e) b) := by
  obtain ⟨ιP, hinj, k1, k2, k3, k4, k5, k6⟩ := h
  have hr : range (σ.symm.toEmbedding.trans e) = range e := σ.symm.surjective.range_comp e
  refine ⟨fun x ↦ ι (ιP ⟨x.val, hr ▸ x.property⟩), fun x x' hx ↦ ?_, fun x hx ↦ ?_,
    fun x x' hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun b x hx ↦ ?_⟩
  · have := congrArg Subtype.val (hinj (ι.injective hx))
    exact Subtype.ext this
  · rw [hpar, k1 _ hx, Option.map_some]
  · rw [hpar, k2 _ ⟨x'.val, hr ▸ x'.property⟩ hx, Option.map_some]
  · rw [hw, k3]
  · rw [hU, k4]
  · exact (k5 _).trans <| Nat.card_le_card_of_injective _ <| Subtype.coind_injective
      (f := fun r : {r // R₁.parent r = some (ιP _)} ↦ ι r.val)
      (fun r ↦ by rw [hpar, r.property, Option.map_some]) fun _ _ h ↦ Subtype.ext (ι.injective h)
  · obtain ⟨b, rfl⟩ := σ.surjective b
    simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at hx ⊢
    obtain ⟨e1, e2⟩ := k6 b ⟨x.val, hr ▸ x.property⟩ hx
    rw [hρ, hpar, e1, hw, e2, Option.map_some]
    exact ⟨rfl, rfl⟩

/-- **Trees of spheres hung on several levels of a tree, along one subsequence.** Let `T` carry
attached spheres `u`, and let each `b` of a finite type `s` come with a level `l b` of `T`, points
`y b ν → q b` such that for each `ν` two distinct `b` on one level have distinct points, where
`q b` is the bubbling point of no child of `l b`, and a tree `S b` with attached spheres `V b`
whose root sphere takes at `∞` the value of `u (l b)` at `q b`.

Then along a subsequence `φ` there are a tree `R` with spheres `U`, and embeddings `ιT` of the
levels of `T` and `ιS b` of those of each `S b` into the levels of `R`, such that

* `T` is a subtree of `R` containing its root, with its parents, bubbling points and spheres;
* a level of `T` that is no `l b` has no other children in `R` than its children in `T`;
* each `S b` is a subtree of `R`, with the parents and spheres of its levels and the bubbling
  points of those other than its root;
* the spheres `U` are attached;
* when `y b` is the only point of a `b'` on the level `l b` tending to `q b`, the root of `S b` is
  a child of `l b` found at `q b`;
* at a point `p` that is the limit of the points `y b` of several `b` on one level `a`, there is
  a tree `P` of rescaled differences of these points along `φ` (`IsRescalingTree`) whose constant
  levels embed in `R` through `ιP`: its root as a child of `a`, found at `p`, with its parents and
  bubbling points, each with the constant sphere at the value of `u a` at `p` and with at least
  two children; and the root of each such `S b` takes the place of the leaf of `b` in `P`;
* a level of `R` with a constant sphere has at least two children when this holds in `T` and in
  every `S b`;
* the sum over the spheres of `R` of a function that vanishes on constant maps is the sum over
  the spheres of `T` plus the sums over those of the `S b`. -/
theorem exists_strictMono_isRescalingTree_graft_levels {s : Type} [Fintype s]
    (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) (l : s → T.ι)
    {y : s → ℕ → ℝ × ℝ} (hy : ∀ ν b b', l b = l b' → y b ν = y b' ν → b = b')
    {q : s → ℝ × ℝ} (hq : ∀ b, Tendsto (y b) atTop (𝓝 (q b)))
    (hqw : ∀ b j, T.parent j = some (l b) → T.w j ≠ q b) {S : s → BubbleLevelTree 0}
    {V : ∀ b, (S b).ι → OnePoint ℂ → M} (hV : ∀ b, (S b).IsAttached (V b))
    (hVq : ∀ b, V b (S b).root ∞ = u (l b) (equivRealProdCLM.symm (q b) : ℂ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M)
      (ιT : T.ι ↪ R.ι) (ιS : ∀ b, (S b).ι ↪ R.ι),
      R.root = ιT T.root ∧ (∀ a, R.parent (ιT a) = (T.parent a).map ιT) ∧
      (∀ a, R.w (ιT a) = T.w a) ∧ (∀ a, U (ιT a) = u a) ∧
      (∀ r a, R.parent r = some (ιT a) → (∀ b, l b ≠ a) → ∃ j, r = ιT j ∧ T.parent j = some a) ∧
      (∀ b j j', (S b).parent j = some j' → R.parent (ιS b j) = some (ιS b j')) ∧
      (∀ b j, j ≠ (S b).root → R.w (ιS b j) = (S b).w j) ∧ (∀ b j, U (ιS b j) = V b j) ∧
      R.IsAttached U ∧
      (∀ b, (∀ b', l b' = l b → q b' = q b → b' = b) →
        R.parent (ιS b (S b).root) = some (ιT (l b)) ∧ R.w (ιS b (S b).root) = q b) ∧
      (∀ a p, 1 < Nat.card {b // l b = a ∧ q b = p} →
        ∃ (P : BubbleLevelTree p) (e : {b // l b = a ∧ q b = p} ↪ P.ι)
          (c : P.ι → ℕ → ℝ × ℝ) (ε : P.ι → ℕ → ℝ),
          P.IsRescalingTree (fun (b : {b // l b = a ∧ q b = p}) ν ↦ y b ν) p φ e c ε ∧
          ∃ ιP : {x // x ∉ range e} → R.ι, Injective ιP ∧
            (∀ x, P.parent x.val = none → R.parent (ιP x) = some (ιT a)) ∧
            (∀ x x', P.parent x.val = some x'.val → R.parent (ιP x) = some (ιP x')) ∧
            (∀ x, R.w (ιP x) = P.w x.val) ∧
            (∀ x, U (ιP x) = fun _ ↦ u a (equivRealProdCLM.symm p : ℂ)) ∧
            (∀ x, 2 ≤ Nat.card {r // R.parent r = some (ιP x)}) ∧
            ∀ b x, P.parent (e b) = some x.val →
              R.parent (ιS b (S b).root) = some (ιP x) ∧ R.w (ιS b (S b).root) = P.w (e b)) ∧
      ((∀ a, (∀ z z', u a z = u a z') → 2 ≤ Nat.card {r // T.parent r = some a}) →
        (∀ b j, (∀ z z', V b j z = V b j z') → 2 ≤ Nat.card {r // (S b).parent r = some j}) →
        ∀ x, (∀ z z', U x z = U x z') → 2 ≤ Nat.card {r // R.parent r = some x}) ∧
      ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), (∀ m, f (fun _ ↦ m) = 0) →
        ∑ x, f (U x) = ∑ a, f (u a) + ∑ b, ∑ j, f (V b j) := by
  classical
  induction hn : Fintype.card s using Nat.strong_induction_on
    generalizing s T u l y q S V with
  | _ n ih =>
  obtain hs | hs := isEmpty_or_nonempty s
  · refine ⟨id, strictMono_id, T, u, Embedding.refl _, fun b ↦ isEmptyElim b,
      by simp, fun a ↦ by simp [Embedding.coe_refl], fun _ ↦ by simp, fun _ ↦ by simp,
      fun r a hr _ ↦ ⟨r, by simp, by simpa using hr⟩,
      fun b ↦ isEmptyElim b, fun b ↦ isEmptyElim b, fun b ↦ isEmptyElim b, hu,
      fun b ↦ isEmptyElim b, fun a p hp ↦ ?_, fun hT _ ↦ hT, fun f _ ↦ by simp⟩
    simp at hp
  obtain ⟨b₀⟩ := hs
  obtain ⟨a₀, ha₀⟩ : ∃ a, l b₀ = a := ⟨_, rfl⟩
  -- Hang the trees on the level `a₀`.
  obtain ⟨φ₁, hφ₁, R₁, U₁, ιT₁, ιS₁, h1, h2, h3, h4, hcov, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    exists_strictMono_isRescalingTree_graft (s := {b // l b = a₀}) T hu a₀
      (y := fun b ↦ y b)
      (fun ν b b' h ↦ Subtype.ext (hy ν b b' (b.property.trans b'.property.symm) h))
      (fun b ↦ hq b) (fun b j hj ↦ hqw b j (hj.trans (congrArg some b.property.symm)))
      (S := fun b ↦ S b) (fun b ↦ hV b)
      (fun b ↦ (hVq b).trans (congrArg (fun a ↦ u a _) b.property))
  -- Hang the others, on the tree `R₁`.
  have hlt : Fintype.card {b // l b ≠ a₀} < n :=
    hn ▸ Fintype.card_subtype_lt (p := fun b ↦ l b ≠ a₀) (x := b₀) (by simp [ha₀])
  obtain ⟨φ₂, hφ₂, R, U, ιT₂, ιS₂, g1, g2, g3, g4, gcov, g5, g6, g7, g8, g9, g10, g11, g12⟩ :=
    ih _ hlt R₁ h8 (fun b : {b // l b ≠ a₀} ↦ ιT₁ (l b)) (y := fun b ν ↦ y b (φ₁ ν))
      (fun ν b b' h h' ↦ Subtype.ext (hy _ b b' (ιT₁.injective h) h'))
      (fun b ↦ (hq b).comp hφ₁.tendsto_atTop)
      (fun b r hr ↦ by
        obtain ⟨j, rfl, hj⟩ := hcov r (l b) hr b.property
        rw [h3]
        exact hqw b j hj)
      (S := fun b ↦ S b) (fun b ↦ hV b) (fun b ↦ by rw [h4]; exact hVq b) rfl
  obtain ⟨ιS, hS₁, hS₂⟩ : ∃ ιS : ∀ b, (S b).ι ↪ R.ι,
      (∀ b (h : l b = a₀) j, ιS b j = ιT₂ (ιS₁ ⟨b, h⟩ j)) ∧
        ∀ b (h : l b ≠ a₀) j, ιS b j = ιS₂ ⟨b, h⟩ j :=
    ⟨fun b ↦ if h : l b = a₀ then (ιS₁ ⟨b, h⟩).trans ιT₂ else ιS₂ ⟨b, h⟩,
      fun b h j ↦ by simp [h], fun b h j ↦ by simp [h]⟩
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, R, U, ιT₁.trans ιT₂, ιS, by simp [g1, h1],
    fun a ↦ by simp [g2, h2, Option.map_map], fun a ↦ by simp [g3, h3],
    fun a ↦ by simp [g4, h4], fun r a hr hl ↦ ?_, fun b j j' hj ↦ ?_, fun b j hj ↦ ?_,
    fun b j ↦ ?_, g8, fun b hb ↦ ?_, fun a p hp ↦ ?_,
    fun hT hS ↦ g11 (h11 hT fun b ↦ hS b) fun b ↦ hS b, fun f hf ↦ ?_⟩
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
    · obtain ⟨e1, e2⟩ := h9 ⟨b, h⟩ fun b' hb' ↦ Subtype.ext (hb b' (b'.property.trans h.symm) hb')
      rw [hS₁ b h, g2, e1, g3, e2, Option.map_some, h]
      exact ⟨rfl, rfl⟩
    · rw [hS₂ b h]
      exact g9 ⟨b, h⟩ fun b' hb' hq' ↦ Subtype.ext (hb b' (ιT₁.injective hb') hq')
  · by_cases ha : a = a₀
    · subst ha
      let σ := Equiv.subtypeSubtypeEquivSubtypeInter (fun b ↦ l b = a) (fun b ↦ q b = p)
      obtain ⟨P, e, c, ε, hR, hP⟩ := h10 p (by rwa [Nat.card_congr σ])
      exact ⟨P, σ.symm.toEmbedding.trans e, c, ε, (hR.comp_equiv σ.symm).comp_strictMono hφ₂,
        exists_injective_comp_of_equiv ιT₂ g2 g3 g4 σ
          (fun b ↦ by rw [Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, hS₁ _ b.val.property])
          hP⟩
    · let σ : {b : {b // l b ≠ a₀} // ιT₁ (l b) = ιT₁ a ∧ q b = p} ≃ {b // l b = a ∧ q b = p} :=
        (Equiv.subtypeEquivRight fun _ ↦ by rw [ιT₁.injective.eq_iff]).trans
        (Equiv.subtypeSubtypeEquivSubtype fun h ↦ h.1.trans_ne ha)
      obtain ⟨P, e, c, ε, hR, hP⟩ := g10 (ιT₁ a) p (by rwa [Nat.card_congr σ])
      rw [h4] at hP
      exact ⟨P, σ.symm.toEmbedding.trans e, _, _,
        (hR.of_comp (z := fun b ν ↦ y b.val.val ν) hφ₁.injective).comp_equiv σ.symm,
        exists_injective_comp_of_equiv (Embedding.refl _) (fun _ ↦ by simp [Embedding.coe_refl])
          (fun _ ↦ by simp) (fun _ ↦ by simp) σ
          (fun b ↦ by
            rw [Equiv.trans_apply, Equiv.subtypeSubtypeEquivSubtype_apply_coe,
              Equiv.subtypeEquivRight_apply_coe, hS₂ _ b.val.property, Embedding.coe_refl, id])
          hP⟩
  · rw [g12 f hf, h12 f hf, add_assoc,
      Fintype.sum_subtype_add_sum_subtype (fun b ↦ l b = a₀) fun b ↦ ∑ j, f (V b j)]

end SymplecticGeometry.Floer.BubbleLevelTree

end
