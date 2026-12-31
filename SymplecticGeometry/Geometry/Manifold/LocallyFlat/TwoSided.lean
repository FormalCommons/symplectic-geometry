/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Brown
public import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar

/-!
# Gluing two one-sided collars into a bicollar

This file is a part of Tau Ceti's file `TauCeti/Geometry/Manifold/LocallyFlat/TwoSided.lean`, at
commit `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`: the step of its proof of M. Brown's
bicollaring theorem that glues a collar of a map `f : N → M` on a side `A` and a collar on a side
`B` along `f` into a bicollar of `f` (`TauCeti.exists_isBicollar_of_isCollar`), with the lemmas
that this step uses. Tau Ceti keeps these declarations `private`; here they are public. The only
other change to Tau Ceti's code and text, apart from this module docstring, is that the proofs of
`TauCeti.coe_posBall` and `TauCeti.coe_negBall` are written `(rfl)` in place of `rfl`, since a
public `rfl` lemma may not unfold the definitions `TauCeti.posBall` and `TauCeti.negBall`, whose
bodies are not exported.

## References

* M. Brown, *Locally flat imbeddings of topological manifolds*, Annals of Mathematics 75 (1962),
  331–341.
-/

public section

noncomputable section

namespace TauCeti

open Function Filter Metric Set Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M} {A B : Set M}

section Brown

/-- The map `f`, viewed as a map into the side `A` together with the image of `f`. -/
abbrev sideRestrict (f : N → M) (A : Set M) : N → ↥(A ∪ range f) :=
  codRestrict f (A ∪ range f) fun x => mem_union_right _ (mem_range_self x)

/-- A collar of `f` inside `A ∪ f(N)` lies in `A` at positive depth. -/
theorem coe_mem_of_isCollar {c : N × Ico (0 : ℝ) 1 → ↥(A ∪ range f)}
    (hc : IsCollar (sideRestrict f A) c) {p : N × Ico (0 : ℝ) 1} (hp : (p.2 : ℝ) ≠ 0) :
    (c p : M) ∈ A := by
  rcases (c p).property with h | ⟨y, hy⟩
  · exact h
  · refine absurd ?_ hp
    have hp' : p ∈ c ⁻¹' range (sideRestrict f A) := ⟨y, Subtype.ext hy⟩
    rw [hc.preimage_range] at hp'
    exact congrArg Subtype.val hp'.2

/-- The depth `|s| ∈ [0, 1)` of a point `s` of the open interval `(-1, 1)`. -/
def depth (s : ball (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨|(s : ℝ)|, abs_nonneg _, by
    have hs := mem_ball_zero_iff.1 s.property
    rwa [Real.norm_eq_abs] at hs⟩

/-- The point of `(-1, 1)` at depth `t` on the positive side. -/
def posBall (t : Ico (0 : ℝ) 1) : ball (0 : ℝ) 1 :=
  ⟨t, by simpa [abs_of_nonneg t.property.1] using t.property.2⟩

/-- The point of `(-1, 1)` at depth `t` on the negative side. -/
def negBall (t : Ico (0 : ℝ) 1) : ball (0 : ℝ) 1 :=
  ⟨-t, by simpa [abs_of_nonneg t.property.1] using t.property.2⟩

@[simp] theorem coe_posBall (t : Ico (0 : ℝ) 1) : (posBall t : ℝ) = t := (rfl)

@[simp] theorem coe_negBall (t : Ico (0 : ℝ) 1) : (negBall t : ℝ) = -t := (rfl)

theorem depth_of_coe_eq_zero {s : ball (0 : ℝ) 1} (hs : (s : ℝ) = 0) :
    depth s = ⟨0, by norm_num⟩ :=
  Subtype.ext (by simp [depth, hs])

theorem continuous_depth : Continuous depth :=
  (continuous_abs.comp continuous_subtypeVal).subtype_mk _

theorem continuous_posBall : Continuous posBall :=
  continuous_subtypeVal.subtype_mk _

theorem continuous_negBall : Continuous negBall :=
  continuous_subtypeVal.neg.subtype_mk _

theorem depth_posBall (t : Ico (0 : ℝ) 1) : depth (posBall t) = t :=
  Subtype.ext (abs_of_nonneg t.property.1)

theorem depth_negBall (t : Ico (0 : ℝ) 1) : depth (negBall t) = t :=
  Subtype.ext ((abs_neg _).trans (abs_of_nonneg t.property.1))

theorem posBall_depth {s : ball (0 : ℝ) 1} (hs : 0 ≤ (s : ℝ)) : posBall (depth s) = s :=
  Subtype.ext (abs_of_nonneg hs)

theorem negBall_depth {s : ball (0 : ℝ) 1} (hs : (s : ℝ) ≤ 0) : negBall (depth s) = s :=
  Subtype.ext (by simp [negBall, depth, abs_of_nonpos hs])

/-- Two collars of `f`, on the sides `A` and `B`, glued along `f` to a map `N × (-1, 1) → M`:
nonnegative depths go to the collar on `A`, negative depths to the collar on `B`. -/
def glue (cA : N × Ico (0 : ℝ) 1 → ↥(A ∪ range f))
    (cB : N × Ico (0 : ℝ) 1 → ↥(B ∪ range f)) (q : N × ball (0 : ℝ) 1) : M :=
  if 0 ≤ (q.2 : ℝ) then cA (q.1, depth q.2) else cB (q.1, depth q.2)

variable {cA : N × Ico (0 : ℝ) 1 → ↥(A ∪ range f)} {cB : N × Ico (0 : ℝ) 1 → ↥(B ∪ range f)}

/-- A collar of `f` inside `A ∪ f(N)` is `f` at depth zero. -/
theorem coe_apply_zero_of_isCollar {c : N × Ico (0 : ℝ) 1 → ↥(A ∪ range f)}
    (hc : IsCollar (sideRestrict f A) c) (x : N) : (c (x, ⟨0, by norm_num⟩) : M) = f x :=
  congrArg Subtype.val (hc.apply_zero x)

theorem glue_of_coe_eq_zero (hcA : IsCollar (sideRestrict f A) cA) (x : N)
    {s : ball (0 : ℝ) 1} (hs : (s : ℝ) = 0) : glue cA cB (x, s) = f x := by
  simp only [glue, hs, le_refl, ↓reduceIte, depth_of_coe_eq_zero hs,
    coe_apply_zero_of_isCollar hcA]

theorem glue_mem_left (hcA : IsCollar (sideRestrict f A) cA) (x : N)
    {s : ball (0 : ℝ) 1} (hs : 0 < (s : ℝ)) : glue cA cB (x, s) ∈ A := by
  simp only [glue, hs.le, ↓reduceIte]
  exact coe_mem_of_isCollar hcA (abs_ne_zero.2 hs.ne')

theorem glue_mem_right (hcB : IsCollar (sideRestrict f B) cB) (x : N)
    {s : ball (0 : ℝ) 1} (hs : (s : ℝ) < 0) : glue cA cB (x, s) ∈ B := by
  simp only [glue, hs.not_ge, ↓reduceIte]
  exact coe_mem_of_isCollar hcB (abs_ne_zero.2 hs.ne)

omit [TopologicalSpace M] [TopologicalSpace N] in
theorem glue_posBall (p : N × Ico (0 : ℝ) 1) :
    glue cA cB (p.1, posBall p.2) = cA p := by
  simp only [glue, coe_posBall, p.2.property.1, ↓reduceIte, depth_posBall]

theorem glue_negBall (hcA : IsCollar (sideRestrict f A) cA)
    (hcB : IsCollar (sideRestrict f B) cB) (p : N × Ico (0 : ℝ) 1) :
    glue cA cB (p.1, negBall p.2) = cB p := by
  obtain ⟨x, t⟩ := p
  rcases t.property.1.eq_or_lt with ht | ht
  · have ht' : t = ⟨0, by norm_num⟩ := Subtype.ext ht.symm
    subst ht'
    rw [glue_of_coe_eq_zero hcA x (by simp), coe_apply_zero_of_isCollar hcB]
  · have ht' : ¬ 0 ≤ -(t : ℝ) := by simpa using ht
    simp only [glue, coe_negBall, ht', ↓reduceIte, depth_negBall]

theorem continuous_glue (hcA : IsCollar (sideRestrict f A) cA)
    (hcB : IsCollar (sideRestrict f B) cB) : Continuous (glue cA cB) := by
  refine Continuous.if_le ?_ ?_ continuous_const (continuous_subtypeVal.comp continuous_snd) ?_
  · exact continuous_subtypeVal.comp (hcA.isOpenEmbedding.continuous.comp
      (continuous_fst.prodMk (continuous_depth.comp continuous_snd)))
  · exact continuous_subtypeVal.comp (hcB.isOpenEmbedding.continuous.comp
      (continuous_fst.prodMk (continuous_depth.comp continuous_snd)))
  · rintro ⟨x, s⟩ hs
    simp only [depth_of_coe_eq_zero hs.symm, coe_apply_zero_of_isCollar hcA,
      coe_apply_zero_of_isCollar hcB]

/-- Points of opposite signs are glued to different points: the side `B` meets neither the side
`A` nor the image of `f`. -/
theorem glue_ne (hcB : IsCollar (sideRestrict f B) cB) (hAB : Disjoint A B)
    (hfB : Disjoint (range f) B) {x y : N} {s t : ball (0 : ℝ) 1} (hs : 0 ≤ (s : ℝ))
    (ht : (t : ℝ) < 0) : glue cA cB (x, s) ≠ glue cA cB (y, t) := by
  intro he
  have hB' := glue_mem_right (cA := cA) hcB y ht
  rw [← he] at hB'
  simp only [glue, hs, ↓reduceIte] at hB'
  exact (cA (x, depth s)).property.elim (disjoint_left.1 hAB · hB') (disjoint_left.1 hfB · hB')

theorem injective_glue (hcA : IsCollar (sideRestrict f A) cA)
    (hcB : IsCollar (sideRestrict f B) cB) (hAB : Disjoint A B) (hfB : Disjoint (range f) B) :
    Injective (glue cA cB) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ hxy
  rcases le_or_gt 0 (s : ℝ) with hs | hs <;> rcases le_or_gt 0 (t : ℝ) with ht | ht
  · simp only [glue, hs, ht, ↓reduceIte] at hxy
    obtain ⟨rfl, hd⟩ := Prod.mk.inj (hcA.isOpenEmbedding.injective (Subtype.ext hxy))
    rw [← posBall_depth hs, ← posBall_depth ht, hd]
  · exact absurd hxy (glue_ne hcB hAB hfB hs ht)
  · exact absurd hxy.symm (glue_ne hcB hAB hfB ht hs)
  · simp only [glue, hs.not_ge, ht.not_ge, ↓reduceIte] at hxy
    obtain ⟨rfl, hd⟩ := Prod.mk.inj (hcB.isOpenEmbedding.injective (Subtype.ext hxy))
    rw [← negBall_depth hs.le, ← negBall_depth ht.le, hd]

/-- The image of a set `S` under the glued map is `O ∩ A ∪ O' ∩ B ∪ O ∩ O' ∩ (A ∪ B ∪ range f)`
for any sets `O` and `O'` of `M` such that `O` contains the images of the points of `S` at
nonnegative depth and `O ∩ (A ∪ range f)` lies in the image of `S`, and `O'` contains the images of
the points of `S` at nonpositive depth and `O' ∩ B` lies in the image of `S`. It is used to prove
that the glued map is open (`isOpenMap_glue`). -/
theorem image_glue_eq (hcA : IsCollar (sideRestrict f A) cA)
    (hcB : IsCollar (sideRestrict f B) cB) {S : Set (N × ball (0 : ℝ) 1)} {O O' : Set M}
    (hmemA : ∀ p, p ∈ A ∪ range f → p ∈ O → p ∈ glue cA cB '' S)
    (hmemB : ∀ p, p ∈ B → p ∈ O' → p ∈ glue cA cB '' S)
    (hO_of : ∀ x s, (x, s) ∈ S → 0 ≤ (s : ℝ) → glue cA cB (x, s) ∈ O)
    (hO'_of : ∀ x s, (x, s) ∈ S → (s : ℝ) ≤ 0 → glue cA cB (x, s) ∈ O') :
    glue cA cB '' S = O ∩ A ∪ O' ∩ B ∪ O ∩ O' ∩ (A ∪ B ∪ range f) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, s⟩, hxs, rfl⟩
    rcases lt_trichotomy (s : ℝ) 0 with hs | hs | hs
    · exact Or.inl (Or.inr ⟨hO'_of x s hxs hs.le, glue_mem_right hcB x hs⟩)
    · exact Or.inr ⟨⟨hO_of x s hxs hs.ge, hO'_of x s hxs hs.le⟩,
        Or.inr ⟨x, (glue_of_coe_eq_zero hcA x hs).symm⟩⟩
    · exact Or.inl (Or.inl ⟨hO_of x s hxs hs.le, glue_mem_left hcA x hs⟩)
  · rintro p ((⟨hpO, hpA⟩ | ⟨hpO', hpB⟩) | ⟨⟨hpO, hpO'⟩, (hpA | hpB) | hpR⟩)
    · exact hmemA p (Or.inl hpA) hpO
    · exact hmemB p hpB hpO'
    · exact hmemA p (Or.inl hpA) hpO
    · exact hmemB p hpB hpO'
    · exact hmemA p (Or.inr hpR) hpO

/-- The glued map is open. The image of an open set `S` is relatively open in `A ∪ f(N)` and in
`B ∪ f(N)`, cut out by open sets `O` and `O'` of `M` that contain the same points of `f(N)`. It
is therefore the union of `O ∩ A`, `O' ∩ B` and `O ∩ O' ∩ (A ∪ B ∪ f(N))`. -/
theorem isOpenMap_glue (hcA : IsCollar (sideRestrict f A) cA)
    (hcB : IsCollar (sideRestrict f B) cB) (hA : IsOpen A) (hB : IsOpen B)
    (hW : IsOpen (A ∪ B ∪ range f)) : IsOpenMap (glue cA cB) := by
  intro S hS
  obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 (hcA.isOpenEmbedding.isOpenMap _
    (hS.preimage (continuous_fst.prodMk (continuous_posBall.comp continuous_snd))))
  obtain ⟨O', hO', hOS'⟩ := isOpen_induced_iff.1 (hcB.isOpenEmbedding.isOpenMap _
    (hS.preimage (continuous_fst.prodMk (continuous_negBall.comp continuous_snd))))
  -- A point of `A ∪ f(N)` in `O`, or of `B` in `O'`, is in the image of `S`.
  have hmemA : ∀ p, p ∈ A ∪ range f → p ∈ O → p ∈ glue cA cB '' S := fun p hp hpO => by
    have hp' : (⟨p, hp⟩ : ↥(A ∪ range f)) ∈ ((↑) : ↥(A ∪ range f) → M) ⁻¹' O := hpO
    rw [hOS] at hp'
    obtain ⟨q, hq, hqp⟩ := hp'
    exact ⟨(q.1, posBall q.2), hq, by rw [glue_posBall, hqp]⟩
  have hmemB : ∀ p, p ∈ B → p ∈ O' → p ∈ glue cA cB '' S := fun p hp hpO => by
    have hp' : (⟨p, Or.inl hp⟩ : ↥(B ∪ range f)) ∈ ((↑) : ↥(B ∪ range f) → M) ⁻¹' O' := hpO
    rw [hOS'] at hp'
    obtain ⟨q, hq, hqp⟩ := hp'
    exact ⟨(q.1, negBall q.2), hq, by rw [glue_negBall hcA hcB, hqp]⟩
  -- Conversely, the image of `S` at nonnegative depth lies in `O`, at nonpositive depth in `O'`.
  have hO_of : ∀ x s, (x, s) ∈ S → 0 ≤ (s : ℝ) → glue cA cB (x, s) ∈ O := fun x s hxs hs => by
    have hmem : cA (x, depth s) ∈ ((↑) : ↥(A ∪ range f) → M) ⁻¹' O :=
      hOS ▸ ⟨(x, depth s), by simpa [posBall_depth hs] using hxs, rfl⟩
    simpa only [glue, hs, ↓reduceIte, mem_preimage] using hmem
  have hO'_of : ∀ x s, (x, s) ∈ S → (s : ℝ) ≤ 0 → glue cA cB (x, s) ∈ O' := fun x s hxs hs => by
    have hmem : cB (x, depth s) ∈ ((↑) : ↥(B ∪ range f) → M) ⁻¹' O' :=
      hOS' ▸ ⟨(x, depth s), by simpa [negBall_depth hs] using hxs, rfl⟩
    have hglue : glue cA cB (x, s) = cB (x, depth s) := by
      simpa only [negBall_depth hs] using glue_negBall hcA hcB (x, depth s)
    rwa [mem_preimage, ← hglue] at hmem
  rw [image_glue_eq hcA hcB hmemA hmemB hO_of hO'_of]
  exact ((hO.inter hA).union (hO'.inter hB)).union ((hO.inter hO').inter hW)

/-- Collars of `f` on the sides `A` and `B` glue to a bicollar of `f` with these two sides. -/
theorem exists_isBicollar_of_isCollar (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hfB : Disjoint (range f) B) (hW : IsOpen (A ∪ B ∪ range f))
    (hcA : IsCollar (sideRestrict f A) cA) (hcB : IsCollar (sideRestrict f B) cB) :
    ∃ b : N × ℝ → M, IsBicollar f b ∧ MapsTo b (univ ×ˢ Ioi 0) A ∧
      MapsTo b (univ ×ˢ Iio 0) B := by
  have hg : IsOpenEmbedding (glue cA cB) := .of_continuous_injective_isOpenMap
    (continuous_glue hcA hcB) (injective_glue hcA hcB hAB hfB) (isOpenMap_glue hcA hcB hA hB hW)
  -- Reparametrize `(-1, 1)` as `ℝ` by `t ↦ t / √(1 + t²)`, which preserves the sign.
  let e : ℝ ≃ₜ ball (0 : ℝ) 1 := Homeomorph.unitBall
  have he : ∀ t : ℝ, (e t : ℝ) = (√(1 + ‖t‖ ^ 2))⁻¹ * t := fun t => by
    rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, smul_eq_mul]
  have he0 : ∀ t : ℝ, 0 < (√(1 + ‖t‖ ^ 2))⁻¹ := fun t => inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  refine ⟨glue cA cB ∘ Prod.map id e,
    ⟨hg.comp ((Homeomorph.refl N).prodCongr e).isOpenEmbedding,
      fun x => glue_of_coe_eq_zero hcA x Homeomorph.coe_unitBall_apply_zero⟩, ?_, ?_⟩
  · exact fun p hp => glue_mem_left hcA _ (by rw [he]; exact mul_pos (he0 _) hp.2)
  · exact fun p hp => glue_mem_right hcB _ (by rw [he]; exact mul_neg_of_pos_of_neg (he0 _) hp.2)

end Brown

end TauCeti
