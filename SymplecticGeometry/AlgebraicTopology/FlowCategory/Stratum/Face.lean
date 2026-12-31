/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic

/-!
# Strata that come from a face map

For the face map of a triple `t` at an interior vertex `k`, with source `t'`
(`h : t.IsFace k t'`), `Stratum.face h` carries a stratum of `t'` to a stratum of `t` that does
not keep the vertex `k` [Pardon2016, §7.1]. This file shows that these are all the strata of `t`
that miss `k`, and that each of them comes from a single stratum of `t'`.

## Main definitions and results

* `Stratum.val_j_face_ne`, `Stratum.notMem_vertices_face`: a stratum `s.face h` does not keep the
  vertex `k`.
* `Stratum.unface h s hs`: for a stratum `s` of `t` none of whose vertices is `k`, the stratum
  of `t'` with the same cut points and generators, whose vertices are those of `s` pulled back
  along `h.emb` by its left inverse `h.unemb`.
* `Stratum.face_unface`, `Stratum.unface_face`: `Stratum.unface h` and `Stratum.face h` are
  inverse to each other.
* `Stratum.face_injective`: `Stratum.face h` is injective.
* `Stratum.exists_face_eq_iff`: a stratum of `t` is `s₀.face h` for a stratum `s₀` of `t'`
  exactly when none of its vertices is `k`.
* `Stratum.exists_face_eq_of_ℓ_lt`: a stratum of `t` that misses a vertex of `t.σ` is the image
  of a stratum along a face map into `t`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

universe v u

namespace SymplecticGeometry

open SemiSSet

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {t t' : Triple P} {k : ℕ}

namespace Stratum

variable (h : t.IsFace k t')

/-- `Stratum.face h` is injective: a stratum of `t'` is determined by the vertices and cut pairs
of the stratum it gives, which are its own carried into `t` injectively. -/
theorem face_injective : Function.Injective (face (t' := t') h) := fun s₁ s₂ e ↦
  ext_of_vertices_cuts
    (Set.image_injective.2 h.emb.injective (by rw [← vertices_face, ← vertices_face, e]))
    (Set.image_injective.2 (Generators.sigma_map_cast_injective h.emb.injective h.vertex_eq)
      (by rw [← cuts_face, ← cuts_face, e]))

/-- Two strata of `t'` give the same stratum of `t` along a face map only when they are equal. -/
@[simp]
theorem face_inj {s₁ s₂ : Stratum t'} : s₁.face h = s₂.face h ↔ s₁ = s₂ :=
  (face_injective h).eq_iff

/-- The vertices of a stratum given by a face map at `k` are not `k`. -/
lemma val_j_face_ne (s : Stratum t') (x : Fin ((s.face h).ℓ + 1)) :
    ((s.face h).j x : ℕ) ≠ k := by
  have : (s.face h).j x ∈ Set.range h.emb := ⟨_, (j_face h s x).symm⟩
  rwa [h.range_emb] at this

/-- A stratum given by a face map at `k` does not keep the vertex `k`. -/
lemma notMem_vertices_face (s : Stratum t') :
    (⟨k, by have := h.lt_n; omega⟩ : Fin (t.n + 1)) ∉ (s.face h).vertices := by
  rw [vertices_def]
  exact fun ⟨x, hx⟩ ↦ val_j_face_ne h s x (congrArg Fin.val hx)

variable {h} {s : Stratum t} (hs : ∀ x, (s.j x : ℕ) ≠ k)

include hs in
private lemma unemb_j_strictMono : StrictMono (h.unemb ∘ s.j) := fun x y hxy ↦ by
  rw [← h.emb.lt_iff_lt, Function.comp_apply, Function.comp_apply, h.emb_unemb (hs _),
    h.emb_unemb (hs _)]
  exact s.j.strictMono hxy

include hs in
private lemma vertex_unemb_j (x : Fin (s.ℓ + 1)) :
    vertex t.σ (s.j x) = vertex t'.σ (h.unemb (s.j x)) := by
  rw [h.vertex_eq, h.emb_unemb (hs _)]

variable (h s) in
/-- The stratum of the source `t'` of the face map of `t` at `k` that gives a stratum `s` of `t`
none of whose vertices is `k` (`Stratum.face_unface`): the same cut points and generators, with
the vertices of `s` pulled back along `h.emb` by `h.unemb`. -/
def unface : Stratum t' where
  ℓ := s.ℓ
  j := OrderEmbedding.ofStrictMono _ (unemb_j_strictMono (h := h) hs)
  j_zero := h.emb.injective <| by
    rw [OrderEmbedding.coe_ofStrictMono, Function.comp_apply, h.emb_unemb (hs _), s.j_zero,
      h.emb_zero]
  j_last := h.emb.injective <| by
    rw [OrderEmbedding.coe_ofStrictMono, Function.comp_apply, h.emb_unemb (hs _), s.j_last,
      h.emb_last]
  m := s.m
  one_le_m := s.one_le_m
  a := s.a
  a_zero := s.a_zero
  a_last := s.a_last
  p i := P.cast (vertex_unemb_j (h := h) hs _) (s.p i)
  p_zero := (Generators.cast_heq _ _).trans (s.p_zero.trans h.p_heq.symm)
  p_last := (Generators.cast_heq _ _).trans (s.p_last.trans h.q_heq.symm)
  lt i hi := (Generators.a_cast _ _).trans_lt
    ((s.lt i hi).trans_eq (Generators.a_cast _ _).symm)

variable (h)

@[simp]
lemma ℓ_unface : (s.unface h hs).ℓ = s.ℓ := (rfl)

@[simp]
lemma m_unface : (s.unface h hs).m = s.m := (rfl)

/-- The vertices of `s.unface h hs`, carried into `t.σ` by `h.emb`, are those of `s`. -/
@[simp]
lemma emb_j_unface (x : Fin ((s.unface h hs).ℓ + 1)) :
    h.emb ((s.unface h hs).j x) = s.j (Fin.cast (congrArg (· + 1) (s.ℓ_unface h hs)) x) :=
  h.emb_unemb (hs x)

/-- The cut points of `s.unface h hs` are those of `s`. -/
@[simp]
lemma val_a_unface (i : Fin ((s.unface h hs).m + 1)) :
    ((s.unface h hs).a i : ℕ) = s.a (Fin.cast (congrArg (· + 1) (s.m_unface h hs)) i) := (rfl)

/-- The generators of `s.unface h hs` are those of `s`. -/
lemma p_unface_heq (i : Fin ((s.unface h hs).m + 1)) :
    (s.unface h hs).p i ≍ s.p (Fin.cast (congrArg (· + 1) (s.m_unface h hs)) i) :=
  Generators.cast_heq _ _

/-- The stratum given by `s.unface h hs` along the face map is `s`. -/
@[simp]
theorem face_unface : (s.unface h hs).face h = s := by
  refine ext_of_vertices_cuts ?_ ?_
  · rw [vertices_face, vertices_def, vertices_def, ← Set.range_comp,
      ← (finCongr (congrArg (· + 1) (s.ℓ_unface h hs))).surjective.range_comp s.j]
    exact congrArg Set.range (funext (emb_j_unface h hs))
  · rw [cuts_face, cuts_def, cuts_def, ← Set.range_comp,
      ← (finCongr (congrArg (· + 1) (s.m_unface h hs))).surjective.range_comp s.cut]
    refine congrArg Set.range (funext fun i ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, cut_def, cut_def, finCongr_apply]
    refine Sigma.ext ((emb_j_unface h hs _).trans (congrArg s.j (Fin.ext ?_))) ?_
    · simp
    · exact (Generators.cast_heq _ _).trans (p_unface_heq h hs i)

/-- A stratum of the source `t'` of a face map is the one that its image along the face map
comes from. -/
@[simp]
theorem unface_face (s : Stratum t') : (s.face h).unface h (val_j_face_ne h s) = s :=
  face_injective h (face_unface h _)

/-- A stratum of `t` comes from a stratum of the source `t'` of the face map of `t` at `k`
exactly when none of its vertices is `k`. -/
theorem exists_face_eq_iff (s : Stratum t) :
    (∃ s₀ : Stratum t', s₀.face h = s) ↔ ∀ x, (s.j x : ℕ) ≠ k :=
  ⟨fun ⟨s₀, e⟩ ↦ e ▸ val_j_face_ne h s₀, fun hs ↦ ⟨s.unface h hs, face_unface h hs⟩⟩

/-- A stratum of `t` that keeps fewer than all `t.n + 1` vertices of `t.σ` comes, along the face
map of `t` at a vertex that it misses, from a stratum of the source of that face map. -/
theorem exists_face_eq_of_ℓ_lt {s : Stratum t} (hℓ : s.ℓ < t.n) :
    ∃ (t' : Triple P) (k : ℕ) (h : t.IsFace k t') (s₀ : Stratum t'), s₀.face h = s := by
  obtain ⟨v, hv⟩ := s.exists_notMem_vertices_of_ℓ_lt hℓ
  have hf := Triple.isFace_face t v (Fin.pos_iff_ne_zero.2 (s.ne_zero_of_notMem_vertices hv))
    (Fin.val_lt_last (s.ne_last_of_notMem_vertices hv))
  exact ⟨_, _, hf, (exists_face_eq_iff hf s).2 fun x hx ↦
    hv ((mem_vertices _).2 ⟨x, Fin.ext hx⟩)⟩

end Stratum

end SymplecticGeometry

end
