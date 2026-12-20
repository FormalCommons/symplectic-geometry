/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Face
import Mathlib.Order.Fin.Tuple
import TauCeti.Data.Fin.Basic

/-!
# Adding a vertex to a stratum

For a stratum `s` of a triple `t` (`Stratum t`, in
`SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic`) and a vertex `v` of `t.σ`
that `s` does not keep, `Stratum.addVertex` is the stratum with the vertices of `s` and `v`, and
the same cut pairs [Pardon2016, §7.1].

## Main definitions and results

* `Stratum.indexAbove`: the index of the first kept vertex above `v`, characterized by
  `Stratum.j_lt_iff_lt_indexAbove` and, as the only such index, `Stratum.indexAbove_eq_iff`.
* `Stratum.addVertex`: the stratum with `v` inserted among the kept vertices at that index, with
  its kept vertices, cut points, generators and cut pairs at each index
  (`Stratum.j_addVertex_succAbove`, `Stratum.j_addVertex_indexAbove`, `Stratum.a_addVertex`,
  `Stratum.p_addVertex_heq`, `Stratum.cut_addVertex`).
* `Stratum.vertices_addVertex`, `Stratum.cuts_addVertex`: its vertices are those of `s` and `v`,
  and its cut pairs are those of `s`; `Stratum.codim_addVertex`: its codimension is one less.
* `Stratum.addVertexIndex`: the index of the factor of `s` whose vertices surround `v`,
  characterized by `Stratum.addVertexIndex_eq_iff`, and `0` for a stratum with a single factor
  (`Stratum.val_addVertexIndex_of_m_eq_one`, `Stratum.castSucc_addVertexIndex_of_m_eq_one`);
  `Stratum.factors_addVertex` (through a given split: `Stratum.factors_addVertex_of_eq_append`):
  the factors of `s.addVertex hv` are those of `s`, except at that index, where
  `Stratum.isFace_factor_addVertex` makes the factor of `s` the source of a face map
  into the factor of `s.addVertex hv`, its source
  `Triple.face` (`Stratum.factor_eq_face_factor_addVertex`).
* `Stratum.addVertex_comm`: adding two vertices in either order gives the same stratum.
  `Stratum.addVertexIndex_addVertex` and `Stratum.val_indexAbove_addVertex` say how adding one
  vertex changes the factor and the index of the other, and `Stratum.factor_addVertex_comm` and
  `Stratum.factors_addVertex_addVertex_of_lt` give the factors of the result.
* `Stratum.indexAbove_face_top`, `Stratum.addVertex_face_top`: for a face map
  `h : t.IsFace k t'`, the first vertex of `(top t').face h` above `k`, which that stratum misses
  by `Stratum.notMem_vertices_face`, has index `k`, and adding `k` gives the top stratum.
* `Stratum.embLeft_notMem_vertices_prod_face`, `Stratum.indexAbove_prod_face_top_left`,
  `Stratum.addVertexIndex_prod_face_top_left`, and the same with `right`: for a product map
  `h : t.IsProd t₁ t₂` and a face map into one of its sources, the stratum
  `Stratum.prod h ((top t₁').face h₁) (top t₂)` misses the vertex of that face map; the index of
  the first kept vertex above it, and that of the factor around it.
* `Stratum.emb_notMem_vertices_face`, `Stratum.val_indexAbove_face`,
  `Stratum.addVertexIndex_face`, `Stratum.addVertex_face`: for a face map `h`, a vertex that
  a stratum `s` misses is carried to one that `s.face h` misses, with the same index and in the
  factor of the same index, and adding it to `s.face h` gives the face of `s` with the vertex
  added.
* `Stratum.embLeft_notMem_vertices_prod`, `Stratum.val_indexAbove_prod_left`,
  `Stratum.val_addVertexIndex_prod_left`, `Stratum.addVertex_prod_left`, and the same with
  `right`: a vertex that one of the strata `s₁`, `s₂` misses is missed by `Stratum.prod h s₁ s₂`,
  with the index above it and the factor around it shifted as the product shifts those of `s₁`
  and `s₂`, and adding it to the product gives the product with the vertex added to that stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

universe v u

namespace SymplecticGeometry

open SemiSSet

namespace Stratum

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {t : Triple P} (s : Stratum t)

variable {v : Fin (t.n + 1)} (hv : v ∉ s.vertices)
include hv

/-- For a vertex `v` of `t.σ` that a stratum does not keep, the index of the first kept vertex
above `v`: the kept vertices below `v` are exactly those of smaller index
(`j_lt_iff_lt_indexAbove`). Such an index exists, since `v` lies below the last kept vertex,
which is the last vertex of `t.σ`. -/
def indexAbove : Fin (s.ℓ + 1) :=
  Fin.find (fun k ↦ v < s.j k) ⟨Fin.last s.ℓ, by
    simpa [s.j_last] using lt_of_le_of_ne (Fin.le_last v) (s.ne_last_of_notMem_vertices hv)⟩

/-- The kept vertices below a vertex `v` that is not kept are those of index less than
`s.indexAbove hv`. -/
lemma j_lt_iff_lt_indexAbove (k : Fin (s.ℓ + 1)) : s.j k < v ↔ k < s.indexAbove hv := by
  rw [indexAbove, Fin.lt_find_iff]
  exact ⟨fun h m hm ↦ not_lt.2 ((s.j.monotone hm).trans h.le),
    fun h ↦ lt_of_le_of_ne (not_lt.1 (h k le_rfl)) fun hk ↦ hv (hk ▸ s.j_mem_vertices k)⟩

/-- `s.indexAbove hv` is the only index `k` such that the kept vertices below `v` are those of
index less than `k`. -/
lemma indexAbove_eq_iff (k : Fin (s.ℓ + 1)) :
    s.indexAbove hv = k ↔ ∀ k', s.j k' < v ↔ k' < k := by
  refine ⟨fun h k' ↦ h ▸ s.j_lt_iff_lt_indexAbove hv k', fun h ↦ eq_of_forall_lt_iff fun k' ↦ ?_⟩
  rw [← s.j_lt_iff_lt_indexAbove hv, h]

/-- A vertex that is not kept lies above the first vertex, so it gets a positive index. -/
lemma indexAbove_ne_zero : s.indexAbove hv ≠ 0 := by
  simp [indexAbove, s.j_zero]

/-- Inserting `v` into the kept vertices at the index `s.indexAbove hv` keeps them in increasing
order. -/
lemma strictMono_insertNth_indexAbove :
    StrictMono (Fin.insertNth (α := fun _ ↦ Fin (t.n + 1)) (s.indexAbove hv).castSucc v s.j) := by
  refine (Fin.strictMono_insertNth_iff ..).2 ⟨s.j.strictMono, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · exact (s.j_lt_iff_lt_indexAbove hv k).2 (Fin.castSucc_lt_castSucc_iff.1 hk)
  · refine lt_of_le_of_ne (le_of_not_gt fun h ↦ ?_) fun h ↦ hv (h ▸ s.j_mem_vertices k)
    exact (Fin.castSucc_le_castSucc_iff.1 hk).not_gt ((s.j_lt_iff_lt_indexAbove hv k).1 h)

/-- The stratum obtained from `s` by adding a vertex `v` of `t.σ` that it does not keep, with the
same cut pairs [Pardon2016, §7.1]. The vertex `v` gets the index `k = s.indexAbove hv`; the
kept vertices of index at least `k`, and the cut points among them, move up by one. -/
@[expose] def addVertex : Stratum t where
  ℓ := s.ℓ + 1
  j := OrderEmbedding.ofStrictMono _ (s.strictMono_insertNth_indexAbove hv)
  j_zero := by
    rw [OrderEmbedding.coe_ofStrictMono,
      ← Fin.succAbove_ne_zero_zero (Fin.castSucc_ne_zero_iff.2 (s.indexAbove_ne_zero hv)),
      Fin.insertNth_apply_succAbove, s.j_zero]
  j_last := by
    rw [OrderEmbedding.coe_ofStrictMono,
      ← Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _),
      Fin.insertNth_apply_succAbove, s.j_last]
  m := s.m
  one_le_m := s.one_le_m
  a := (Fin.succAboveOrderEmb (s.indexAbove hv).castSucc).toOrderHom.comp s.a
  a_zero := by
    simp [s.a_zero,
      Fin.succAbove_ne_zero_zero (Fin.castSucc_ne_zero_iff.2 (s.indexAbove_ne_zero hv))]
  a_last := by simp [s.a_last]
  p i := P.cast (congrArg (vertex t.σ) (by simp)) (s.p i)
  p_zero := (Generators.cast_heq _ _).trans s.p_zero
  p_last := (Generators.cast_heq _ _).trans s.p_last
  lt i h := by
    simpa only [Generators.a_cast] using s.lt i (Fin.succAbove_right_injective h)

@[simp]
lemma ℓ_addVertex : (s.addVertex hv).ℓ = s.ℓ + 1 := (rfl)

@[simp]
lemma m_addVertex : (s.addVertex hv).m = s.m := (rfl)

/-- The kept vertices of `s.addVertex hv` are those of `s` with `v` inserted at the index
`s.indexAbove hv`. -/
lemma coe_j_addVertex :
    ⇑(s.addVertex hv).j =
      Fin.insertNth (α := fun _ ↦ Fin (t.n + 1)) (s.indexAbove hv).castSucc v s.j :=
  (rfl)

/-- The kept vertices of `s.addVertex hv` other than `v` are those of `s`, with their indices
moved past `s.indexAbove hv`. -/
@[simp]
lemma j_addVertex_succAbove (k : Fin (s.ℓ + 1)) :
    (s.addVertex hv).j ((s.indexAbove hv).castSucc.succAbove k) = s.j k := by
  rw [coe_j_addVertex, Fin.insertNth_apply_succAbove]

/-- The added vertex `v` has the index `s.indexAbove hv` in `s.addVertex hv`. -/
lemma j_addVertex_indexAbove : (s.addVertex hv).j (s.indexAbove hv).castSucc = v := by
  rw [coe_j_addVertex, Fin.insertNth_apply_same]

/-- The cut points of `s.addVertex hv` are those of `s`, moved past the added vertex. -/
@[simp]
lemma a_addVertex (i : Fin (s.m + 1)) :
    (s.addVertex hv).a i = (s.indexAbove hv).castSucc.succAbove (s.a i) :=
  (rfl)

/-- The generators of `s.addVertex hv` are those of `s`. -/
lemma p_addVertex_heq (i : Fin (s.m + 1)) : (s.addVertex hv).p i ≍ s.p i :=
  Generators.cast_heq (congrArg (vertex t.σ) (s.j_addVertex_succAbove hv (s.a i)).symm) (s.p i)

/-- Adding a vertex does not change the cut pair at any cut point. -/
@[simp]
lemma cut_addVertex (i : Fin (s.m + 1)) : (s.addVertex hv).cut i = s.cut i := by
  rw [cut_def]
  -- `a_addVertex` holds by `rfl`, so `j_addVertex_succAbove` states the equality of vertices
  exact ((s.addVertex hv).cut_def i).trans
    (Sigma.ext (s.j_addVertex_succAbove hv (s.a i)) (s.p_addVertex_heq hv i))

/-- Adding a vertex lowers the codimension by one. -/
lemma codim_addVertex : (s.addVertex hv).codim + 1 = s.codim := by
  have := (s.addVertex hv).ℓ_le
  simp only [codim_def, ℓ_addVertex, m_addVertex] at this ⊢
  omega

/-- Adding a vertex `v` adds `v` to the kept vertices. -/
@[simp]
lemma vertices_addVertex : (s.addVertex hv).vertices = insert v s.vertices := by
  rw [vertices_def, vertices_def, coe_j_addVertex]
  exact Fin.range_insertNth ..

/-- Adding a vertex does not change the cut pairs. -/
@[simp]
lemma cuts_addVertex : (s.addVertex hv).cuts = s.cuts := by
  rw [cuts_def, cuts_def]
  exact congrArg Set.range (funext (s.cut_addVertex hv))

/-- A kept vertex of `s` is a kept vertex of `s.addVertex hv`, at the same index if it lies below
`v` and at the next one otherwise. -/
lemma j_addVertex_mk (y : ℕ) (hy : y < s.ℓ + 1) :
    (s.addVertex hv).j ⟨if y < s.indexAbove hv then y else y + 1, by split_ifs <;> simp <;> omega⟩ =
      s.j ⟨y, hy⟩ := by
  rw [← s.j_addVertex_succAbove hv ⟨y, hy⟩]
  congr 1; ext; simp [Fin.val_succAbove]

/-! ### The factor that receives the added vertex -/

/-- The index of the factor of `s` whose vertices surround the vertex `v` that `s.addVertex hv`
adds: the first factor whose last cut point is at least `s.indexAbove hv`. -/
def addVertexIndex : Fin s.m :=
  Fin.find (fun c ↦ s.indexAbove hv ≤ s.a c.succ) ⟨⟨s.m - 1, by have := s.one_le_m; omega⟩, by
    rw [show (⟨s.m - 1, _⟩ : Fin s.m).succ = Fin.last s.m from
      Fin.ext (by simp; have := s.one_le_m; omega), s.a_last]
    exact Fin.le_last _⟩

/-- The factor `s.addVertexIndex hv` ends at or above the index of `v`. -/
lemma indexAbove_le_a_addVertexIndex :
    s.indexAbove hv ≤ s.a (s.addVertexIndex hv).succ :=
  Fin.find_spec (p := fun c ↦ s.indexAbove hv ≤ s.a c.succ) _

/-- A stratum with a single factor receives every added vertex in that factor. -/
lemma val_addVertexIndex_of_m_eq_one (hm : s.m = 1) : (s.addVertexIndex hv : ℕ) = 0 := by
  have := (s.addVertexIndex hv).isLt
  omega

/-- On a stratum with a single factor, the factor that receives an added vertex starts at the
cut point `0`: `Stratum.val_addVertexIndex_of_m_eq_one` as an equality in `Fin (s.m + 1)`. -/
lemma castSucc_addVertexIndex_of_m_eq_one (hm : s.m = 1) : (s.addVertexIndex hv).castSucc = 0 :=
  Fin.ext (s.val_addVertexIndex_of_m_eq_one hv hm)

/-- The factor `s.addVertexIndex hv` starts below the index of `v`. -/
lemma a_addVertexIndex_lt_indexAbove :
    s.a (s.addVertexIndex hv).castSucc < s.indexAbove hv := by
  by_cases hc : (s.addVertexIndex hv : ℕ) = 0
  · rw [show (s.addVertexIndex hv).castSucc = 0 from Fin.ext hc, s.a_zero]
    exact Fin.pos_iff_ne_zero.2 (s.indexAbove_ne_zero hv)
  · have := Fin.find_min (p := fun c ↦ s.indexAbove hv ≤ s.a c.succ) _
      (j := ⟨s.addVertexIndex hv - 1, by omega⟩) 
      (show _ < s.addVertexIndex hv from Fin.lt_def.2 (by simp; omega))
    rw [not_le] at this
    convert this using 3
    ext; simp; omega

/-- `s.addVertexIndex hv` is the only factor of `s` that starts below the index of `v` and ends
at or above it. -/
lemma addVertexIndex_eq_iff (c : Fin s.m) :
    s.addVertexIndex hv = c ↔ s.a c.castSucc < s.indexAbove hv ∧ s.indexAbove hv ≤ s.a c.succ := by
  refine ⟨fun h ↦ h ▸ ⟨s.a_addVertexIndex_lt_indexAbove hv, s.indexAbove_le_a_addVertexIndex hv⟩,
    fun ⟨hlt, hle⟩ ↦ ?_⟩
  rcases lt_trichotomy (s.addVertexIndex hv) c with h | h | h
  · exact absurd ((s.indexAbove_le_a_addVertexIndex hv).trans
      (s.a.monotone (Fin.succ_le_castSucc_iff.2 h))) hlt.not_ge
  · exact h
  · exact absurd ((s.a.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt
      (s.a_addVertexIndex_lt_indexAbove hv)) hle.not_gt

/-- The cut points of `s.addVertex hv`, as indices of its kept vertices: those of `s` below the
index of `v` stay, and the others move up by one. -/
lemma val_a_addVertex (x : Fin (s.m + 1)) :
    ((s.addVertex hv).a x : ℕ) =
      if (s.a x : ℕ) < s.indexAbove hv then (s.a x : ℕ) else (s.a x : ℕ) + 1 := by
  rw [a_addVertex, Fin.val_succAbove]; simp

/-- `val_a_addVertex` for indices that are equal as natural numbers, but may be stated as
indices of different types: inside proofs, the indices of `s.addVertex hv` are those of `s`
only up to unfolding `m_addVertex`. -/
lemma val_a_addVertex_of_val_eq {x : Fin (s.m + 1)} {y : Fin ((s.addVertex hv).m + 1)}
    (h : (x : ℕ) = y) : ((s.addVertex hv).a y : ℕ) =
      if (s.a x : ℕ) < s.indexAbove hv then (s.a x : ℕ) else (s.a x : ℕ) + 1 := by
  obtain rfl : y = x := Fin.ext h.symm
  exact s.val_a_addVertex hv y

/-- A factor of `s.addVertex hv` whose cut points both lie below the index of `v`, or both at
or above it, is the factor of `s` with the same index. -/
lemma factor_addVertex_eq (c : Fin s.m)
    (hc : (s.a c.succ : ℕ) < s.indexAbove hv ∨ s.indexAbove hv ≤ (s.a c.castSucc : ℕ)) :
    (s.addVertex hv).factor c = s.factor c := by
  have hle := s.a_castSucc_le_succ c
  have hn : ((s.addVertex hv).factor c).n = (s.factor c).n := by
    have e₁ := s.val_a_addVertex_of_val_eq hv (x := c.castSucc)
      (y := Fin.castSucc (n := (s.addVertex hv).m) c) rfl
    have e₂ := s.val_a_addVertex_of_val_eq hv (x := c.succ)
      (y := Fin.succ (n := (s.addVertex hv).m) c) rfl
    rw [show ((s.addVertex hv).factor c).n = _ from (s.addVertex hv).n_factor c, n_factor]
    split_ifs at e₁ e₂ <;> omega
  refine factor_eq_factor _ _ _ hn (fun x hx ↦ ?_) (s.p_addVertex_heq hv _)
    (s.p_addVertex_heq hv _)
  have e₁ := s.val_a_addVertex_of_val_eq hv (x := c.castSucc)
    (y := Fin.castSucc (n := (s.addVertex hv).m) c) rfl
  have hx' : x ≤ (s.factor c).n := hx.trans_eq hn
  rw [n_factor] at hx'
  refine ((s.addVertex hv).factorEmb_apply c _).trans ?_
  rw [factorEmb_apply]
  refine Eq.trans ?_ (s.j_addVertex_mk hv _ _)
  congr 1; ext
  simp only
  split_ifs at e₁ ⊢ <;> omega

/-- The factors of `s.addVertex hv` before the one that receives `v` are those of `s`. -/
lemma factor_addVertex_of_lt {c : Fin s.m} (hc : c < s.addVertexIndex hv) :
    (s.addVertex hv).factor c = s.factor c :=
  s.factor_addVertex_eq hv c (.inl (lt_of_le_of_lt
    (Fin.le_def.1 (s.a.monotone (Fin.succ_le_castSucc_iff.2 hc)))
    (s.a_addVertexIndex_lt_indexAbove hv)))

/-- The factors of `s.addVertex hv` after the one that receives `v` are those of `s`. -/
lemma factor_addVertex_of_gt {c : Fin s.m} (hc : s.addVertexIndex hv < c) :
    (s.addVertex hv).factor c = s.factor c :=
  s.factor_addVertex_eq hv c (.inr ((s.indexAbove_le_a_addVertexIndex hv).trans
    (Fin.le_def.1 (s.a.monotone (Fin.succ_le_castSucc_iff.2 hc)))))

/-- The factor of `s.addVertex hv` that receives `v` starts where the factor of `s` with the same
index does. -/
lemma val_a_addVertex_castSucc_addVertexIndex :
    ((s.addVertex hv).a (Fin.castSucc (n := (s.addVertex hv).m) (s.addVertexIndex hv)) : ℕ) =
      s.a (s.addVertexIndex hv).castSucc :=
  (s.val_a_addVertex_of_val_eq hv (x := (s.addVertexIndex hv).castSucc) rfl).trans
    (ite_eq_left (Fin.lt_def.1 (s.a_addVertexIndex_lt_indexAbove hv)))

/-- The factor of `s.addVertex hv` that receives `v` ends one index after the factor of `s` with
the same index does. -/
lemma val_a_addVertex_succ_addVertexIndex :
    ((s.addVertex hv).a (Fin.succ (n := (s.addVertex hv).m) (s.addVertexIndex hv)) : ℕ) =
      s.a (s.addVertexIndex hv).succ + 1 :=
  (s.val_a_addVertex_of_val_eq hv (x := (s.addVertexIndex hv).succ) rfl).trans
    (ite_eq_right (not_lt.2 (Fin.le_def.1 (s.indexAbove_le_a_addVertexIndex hv))))

/-- The factor of `s.addVertex hv` that receives `v` has one vertex more than the factor of `s`
with the same index. -/
lemma n_factor_addVertex_addVertexIndex :
    ((s.addVertex hv).factor (s.addVertexIndex hv)).n =
      s.a (s.addVertexIndex hv).succ + 1 - s.a (s.addVertexIndex hv).castSucc := by
  rw [show ((s.addVertex hv).factor (s.addVertexIndex hv)).n = _ from
      (s.addVertex hv).n_factor _, val_a_addVertex_castSucc_addVertexIndex,
    val_a_addVertex_succ_addVertexIndex]

/-- The factor of `s` that receives `v` is the source of the face map, at the position of `v`,
into the factor of `s.addVertex hv` with the same index. -/
lemma factor_eq_face_factor_addVertex
    (h₀ : 0 < s.indexAbove hv - (s.a (s.addVertexIndex hv).castSucc : ℕ))
    (h₁ : s.indexAbove hv - (s.a (s.addVertexIndex hv).castSucc : ℕ) <
      ((s.addVertex hv).factor (s.addVertexIndex hv)).n) :
    s.factor (s.addVertexIndex hv) =
      ((s.addVertex hv).factor (s.addVertexIndex hv)).face _ h₀ h₁ := by
  have e₁ := s.val_a_addVertex_castSucc_addVertexIndex hv
  have hN := s.n_factor_addVertex_addVertexIndex hv
  have hle := s.a_castSucc_le_succ (s.addVertexIndex hv)
  have hn : (s.factor (s.addVertexIndex hv)).n =
      ((s.addVertex hv).factor (s.addVertexIndex hv)).n - 1 := by
    rw [hN, n_factor]; omega
  refine s.factor_eq_of_σ_heq_face _ (hn.trans (Triple.n_face ..).symm) (Triple.n_face ..) _
    (heq_of_eq (face_face ..)) (fun x hx ↦ ?_)
    ((s.p_addVertex_heq hv _).symm.trans (((s.addVertex hv).p_factor_heq _).symm.trans
      (Triple.p_face_heq ..).symm))
    ((s.p_addVertex_heq hv _).symm.trans (((s.addVertex hv).q_factor_heq _).symm.trans
      (Triple.q_face_heq ..).symm))
  rw [n_factor] at hx
  refine (s.factorEmb_apply _ _).trans ((s.j_addVertex_mk hv _ _).symm.trans
    (Eq.trans ?_ ((s.addVertex hv).factorEmb_apply _ _).symm))
  congr 1; ext
  simp only [e₁, RelEmbedding.coe_toEmbedding]
  rw [Fin.val_omitOrderEmb]
  dsimp only
  split_ifs <;> omega

/-- The factor of `s.addVertex hv` that receives `v` is the target of the face map, at the
position of `v` in it, from the factor of `s` with the same index. -/
lemma isFace_factor_addVertex :
    ((s.addVertex hv).factor (s.addVertexIndex hv)).IsFace
      (s.indexAbove hv - s.a (s.addVertexIndex hv).castSucc)
      (s.factor (s.addVertexIndex hv)) := by
  have hlt := Fin.lt_def.1 (s.a_addVertexIndex_lt_indexAbove hv)
  have hle := Fin.le_def.1 (s.indexAbove_le_a_addVertexIndex hv)
  have hN := s.n_factor_addVertex_addVertexIndex hv
  rw [s.factor_eq_face_factor_addVertex hv (by omega) (by rw [hN]; omega)]
  exact Triple.isFace_face ..

/-- The factors of `s.addVertex hv`: those of `s`, except that the factor that receives `v`
replaces the one of `s` with the same index. -/
lemma factors_addVertex :
    (s.addVertex hv).factors = s.factors.take (s.addVertexIndex hv) ++
      (s.addVertex hv).factor (s.addVertexIndex hv) ::
        s.factors.drop (s.addVertexIndex hv + 1) := by
  set c := s.addVertexIndex hv
  have hl : (s.factors.take c).length = c := by simp
  refine List.ext_getElem (by simp; omega) fun k hk hk' ↦ ?_
  simp only [length_factors, m_addVertex] at hk
  rw [getElem_factors]
  rcases lt_trichotomy k c with h | h | h
  · rw [List.getElem_append_left (by rw [hl]; omega), List.getElem_take, getElem_factors]
    exact s.factor_addVertex_of_lt hv (c := ⟨k, hk⟩) h
  · rw [List.getElem_append_right (by rw [hl]; omega)]
    simp only [hl, h, Nat.sub_self, List.getElem_cons_zero]
    rfl
  · rw [List.getElem_append_right (by rw [hl]; omega)]
    simp only [hl, show k - c = k - (c + 1) + 1 by omega, List.getElem_cons_succ,
      List.getElem_drop, getElem_factors]
    refine (s.factor_addVertex_of_gt hv (c := ⟨k, hk⟩) h).trans ?_
    congr 2; omega

/-- `Stratum.factors_addVertex` through a given split of the factors of `s` around the factor
that receives `v`: the factor of `s.addVertex hv` with the same index replaces it. -/
lemma factors_addVertex_of_eq_append {pre post : List (Triple P)} {u : Triple P}
    (hs : s.factors = pre ++ u :: post) (hpre : pre.length = s.addVertexIndex hv) :
    (s.addVertex hv).factors =
      pre ++ (s.addVertex hv).factor (s.addVertexIndex hv) :: post := by
  rw [factors_addVertex, hs, ← hpre, List.take_left' rfl, List.drop_length_add_append,
    List.drop_succ_cons, List.drop_zero]

/-- The factors of `s.addVertex hv` up to the one that receives `v` are those of `s`. -/
lemma take_factors_addVertex_of_le {c : ℕ} (hc : c ≤ s.addVertexIndex hv) :
    (s.addVertex hv).factors.take c = s.factors.take c := by
  rw [factors_addVertex, List.take_append_of_le_length (by simpa using hc), List.take_take,
    min_eq_left hc]

/-- The factors of `s.addVertex hv` after the one that receives `v` are those of `s`. -/
lemma drop_factors_addVertex_of_lt {d : ℕ} (hd : (s.addVertexIndex hv : ℕ) < d) :
    (s.addVertex hv).factors.drop d = s.factors.drop d := by
  have hc : (s.addVertexIndex hv : ℕ) ≤ s.m := (s.addVertexIndex hv).isLt.le
  rw [factors_addVertex, List.drop_append, List.drop_eq_nil_of_le (by simp; omega),
    List.nil_append, List.length_take, length_factors, min_eq_left hc,
    show d - s.addVertexIndex hv = d - s.addVertexIndex hv - 1 + 1 by omega, List.drop_succ_cons,
    List.drop_drop]
  congr 1; omega

/-- The factors of `s.addVertex hv` before the one that receives `v` are those of `s`. -/
@[simp]
lemma take_factors_addVertex :
    (s.addVertex hv).factors.take (s.addVertexIndex hv) =
      s.factors.take (s.addVertexIndex hv) :=
  s.take_factors_addVertex_of_le hv le_rfl

/-- The factors of `s.addVertex hv` after the one that receives `v` are those of `s`. -/
@[simp]
lemma drop_factors_addVertex :
    (s.addVertex hv).factors.drop (s.addVertexIndex hv + 1) =
      s.factors.drop (s.addVertexIndex hv + 1) :=
  s.drop_factors_addVertex_of_lt hv (Nat.lt_succ_self _)

/-- The factor `s.addVertexIndex hv` starts at a kept vertex below `v`. -/
lemma j_a_castSucc_addVertexIndex_lt : s.j (s.a (s.addVertexIndex hv).castSucc) < v :=
  (s.j_lt_iff_lt_indexAbove hv _).2 (s.a_addVertexIndex_lt_indexAbove hv)

/-- The factor `s.addVertexIndex hv` ends at a kept vertex above `v`. -/
lemma lt_j_a_succ_addVertexIndex : v < s.j (s.a (s.addVertexIndex hv).succ) :=
  lt_of_le_of_ne (not_lt.1 fun h ↦ (s.indexAbove_le_a_addVertexIndex hv).not_gt
    ((s.j_lt_iff_lt_indexAbove hv _).1 h)) fun h ↦ hv (h ▸ s.j_mem_vertices _)

/-- The factor that receives `v` is the factor whose end vertices surround `v`. -/
lemma addVertexIndex_eq_of_j_lt_of_lt_j {c : Fin s.m} (h₀ : s.j (s.a c.castSucc) < v)
    (h₁ : v < s.j (s.a c.succ)) : s.addVertexIndex hv = c :=
  (s.addVertexIndex_eq_iff hv c).2 ⟨(s.j_lt_iff_lt_indexAbove hv _).1 h₀,
    not_lt.1 fun h ↦ h₁.not_gt ((s.j_lt_iff_lt_indexAbove hv _).2 h)⟩

/-! ### Two added vertices -/

variable {w : Fin (t.n + 1)} (hw : w ∉ s.vertices)
include hw

/-- Adding a vertex `v` does not change the factor that receives another vertex `w`. -/
lemma addVertexIndex_addVertex (hw' : w ∉ (s.addVertex hv).vertices) :
    (s.addVertex hv).addVertexIndex hw' = s.addVertexIndex hw :=
  (s.addVertex hv).addVertexIndex_eq_of_j_lt_of_lt_j hw'
    ((s.j_addVertex_succAbove hv _).trans_lt (s.j_a_castSucc_addVertexIndex_lt hw))
    ((s.lt_j_a_succ_addVertexIndex hw).trans_eq (s.j_addVertex_succAbove hv _).symm)

/-- The index of a vertex that is not kept grows with the vertex. -/
lemma indexAbove_le_indexAbove (hvw : v ≤ w) : s.indexAbove hv ≤ s.indexAbove hw :=
  Fin.find_mono fun _ h ↦ hvw.trans_lt h

/-- Adding a vertex `v` moves the index of another vertex `w` up by one if `v < w`, and leaves
it if `w < v`. -/
lemma val_indexAbove_addVertex (hw' : w ∉ (s.addVertex hv).vertices) :
    ((s.addVertex hv).indexAbove hw' : ℕ) = s.indexAbove hw + if v < w then 1 else 0 := by
  have hvw : v ≠ w := fun h ↦ hw' (by simp [h])
  have hle : v < w → (s.indexAbove hv : ℕ) ≤ s.indexAbove hw := fun h ↦
    Fin.le_def.1 (s.indexAbove_le_indexAbove hv hw h.le)
  have hge : w < v → (s.indexAbove hw : ℕ) ≤ s.indexAbove hv := fun h ↦
    Fin.le_def.1 (s.indexAbove_le_indexAbove hw hv h.le)
  have hi : (s.indexAbove hw : ℕ) + (if v < w then 1 else 0) < s.ℓ + 1 + 1 := by
    split_ifs <;> omega
  suffices (s.addVertex hv).indexAbove hw' = ⟨_, hi⟩ from congrArg Fin.val this
  refine ((s.addVertex hv).indexAbove_eq_iff hw' _).2 fun k ↦ ?_
  have hvw' := Fin.val_ne_of_ne hvw
  refine Iff.trans ?_ (Fin.lt_def.trans (by rw [Fin.val_mk])).symm
  rcases Fin.eq_self_or_eq_succAbove (s.indexAbove hv).castSucc k with rfl | ⟨k, rfl⟩
  · rw [j_addVertex_indexAbove, Fin.val_castSucc]
    simp only [Fin.lt_def] at hle hge ⊢
    split_ifs <;> omega
  · rw [j_addVertex_succAbove, s.j_lt_iff_lt_indexAbove hw]
    have hkv := s.j_lt_iff_lt_indexAbove hv k
    have := Fin.val_ne_of_ne fun h : s.j k = v ↦ hv (h ▸ s.j_mem_vertices k)
    have := Fin.val_ne_of_ne fun h : s.j k = w ↦ hw (h ▸ s.j_mem_vertices k)
    have hkw := s.j_lt_iff_lt_indexAbove hw k
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succAbove] at hkv hkw hle hge ⊢
    split_ifs <;> omega

/-- Two vertices added to a stratum, one after the other, give the same stratum in either
order. -/
theorem addVertex_comm (hw' : w ∉ (s.addVertex hv).vertices)
    (hv' : v ∉ (s.addVertex hw).vertices) :
    (s.addVertex hv).addVertex hw' = (s.addVertex hw).addVertex hv' :=
  ext_of_vertices_cuts (by simp only [vertices_addVertex, Set.insert_comm]) (by simp)

/-- `Stratum.addVertex_comm`, factor by factor: the factors of the two strata are equal at each
index. -/
lemma factor_addVertex_comm (hw' : w ∉ (s.addVertex hv).vertices)
    (hv' : v ∉ (s.addVertex hw).vertices) (i : Fin s.m) :
    ((s.addVertex hv).addVertex hw').factor i = ((s.addVertex hw).addVertex hv').factor i := by
  have := s.addVertex_comm hv hw hw' hv'
  grind

/-- The factors of the stratum with two added vertices `v` and `w` in different factors
`c < d` of `s`: those of `s`, except the `c`-th, which is that of `s.addVertex hv`, and the
`d`-th, which is that of `s.addVertex hw`. -/
lemma factors_addVertex_addVertex_of_lt (hw' : w ∉ (s.addVertex hv).vertices)
    (hv' : v ∉ (s.addVertex hw).vertices) (hcd : s.addVertexIndex hv < s.addVertexIndex hw) :
    ((s.addVertex hv).addVertex hw').factors =
      s.factors.take (s.addVertexIndex hv) ++ (s.addVertex hv).factor (s.addVertexIndex hv) ::
        ((s.factors.drop (s.addVertexIndex hv + 1)).take
            (s.addVertexIndex hw - (s.addVertexIndex hv + 1)) ++
          (s.addVertex hw).factor (s.addVertexIndex hw) ::
            s.factors.drop (s.addVertexIndex hw + 1)) := by
  have : (s.addVertexIndex hv : ℕ) < s.addVertexIndex hw := hcd
  have hd : (s.addVertex hv).addVertexIndex hw' = s.addVertexIndex hw :=
    s.addVertexIndex_addVertex hv hw hw'
  have hc : (s.addVertex hw).addVertexIndex hv' = s.addVertexIndex hv :=
    s.addVertexIndex_addVertex hw hv hv'
  rw [← ((s.addVertex hv).addVertex hw').take_append_factor_cons_append_factor_cons_drop hcd,
    (s.addVertex hv).take_factors_addVertex_of_le hw' (by omega),
    s.take_factors_addVertex_of_le hv le_rfl, List.take_drop,
    (s.addVertex hv).take_factors_addVertex_of_le hw' (by omega), ← List.take_drop,
    s.drop_factors_addVertex_of_lt hv (by omega),
    (s.addVertex hv).drop_factors_addVertex_of_lt hw' (by omega),
    s.drop_factors_addVertex_of_lt hv (by omega),
    (s.addVertex hv).factor_addVertex_of_lt hw' (c := s.addVertexIndex hv) (hd ▸ hcd),
    s.factor_addVertex_comm hv hw hw' hv',
    (s.addVertex hw).factor_addVertex_of_gt hv' (c := s.addVertexIndex hw) (hc ▸ hcd)]

end Stratum

namespace Stratum

/-! ### Adding the missing vertex to a face of the top stratum -/

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {t t' : Triple P} {k : ℕ}
  (h : t.IsFace k t')

/-- For a face map `h : t.IsFace k t'`, the first kept vertex of `(top t').face h` above `k`
has index `k`. -/
lemma indexAbove_face_top :
    (((top t').face h).indexAbove (notMem_vertices_face h (top t')) : ℕ) = k := by
  have hk' : k < ((top t').face h).ℓ + 1 := by
    have := h.n_eq; have := h.lt_n; simp only [ℓ_face, ℓ_top]; omega
  refine congrArg Fin.val ((((top t').face h).indexAbove_eq_iff _ ⟨k, hk'⟩).2 fun k' ↦ ?_)
  simp only [j_face, Fin.lt_def, h.val_emb, val_j_top, Fin.val_cast]
  split_ifs <;> omega

/-- For a face map `h : t.IsFace k t'`, adding the vertex `k` to `(top t').face h` gives the top
stratum of `t`. -/
lemma addVertex_face_top :
    ((top t').face h).addVertex (notMem_vertices_face h (top t')) = top t := by
  refine (codim_eq_zero_iff _).1 ?_
  have := ((top t').face h).codim_addVertex (notMem_vertices_face h (top t'))
  simp only [codim_face, codim_top] at this
  omega

/-! ### Adding a vertex to the face of a stratum -/

variable {h} {s : Stratum t'} {w : Fin (t'.n + 1)} (hw : w ∉ s.vertices)
include hw

/-- For a face map `h : t.IsFace k t'`, a vertex `w` of `t'.σ` that a stratum `s` of `t'` does
not keep is carried by `h.emb` to a vertex of `t.σ` that `s.face h` does not keep. -/
lemma emb_notMem_vertices_face : h.emb w ∉ (s.face h).vertices := by
  rwa [vertices_face, h.emb.injective.mem_set_image]

/-- For a face map `h : t.IsFace k t'` and a vertex `w` that a stratum `s` of `t'` does not keep,
the first kept vertex of `s.face h` above `h.emb w` has the index of the first kept vertex of `s`
above `w`. -/
lemma val_indexAbove_face :
    ((s.face h).indexAbove (emb_notMem_vertices_face hw) : ℕ) = s.indexAbove hw := by
  have e := congrArg (· + 1) (s.ℓ_face h).symm
  have := congrArg Fin.val (((s.face h).indexAbove_eq_iff (emb_notMem_vertices_face hw)
    (Fin.cast e (s.indexAbove hw))).2 fun k' ↦ ?_)
  · rwa [Fin.val_cast] at this
  rw [j_face, h.emb.lt_iff_lt, s.j_lt_iff_lt_indexAbove hw, Fin.lt_def, Fin.lt_def, Fin.val_cast,
    Fin.val_cast]

/-- For a face map `h : t.IsFace k t'` and a vertex `w` that a stratum `s` of `t'` does not keep,
the factor of `s.face h` that receives `h.emb w` has the index of the factor of `s` that receives
`w`. -/
lemma addVertexIndex_face :
    (s.face h).addVertexIndex (emb_notMem_vertices_face hw) =
      Fin.cast (s.m_face h).symm (s.addVertexIndex hw) :=
  ((s.face h).addVertexIndex_eq_iff (emb_notMem_vertices_face hw)
    (Fin.cast (s.m_face h).symm (s.addVertexIndex hw))).2
    ⟨by
      rw [Fin.lt_def, val_a_face, val_indexAbove_face]
      exact s.a_addVertexIndex_lt_indexAbove hw,
    by
      rw [Fin.le_def, val_a_face, val_indexAbove_face]
      exact s.indexAbove_le_a_addVertexIndex hw⟩

/-- For a face map `h : t.IsFace k t'` and a vertex `w` that a stratum `s` of `t'` does not keep,
adding `h.emb w` to `s.face h` gives the face of `s.addVertex hw`. -/
theorem addVertex_face :
    (s.face h).addVertex (emb_notMem_vertices_face hw) = (s.addVertex hw).face h :=
  ext_of_vertices_cuts (by simp [vertices_addVertex, Set.image_insert_eq])
    (by simp [cuts_addVertex])

end Stratum

namespace Stratum

/-! ### Adding the missing vertex to a face of a factor of a product -/

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {t t₁ t₂ t₁' t₂' : Triple P} {j : ℕ}
  (h : t.IsProd t₁ t₂)

/-- For a product map `h : t.IsProd t₁ t₂` and a face map `h₁ : t₁.IsFace j t₁'`, a stratum
`Stratum.prod h (s₁.face h₁) s₂` does not keep the vertex `j` of `t`. -/
lemma embLeft_notMem_vertices_prod_face (h₁ : t₁.IsFace j t₁') (s₁ : Stratum t₁')
    (s₂ : Stratum t₂) :
    h.embLeft ⟨j, by have := h₁.lt_n; omega⟩ ∉ (prod h (s₁.face h₁) s₂).vertices := by
  rw [vertices_prod]
  rintro (⟨x, hx, hxv⟩ | ⟨x, -, hxv⟩)
  · exact notMem_vertices_face h₁ s₁ (h.embLeft.injective hxv ▸ hx)
  · have hx := congrArg Fin.val hxv
    have := h₁.lt_n
    simp only [h.val_embLeft, h.val_embRight] at hx
    omega

/-- For a product map `h : t.IsProd t₁ t₂` and a face map `h₂ : t₂.IsFace j t₂'`, a stratum
`Stratum.prod h s₁ (s₂.face h₂)` does not keep the vertex `t₁.n + j` of `t`. -/
lemma embRight_notMem_vertices_prod_face (h₂ : t₂.IsFace j t₂') (s₁ : Stratum t₁)
    (s₂ : Stratum t₂') :
    h.embRight ⟨j, by have := h₂.lt_n; omega⟩ ∉ (prod h s₁ (s₂.face h₂)).vertices := by
  rw [vertices_prod]
  rintro (⟨x, -, hxv⟩ | ⟨x, hx, hxv⟩)
  · have hx := congrArg Fin.val hxv
    have := x.isLt
    have := h₂.pos
    simp only [h.val_embLeft, h.val_embRight] at hx
    omega
  · exact notMem_vertices_face h₂ s₂ (h.embRight.injective hxv ▸ hx)

/-- For a product map `h : t.IsProd t₁ t₂` and a face map `h₁ : t₁.IsFace j t₁'`, the first kept
vertex of `Stratum.prod h ((top t₁').face h₁) (top t₂)` above the vertex `j` has index `j`. -/
lemma indexAbove_prod_face_top_left (h₁ : t₁.IsFace j t₁') :
    ((prod h ((top t₁').face h₁) (top t₂)).indexAbove
      (embLeft_notMem_vertices_prod_face h h₁ _ _) : ℕ) = j := by
  have := h₁.lt_n
  have := h₁.n_eq
  refine congrArg Fin.val (((prod h ((top t₁').face h₁) (top t₂)).indexAbove_eq_iff _
    ⟨j, by simp; omega⟩).2 fun k' ↦ ?_)
  rw [Fin.lt_def, Fin.lt_def]
  by_cases hk : (k' : ℕ) ≤ ((top t₁').face h₁).ℓ
  · rw [val_j_prod_of_le h _ _ hk]
    simp only [j_face, h₁.val_emb, val_j_top, Fin.val_cast, h.val_embLeft]
    simp only [ℓ_face, ℓ_top] at hk
    split_ifs <;> omega
  · rw [val_j_prod_of_ge h _ _ (by omega)]
    simp only [ℓ_face, ℓ_top] at hk
    simp only [h.val_embLeft]
    omega

/-- For a product map `h : t.IsProd t₁ t₂` and a face map `h₂ : t₂.IsFace j t₂'`, the first kept
vertex of `Stratum.prod h (top t₁) ((top t₂').face h₂)` above the vertex `t₁.n + j` has index
`t₁.n + j`. -/
lemma indexAbove_prod_face_top_right (h₂ : t₂.IsFace j t₂') :
    ((prod h (top t₁) ((top t₂').face h₂)).indexAbove
      (embRight_notMem_vertices_prod_face h h₂ _ _) : ℕ) = t₁.n + j := by
  have := h₂.lt_n
  have := h₂.n_eq
  have := h.n_eq
  refine congrArg Fin.val (((prod h (top t₁) ((top t₂').face h₂)).indexAbove_eq_iff _
    ⟨t₁.n + j, by simp; omega⟩).2 fun k' ↦ ?_)
  rw [Fin.lt_def, Fin.lt_def]
  by_cases hk : (k' : ℕ) ≤ (top t₁).ℓ
  · rw [val_j_prod_of_le h _ _ hk]
    simp only [ℓ_top] at hk
    simp only [val_j_top, h.val_embRight]
  · rw [val_j_prod_of_ge h _ _ (by omega)]
    simp only [ℓ_top] at hk
    simp only [j_face, h₂.val_emb, val_j_top, Fin.val_cast, h.val_embRight, ℓ_top]
    split_ifs <;> omega

/-- For a product map `h : t.IsProd t₁ t₂` and a face map `h₁ : t₁.IsFace j t₁'`, the vertex `j`
lies in the first factor of `Stratum.prod h ((top t₁').face h₁) (top t₂)`. -/
lemma addVertexIndex_prod_face_top_left (h₁ : t₁.IsFace j t₁') :
    ((prod h ((top t₁').face h₁) (top t₂)).addVertexIndex
      (embLeft_notMem_vertices_prod_face h h₁ _ _) : ℕ) = 0 := by
  refine congrArg Fin.val (((prod h ((top t₁').face h₁) (top t₂)).addVertexIndex_eq_iff _
    ⟨0, by simp⟩).2 ⟨?_, ?_⟩)
  · rw [Fin.lt_def, indexAbove_prod_face_top_left]
    simpa [a_zero] using h₁.pos
  · rw [Fin.le_def, indexAbove_prod_face_top_left, val_a_prod_of_le h _ _ (by simp), val_a_face,
      val_a_top]
    have := h₁.n_eq
    have := h₁.lt_n
    simp
    omega

/-- For a product map `h : t.IsProd t₁ t₂` and a face map `h₂ : t₂.IsFace j t₂'`, the vertex
`t₁.n + j` lies in the second factor of `Stratum.prod h (top t₁) ((top t₂').face h₂)`. -/
lemma addVertexIndex_prod_face_top_right (h₂ : t₂.IsFace j t₂') :
    ((prod h (top t₁) ((top t₂').face h₂)).addVertexIndex
      (embRight_notMem_vertices_prod_face h h₂ _ _) : ℕ) = 1 := by
  refine congrArg Fin.val (((prod h (top t₁) ((top t₂').face h₂)).addVertexIndex_eq_iff _
    ⟨1, by simp⟩).2 ⟨?_, ?_⟩)
  · rw [Fin.lt_def, indexAbove_prod_face_top_right, val_a_prod_of_ge h _ _ (by simp)]
    simpa [a_zero] using h₂.pos
  · rw [Fin.le_def, indexAbove_prod_face_top_right, val_a_prod_of_ge h _ _ (by simp), val_a_face,
      val_a_top]
    have := h₂.n_eq
    have := h₂.lt_n
    simp
    omega

end Stratum

namespace Stratum

/-! ### Adding a vertex to one stratum of a product -/

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {t t₁ t₂ : Triple P}
  (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)

section left

variable {s₁} {v : Fin (t₁.n + 1)} (hv : v ∉ s₁.vertices)
include hv

/-- A vertex of `t₁` that `s₁` does not keep is carried by `h.embLeft` to a vertex that
`Stratum.prod h s₁ s₂` does not keep. -/
lemma embLeft_notMem_vertices_prod : h.embLeft v ∉ (prod h s₁ s₂).vertices := by
  rw [vertices_prod]
  rintro (⟨x, hx, hxv⟩ | ⟨x, -, hxv⟩)
  · exact hv (h.embLeft.injective hxv ▸ hx)
  · obtain ⟨rfl, -⟩ := h.embLeft_eq_embRight_iff.1 hxv.symm
    exact hv s₁.last_mem_vertices

/-- The first kept vertex of `Stratum.prod h s₁ s₂` above `h.embLeft v` has the index of the
first kept vertex of `s₁` above `v`. -/
lemma val_indexAbove_prod_left :
    ((prod h s₁ s₂).indexAbove (embLeft_notMem_vertices_prod h s₂ hv) : ℕ) =
      s₁.indexAbove hv := by
  have hI := (s₁.indexAbove hv).isLt
  refine congrArg Fin.val (((prod h s₁ s₂).indexAbove_eq_iff _
    ⟨s₁.indexAbove hv, by simp only [ℓ_prod]; omega⟩).2 fun k ↦ ?_)
  rw [Fin.lt_def, Fin.lt_def]
  by_cases hk : (k : ℕ) ≤ s₁.ℓ
  · rw [val_j_prod_of_le h _ _ hk, h.val_embLeft, ← Fin.lt_def,
      s₁.j_lt_iff_lt_indexAbove hv, Fin.lt_def]
  · rw [val_j_prod_of_ge h _ _ (by omega), h.val_embLeft]
    have := v.isLt
    simp only
    omega

/-- The vertex `h.embLeft v` lies in the factor of `Stratum.prod h s₁ s₂` of the same index as
the factor of `s₁` around `v`. -/
lemma val_addVertexIndex_prod_left :
    ((prod h s₁ s₂).addVertexIndex (embLeft_notMem_vertices_prod h s₂ hv) : ℕ) =
      s₁.addVertexIndex hv := by
  have hc := (s₁.addVertexIndex hv).isLt
  refine congrArg Fin.val (((prod h s₁ s₂).addVertexIndex_eq_iff _
    ⟨s₁.addVertexIndex hv, by simp only [m_prod]; omega⟩).2 ⟨?_, ?_⟩)
  · rw [Fin.lt_def, val_indexAbove_prod_left h s₂ hv,
      val_a_prod_of_le h _ _ (by simp only [Fin.val_castSucc]; omega)]
    exact Fin.lt_def.1 (s₁.a_addVertexIndex_lt_indexAbove hv)
  · rw [Fin.le_def, val_indexAbove_prod_left h s₂ hv,
      val_a_prod_of_le h _ _ (by simp only [Fin.val_succ]; omega)]
    exact Fin.le_def.1 (s₁.indexAbove_le_a_addVertexIndex hv)

/-- Adding `h.embLeft v` to `Stratum.prod h s₁ s₂` gives the product of `s₁.addVertex hv` and
`s₂`. -/
theorem addVertex_prod_left :
    (prod h s₁ s₂).addVertex (embLeft_notMem_vertices_prod h s₂ hv) =
      prod h (s₁.addVertex hv) s₂ :=
  ext_of_vertices_cuts (by simp [vertices_addVertex, Set.image_insert_eq, Set.insert_union])
    (by simp [cuts_addVertex])

end left

section right

variable {s₂} {v : Fin (t₂.n + 1)} (hv : v ∉ s₂.vertices)
include hv

/-- A vertex of `t₂` that `s₂` does not keep is carried by `h.embRight` to a vertex that
`Stratum.prod h s₁ s₂` does not keep. -/
lemma embRight_notMem_vertices_prod : h.embRight v ∉ (prod h s₁ s₂).vertices := by
  rw [vertices_prod]
  rintro (⟨x, -, hxv⟩ | ⟨x, hx, hxv⟩)
  · obtain ⟨-, rfl⟩ := h.embLeft_eq_embRight_iff.1 hxv
    exact hv s₂.zero_mem_vertices
  · exact hv (h.embRight.injective hxv ▸ hx)

/-- The first kept vertex of `Stratum.prod h s₁ s₂` above `h.embRight v` has the index of the
first kept vertex of `s₂` above `v`, shifted by `s₁.ℓ`. -/
lemma val_indexAbove_prod_right :
    ((prod h s₁ s₂).indexAbove (embRight_notMem_vertices_prod h s₁ hv) : ℕ) =
      s₁.ℓ + s₂.indexAbove hv := by
  have hI := (s₂.indexAbove hv).isLt
  have hI0 := Fin.pos_iff_ne_zero.2 (s₂.indexAbove_ne_zero hv)
  have hv0 : 0 < (v : ℕ) := Fin.pos_iff_ne_zero.2 (s₂.ne_zero_of_notMem_vertices hv)
  refine congrArg Fin.val (((prod h s₁ s₂).indexAbove_eq_iff _
    ⟨s₁.ℓ + s₂.indexAbove hv, by simp only [ℓ_prod]; omega⟩).2 fun k ↦ ?_)
  rw [Fin.lt_def, Fin.lt_def]
  by_cases hk : (k : ℕ) ≤ s₁.ℓ
  · rw [val_j_prod_of_le h _ _ hk, h.val_embRight]
    have := (s₁.j ⟨k, by omega⟩).isLt
    simp only
    omega
  · rw [val_j_prod_of_ge h _ _ (by omega), h.val_embRight, Nat.add_lt_add_iff_left,
      ← Fin.lt_def, s₂.j_lt_iff_lt_indexAbove hv, Fin.lt_def]
    simp only
    omega

/-- The vertex `h.embRight v` lies in the factor of `Stratum.prod h s₁ s₂` whose index is that of
the factor of `s₂` around `v`, shifted by `s₁.m`. -/
lemma val_addVertexIndex_prod_right :
    ((prod h s₁ s₂).addVertexIndex (embRight_notMem_vertices_prod h s₁ hv) : ℕ) =
      s₁.m + s₂.addVertexIndex hv := by
  have hlt := Fin.lt_def.1 (s₂.a_addVertexIndex_lt_indexAbove hv)
  have hle := Fin.le_def.1 (s₂.indexAbove_le_a_addVertexIndex hv)
  set c := s₂.addVertexIndex hv
  have hc := c.isLt
  set c' : Fin (prod h s₁ s₂).m := ⟨s₁.m + c, by simp only [m_prod]; omega⟩
  have e₀ : (⟨c'.castSucc - s₁.m, by simp only [c', Fin.val_castSucc]; omega⟩ :
      Fin (s₂.m + 1)) = c.castSucc := Fin.ext (by simp [c'])
  have e₁ : (⟨c'.succ - s₁.m, by simp only [c', Fin.val_succ]; omega⟩ :
      Fin (s₂.m + 1)) = c.succ := Fin.ext (by simp only [c', Fin.val_succ]; omega)
  refine congrArg Fin.val (((prod h s₁ s₂).addVertexIndex_eq_iff _ c').2 ⟨?_, ?_⟩)
  · rw [Fin.lt_def, val_indexAbove_prod_right h s₁ hv,
      val_a_prod_of_ge h _ _ (by simp only [c', Fin.val_castSucc]; omega), e₀]
    omega
  · rw [Fin.le_def, val_indexAbove_prod_right h s₁ hv,
      val_a_prod_of_ge h _ _ (by simp only [c', Fin.val_succ]; omega), e₁]
    omega

/-- Adding `h.embRight v` to `Stratum.prod h s₁ s₂` gives the product of `s₁` and
`s₂.addVertex hv`. -/
theorem addVertex_prod_right :
    (prod h s₁ s₂).addVertex (embRight_notMem_vertices_prod h s₁ hv) =
      prod h s₁ (s₂.addVertex hv) :=
  ext_of_vertices_cuts (by simp [vertices_addVertex, Set.image_insert_eq, Set.union_insert])
    (by simp [cuts_addVertex])

end right

end Stratum

end SymplecticGeometry

end
