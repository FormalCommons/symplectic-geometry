/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic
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
  characterized by `Stratum.addVertexIndex_eq_iff`; `Stratum.factors_addVertex` (through a given
  split: `Stratum.factors_addVertex_of_eq_append`): the factors of `s.addVertex hv` are those of
  `s`, except at that index, where `Stratum.isFace_factor_addVertex`
  makes the factor of `s` the source of a face map into the factor of `s.addVertex hv`, its source
  `Triple.face` (`Stratum.factor_eq_face_factor_addVertex`).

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
    simpa [s.j_last] using lt_of_le_of_ne (Fin.le_last v) fun h ↦ hv (h ▸ s.last_mem_vertices)⟩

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

end Stratum

end SymplecticGeometry

end
