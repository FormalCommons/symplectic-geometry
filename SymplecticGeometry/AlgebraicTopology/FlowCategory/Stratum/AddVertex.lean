/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic
import Mathlib.Order.Fin.Tuple

/-!
# Adding a vertex to a stratum

For a stratum `s` of a triple `t` (`Stratum t`, in
`SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic`) and a vertex `v` of `t.σ`
that `s` does not keep, `Stratum.addVertex` is the stratum with the vertices of `s` and `v`, and
the same cut pairs [Pardon2016, §7.1].

## Main definitions and results

* `Stratum.indexAbove`: the index of the first kept vertex above `v`, characterized by
  `Stratum.j_lt_iff_lt_indexAbove`.
* `Stratum.addVertex`: the stratum with `v` inserted among the kept vertices at that index, with
  its kept vertices, cut points, generators and cut pairs at each index
  (`Stratum.j_addVertex_succAbove`, `Stratum.j_addVertex_indexAbove`, `Stratum.a_addVertex`,
  `Stratum.p_addVertex_heq`, `Stratum.cut_addVertex`).
* `Stratum.vertices_addVertex`, `Stratum.cuts_addVertex`: its vertices are those of `s` and `v`,
  and its cut pairs are those of `s`; `Stratum.codim_addVertex`: its codimension is one less.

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

end Stratum

end SymplecticGeometry

end
