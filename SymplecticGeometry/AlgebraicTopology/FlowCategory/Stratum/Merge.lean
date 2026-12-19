/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Prod.Lex.Basic
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Fin

/-!
# Merging two adjacent factors of a stratum

For a stratum `s` of a triple and `0 < i < s.m`, `Stratum.merge s i` is the stratum with the same
vertices whose factors `i - 1` and `i` are merged into one: it drops the cut point `s.a i` and its
generator. This is one of the one-step operations that generate the order on strata of
[Pardon2016, §7.1].

## Main definitions and results

* `Stratum.a_p_lt_of_a_eq`: the action increases strictly between two cut points at the same
  vertex; hence `Stratum.strictMono_toLex_cut`, the cut pairs increase strictly in the
  lexicographic order of vertex and action, and `Stratum.cut_injective`.
* `Stratum.merge s i h₀ h₁`: the merged stratum, with its cut points and generators along
  `Fin.omitOrderEmb s.m i`.
* `Stratum.codim_merge`: merging lowers the codimension by one; `Stratum.vertices_merge`,
  `Stratum.cuts_merge`, `Stratum.insert_cut_cuts_merge` and `Stratum.cut_notMem_cuts_merge`: it
  keeps the vertices and removes exactly the cut pair at `i`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

namespace SymplecticGeometry

universe v u

namespace Stratum

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {t : Triple P} (s : Stratum t)

/-- On a stratum, the action of the generators increases strictly between two cut points that
are the same vertex: then every factor between them has a single vertex. -/
lemma a_p_lt_of_a_eq {k k' : Fin (s.m + 1)} (hk : k < k') (h : s.a k = s.a k') :
    P.a (s.p k) < P.a (s.p k') := by
  refine strictMonoOn_of_lt_succ (f := fun k ↦ P.a (s.p k))
    ((Set.ordConnected_singleton (a := s.a k)).preimage_mono s.a.monotone) ?_ rfl h.symm hk
  intro x hx hxs hsx
  obtain ⟨y, rfl⟩ := (Fin.exists_castSucc_eq (i := x)).2 (by rintro rfl; exact hx isMax_top)
  rw [Fin.orderSucc_castSucc] at hsx ⊢
  exact s.lt y (hxs.trans hsx.symm)

/-- Listed by index, the cut pairs of a stratum increase strictly when ordered lexicographically
by their vertex and then by the action of their generator: at a vertex that is cut several times,
the action increases strictly (`a_p_lt_of_a_eq`). -/
lemma strictMono_toLex_cut : StrictMono fun i ↦ toLex ((s.cut i).1, P.a (s.cut i).2) := by
  intro i i' hi
  beta_reduce
  rw [cut_def, cut_def, Prod.Lex.toLex_lt_toLex]
  rcases (s.a.monotone hi.le).lt_or_eq with h | h
  · exact .inl (s.j.strictMono h)
  · exact .inr ⟨congrArg s.j h, s.a_p_lt_of_a_eq hi h⟩

/-- Distinct cut points of a stratum have distinct cut pairs. -/
lemma cut_injective : Function.Injective s.cut :=
  fun _ _ h ↦ s.strictMono_toLex_cut.injective (congrArg (fun x ↦ toLex (x.1, P.a x.2)) h)

/-- The stratum obtained from `s` by merging its factors `i - 1` and `i`, for `0 < i < s.m`: it
keeps the vertices of `s` and drops the cut point `s.a i` with its generator `s.p i`. Its cut
points and generators are those of `s` along `Fin.omitOrderEmb s.m i`. -/
@[expose] def merge (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) : Stratum t where
  ℓ := s.ℓ
  j := s.j
  j_zero := s.j_zero
  j_last := s.j_last
  m := s.m - 1
  one_le_m := by omega
  a := s.a.comp (Fin.omitOrderEmb s.m i h₁).toOrderHom
  a_zero := (congrArg s.a (Fin.omitOrderEmb_zero h₁ h₀)).trans s.a_zero
  a_last := (congrArg s.a (Fin.omitOrderEmb_last h₁)).trans s.a_last
  p k := s.p (Fin.omitOrderEmb s.m i h₁ k)
  p_zero := (congr_arg_heq s.p (Fin.omitOrderEmb_zero h₁ h₀)).trans s.p_zero
  p_last := (congr_arg_heq s.p (Fin.omitOrderEmb_last h₁)).trans s.p_last
  lt k h :=
    s.a_p_lt_of_a_eq ((Fin.omitOrderEmb s.m i h₁).strictMono (Fin.castSucc_lt_succ (i := k))) h

variable (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m)

@[simp]
lemma ℓ_merge : (s.merge i h₀ h₁).ℓ = s.ℓ := (rfl)

/-- The vertex map of the merged stratum is that of `s`, with the index cast along `ℓ_merge`. -/
@[simp]
lemma j_merge_apply (k : Fin ((s.merge i h₀ h₁).ℓ + 1)) :
    (s.merge i h₀ h₁).j k = s.j (k.cast (by simp)) := (rfl)

@[simp]
lemma m_merge : (s.merge i h₀ h₁).m = s.m - 1 := (rfl)

/-- The cut points of the merged stratum are those of `s` at the indices other than `i`. -/
@[simp]
lemma val_a_merge (k : Fin ((s.merge i h₀ h₁).m + 1)) :
    ((s.merge i h₀ h₁).a k : ℕ) = s.a (Fin.omitOrderEmb s.m i h₁ (k.cast (by simp))) := (rfl)

/-- The generators of the merged stratum are those of `s` at the indices other than `i`. -/
lemma p_merge_heq (k : Fin ((s.merge i h₀ h₁).m + 1)) :
    (s.merge i h₀ h₁).p k ≍ s.p (Fin.omitOrderEmb s.m i h₁ (k.cast (by simp))) := .rfl

@[simp]
lemma a_p_merge (k : Fin ((s.merge i h₀ h₁).m + 1)) :
    P.a ((s.merge i h₀ h₁).p k) = P.a (s.p (Fin.omitOrderEmb s.m i h₁ (k.cast (by simp)))) :=
  (rfl)

@[simp]
lemma gr_p_merge (k : Fin ((s.merge i h₀ h₁).m + 1)) :
    P.gr ((s.merge i h₀ h₁).p k) = P.gr (s.p (Fin.omitOrderEmb s.m i h₁ (k.cast (by simp)))) :=
  (rfl)

/-- Merging two factors lowers the codimension by one. -/
lemma codim_merge : (s.merge i h₀ h₁).codim + 1 = s.codim := by
  simp only [codim_def, m_merge, ℓ_merge]; omega

/-- Merging two factors keeps the vertices. -/
@[simp]
lemma vertices_merge : (s.merge i h₀ h₁).vertices = s.vertices := by
  rw [vertices_def, vertices_def,
    ← (finCongr (by simp : (s.merge i h₀ h₁).ℓ + 1 = _)).surjective.range_comp s.j]
  exact congrArg Set.range (funext fun k ↦ by simp)

/-- The cut pairs of the merged stratum are those of `s` at the indices other than `i`. -/
@[simp]
lemma cut_merge (k : Fin ((s.merge i h₀ h₁).m + 1)) :
    (s.merge i h₀ h₁).cut k = s.cut (Fin.omitOrderEmb s.m i h₁ (k.cast (by simp))) := by
  rw [cut_def, cut_def]
  exact Sigma.ext (congrArg s.j (Fin.ext (val_a_merge s i h₀ h₁ k))) (p_merge_heq s i h₀ h₁ k)

/-- The cut pairs of the merged stratum are those of `s` at every index but `i`. -/
lemma cuts_merge : (s.merge i h₀ h₁).cuts = s.cut '' {⟨i, by omega⟩}ᶜ := by
  rw [cuts_def, ← Fin.range_omitOrderEmb s.m i h₁, ← Set.range_comp,
    ← (finCongr (by simp : (s.merge i h₀ h₁).m + 1 = _)).surjective.range_comp
      (s.cut ∘ Fin.omitOrderEmb s.m i h₁)]
  exact congrArg Set.range (funext fun k ↦ by simp)

/-- Merging two factors only removes cut pairs. -/
lemma cuts_merge_subset : (s.merge i h₀ h₁).cuts ⊆ s.cuts := by
  rw [cuts_merge, cuts_def]; exact Set.image_subset_range _ _

/-- The cut pairs of `s` are those of the merged stratum and the dropped pair `s.cut i`. -/
lemma insert_cut_cuts_merge :
    insert (s.cut ⟨i, by omega⟩) (s.merge i h₀ h₁).cuts = s.cuts := by
  rw [cuts_merge, cuts_def, Set.insert_image_compl_eq_range]

/-- The cut pair dropped by a merge is not a cut pair of the merged stratum. -/
lemma cut_notMem_cuts_merge : s.cut ⟨i, by omega⟩ ∉ (s.merge i h₀ h₁).cuts := by
  rw [cuts_merge, s.cut_injective.mem_set_image]
  exact fun h ↦ h rfl

end Stratum

end SymplecticGeometry

end
