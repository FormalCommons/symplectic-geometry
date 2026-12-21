/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Prod.Lex.Basic
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Module
public import SymplecticGeometry.Data.Sigma.Basic
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Fin
import Mathlib.Tactic.Linarith
import SymplecticGeometry.Data.Fin.Range
import SymplecticGeometry.Order.Fin.StrictMono
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing

/-!
# Strata of a triple

A stratum of a triple `t = (σ, p, q)` of a flow module [Pardon2016, §7.1] (the triples are in
`SymplecticGeometry.AlgebraicTopology.FlowCategory.Module`) breaks `t` into a chain of triples
along some of the vertices of `σ`.

## Main definitions and results

* `Stratum t`: a stratum of a triple `t`, given by vertices `j` of `t.σ` that contain the
  first and last one, cut points `a` among them and generators `p` at the cut points.
  `Stratum.factors` is the list of triples it is made of, `Stratum.codim` its codimension, and
  `Stratum.top` the stratum with all vertices and the single factor `t`, the only one of
  codimension zero (`Stratum.codim_eq_zero_iff`). `Stratum.vertices` and `Stratum.cuts` are its
  vertices and its cut pairs `Stratum.cut`, each a cut point with its generator, as subsets of
  those of `t`.
* `Stratum.strictMono_toLex_cut`: the cut pairs increase strictly in the lexicographic order of
  vertex and action (by `Stratum.a_p_lt_of_a_eq`), hence `Stratum.cut_injective`;
  `Stratum.ext_of_vertices_cuts`: a stratum is determined by its vertices and its cut pairs.
* `Stratum.toLex_factor_lt`: a factor of a stratum other than the top one is smaller than `t` in
  the lexicographic order of the dimension of its simplex and the difference `a q - a p`.
* `Stratum.prod h s₁ s₂` and `Stratum.face h s`: the strata of the target of a product or a face
  map given by strata of its sources. Their factors are those of `s₁` followed by those of
  `s₂` (`Stratum.factors_prod`), and those of `s` (`Stratum.factors_face`). The vertices and
  cut points of `Stratum.prod h s₁ s₂` are Tau Ceti's gluing `EndpointGluing.map` of those of
  `s₁` and `s₂`.
* `Stratum.face_face`: the strata given by two face maps omitting the same two vertices of
  `t.σ`, in either order, are the same.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open Simplicial

universe v u

namespace SymplecticGeometry

open SemiSSet

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}

/-- A stratum of a triple `t = (σ, p, q)` [Pardon2016, §7.1]: vertices
`0 = j 0 < ⋯ < j ℓ = n` of `σ`, cut points `0 = a 0 ≤ ⋯ ≤ a m = ℓ` with `1 ≤ m`, and generators
`p i` over the vertices `σ (j (a i))` with `p 0 = p` and `p m = q`. Its factors are the triples
`(σ|[j (a (i - 1)) … j (a i)], p (i - 1), p i)` for `1 ≤ i ≤ m`; so that each of them is a triple,
the action increases strictly from `p (i - 1)` to `p i` whenever `a (i - 1) = a i`.

Pardon also asks that the factors lie in the support of a flow module; that condition is not part
of this structure. -/
@[ext]
structure Stratum (t : Triple P) where
  /-- The number of vertices, minus one. -/
  ℓ : ℕ
  /-- The vertices of `t.σ` that the stratum keeps. -/
  j : Fin (ℓ + 1) ↪o Fin (t.n + 1)
  /-- The first vertex is the first vertex of `t.σ`. -/
  j_zero : j 0 = 0
  /-- The last vertex is the last vertex of `t.σ`. -/
  j_last : j (Fin.last ℓ) = Fin.last t.n
  /-- The number of factors. -/
  m : ℕ
  /-- There is at least one factor. -/
  one_le_m : 1 ≤ m
  /-- The cut points, as indices of the vertices `j`. -/
  a : Fin (m + 1) →o Fin (ℓ + 1)
  /-- The first cut point is the first vertex. -/
  a_zero : a 0 = 0
  /-- The last cut point is the last vertex. -/
  a_last : a (Fin.last m) = Fin.last ℓ
  /-- The generator at each cut point. -/
  p (i : Fin (m + 1)) : P.P (vertex t.σ (j (a i)))
  /-- The first generator is that of `t` at its first vertex. -/
  p_zero : p 0 ≍ t.p
  /-- The last generator is that of `t` at its last vertex. -/
  p_last : p (Fin.last m) ≍ t.q
  /-- On a factor with a single vertex, the action increases strictly. -/
  lt (i : Fin m) : a i.castSucc = a i.succ → P.a (p i.castSucc) < P.a (p i.succ)

/-- Strata of equal triples with the same vertices, cut points and generators are equal, as a
heterogeneous equality. -/
lemma Stratum.heq_of_triple_eq {t t' : Triple P} (e : t = t') {s : Stratum t} {s' : Stratum t'}
    (hℓ : s.ℓ = s'.ℓ) (hj : s.j ≍ s'.j) (hm : s.m = s'.m) (ha : s.a ≍ s'.a) (hp : s.p ≍ s'.p) :
    s ≍ s' := by
  subst e
  exact heq_of_eq (Stratum.ext hℓ hj hm ha hp)

namespace Stratum

variable {t : Triple P} (s : Stratum t)

/-- A stratum keeps at most the `n + 1` vertices of `t.σ`. -/
lemma ℓ_le : s.ℓ ≤ t.n := by simpa using Fintype.card_le_of_embedding s.j.toEmbedding

lemma a_castSucc_le_succ (i : Fin s.m) : (s.a i.castSucc : ℕ) ≤ s.a i.succ :=
  Fin.le_def.1 (s.a.monotone (Fin.castSucc_le_succ i))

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

/-- The embedding of the vertices of the `i`-th factor of a stratum into those of `t.σ`. -/
def factorEmb (i : Fin s.m) :
    Fin ((s.a i.succ : ℕ) - s.a i.castSucc + 1) ↪o Fin (t.n + 1) :=
  (Fin.intervalOrderEmb (m := s.ℓ + 1) (s.a i.castSucc : ℕ)
    (by have := s.a_castSucc_le_succ i; have := (s.a i.succ).isLt; omega)).trans s.j

lemma factorEmb_def (i : Fin s.m) :
    s.factorEmb i = (Fin.intervalOrderEmb (m := s.ℓ + 1) (s.a i.castSucc : ℕ)
      (by have := s.a_castSucc_le_succ i; have := (s.a i.succ).isLt; omega)).trans s.j :=
  (rfl)

lemma factorEmb_apply (i : Fin s.m) (k : Fin ((s.a i.succ : ℕ) - s.a i.castSucc + 1)) :
    s.factorEmb i k = s.j ⟨s.a i.castSucc + k, by
      have := s.a_castSucc_le_succ i; have := (s.a i.succ).isLt; omega⟩ := by
  simp only [factorEmb_def, RelEmbedding.coe_trans, Function.comp_apply]
  congr 1; ext; simp [Fin.intervalOrderEmb_apply_val]

lemma factorEmb_zero (i : Fin s.m) : s.factorEmb i 0 = s.j (s.a i.castSucc) := by
  rw [factorEmb_apply]; congr 1

lemma factorEmb_last (i : Fin s.m) :
    s.factorEmb i (Fin.last _) = s.j (s.a i.succ) := by
  rw [factorEmb_apply]; congr 1; ext
  have := s.a_castSucc_le_succ i; simp; omega

/-- The `i`-th factor of a stratum, for `i < m`: the triple on the face of `t.σ` with the
vertices `j (a i) < ⋯ < j (a (i + 1))` and the generators `p i` and `p (i + 1)`. -/
@[expose] def factor (i : Fin s.m) : Triple P :=
  t.restrict (s.factorEmb i) (s.factorEmb_zero i) (s.factorEmb_last i) (s.p i.castSucc)
    (s.p i.succ) fun h ↦ s.lt i (by
      have := s.a_castSucc_le_succ i; ext; omega)

@[simp]
lemma n_factor (i : Fin s.m) : (s.factor i).n = (s.a i.succ : ℕ) - s.a i.castSucc := (rfl)

@[simp]
lemma σ_factor (i : Fin s.m) : (s.factor i).σ = face t.σ (s.factorEmb i) := (rfl)

lemma p_factor_heq (i : Fin s.m) : (s.factor i).p ≍ s.p i.castSucc :=
  Triple.p_restrict_heq ..

lemma q_factor_heq (i : Fin s.m) : (s.factor i).q ≍ s.p i.succ :=
  Triple.q_restrict_heq ..

@[simp]
lemma a_p_factor (i : Fin s.m) : P.a (s.factor i).p = P.a (s.p i.castSucc) :=
  Triple.a_p_restrict ..

@[simp]
lemma a_q_factor (i : Fin s.m) : P.a (s.factor i).q = P.a (s.p i.succ) :=
  Triple.a_q_restrict ..

@[simp]
lemma gr_p_factor (i : Fin s.m) : P.gr (s.factor i).p = P.gr (s.p i.castSucc) :=
  Triple.gr_p_restrict ..

@[simp]
lemma gr_q_factor (i : Fin s.m) : P.gr (s.factor i).q = P.gr (s.p i.succ) :=
  Triple.gr_q_restrict ..

/-- A factor of a stratum is a triple `t'` on the face of `t.σ` along an embedding `f`, when they
have the same dimension, `f` takes the same vertices of `t.σ` as the factor, and they have the
same generators at their ends. -/
lemma factor_eq_of_σ_heq_face {t' : Triple P} {m : ℕ} (i : Fin s.m) (hn : (s.factor i).n = t'.n)
    (hm : t'.n = m) (f : Fin (m + 1) ↪o Fin (t.n + 1)) (hσ : t'.σ ≍ face t.σ f)
    (hf : ∀ x (hx : x ≤ (s.factor i).n), s.factorEmb i ⟨x, Nat.lt_succ_of_le hx⟩ =
      f ⟨x, Nat.lt_succ_of_le (hx.trans_eq (hn.trans hm))⟩)
    (hp : s.p i.castSucc ≍ t'.p) (hq : s.p i.succ ≍ t'.q) :
    s.factor i = t' :=
  Triple.ext hn ((face_heq_face _ _ _ (hn.trans hm) fun x ↦
      hf x (Nat.lt_succ_iff.1 x.isLt)).trans hσ.symm)
    ((s.p_factor_heq i).trans hp) ((s.q_factor_heq i).trans hq)

/-- Two factors of strata of the same triple are equal when they have the same dimension, take
the same vertices of `t.σ`, and have the same generators at their ends. -/
lemma factor_eq_factor {s' : Stratum t} (i : Fin s.m) (i' : Fin s'.m)
    (hn : (s.factor i).n = (s'.factor i').n)
    (he : ∀ x (hx : x ≤ (s.factor i).n), s.factorEmb i ⟨x, Nat.lt_succ_of_le hx⟩ =
      s'.factorEmb i' ⟨x, Nat.lt_succ_of_le (hx.trans_eq hn)⟩)
    (hp : s.p i.castSucc ≍ s'.p i'.castSucc) (hq : s.p i.succ ≍ s'.p i'.succ) :
    s.factor i = s'.factor i' :=
  s.factor_eq_of_σ_heq_face i hn (s'.n_factor i') (s'.factorEmb i') (heq_of_eq (s'.σ_factor i'))
    he
    (hp.trans (s'.p_factor_heq i').symm) (hq.trans (s'.q_factor_heq i').symm)

/-- The factors of a stratum, in order: the triples `(σ|[j (a (i - 1)) … j (a i)], p (i - 1), p i)`
for `1 ≤ i ≤ m`. -/
def factors : List (Triple P) := List.ofFn s.factor

lemma factors_def : s.factors = List.ofFn s.factor := (rfl)

@[simp]
lemma length_factors : s.factors.length = s.m := List.length_ofFn

@[simp]
lemma getElem_factors (i : ℕ) (hi : i < s.factors.length) :
    s.factors[i] = s.factor ⟨i, by simpa using hi⟩ := List.getElem_ofFn ..

/-- A stratum with a single factor has the list of factors `[s.factor i]`, for the one index
`i`. -/
lemma factors_eq_singleton_of_m_eq_one (hm : s.m = 1) (i : Fin s.m) :
    s.factors = [s.factor i] := by
  refine List.ext_getElem (by simp [hm]) fun n h₁ h₂ ↦ ?_
  rw [List.length_singleton] at h₂
  rw [getElem_factors, List.getElem_singleton]
  congr
  have := i.isLt
  omega

/-- The factors of a stratum are those before the `c`-th, the `c`-th, and those after it. -/
lemma take_append_factor_cons_drop (c : Fin s.m) :
    s.factors.take c ++ s.factor c :: s.factors.drop (c + 1) = s.factors := by
  conv_rhs => rw [← List.take_append_drop c s.factors]
  rw [List.drop_eq_getElem_cons (i := c) (by simp), getElem_factors]

/-- A splitting of the factors of `s` into a prefix of length `c`, one factor, and the rest is the
one around the factor `c` of `Stratum.take_append_factor_cons_drop`. -/
lemma eq_take_factors_of_factors_eq_append_cons {pre post : List (Triple P)} {t' : Triple P}
    {c : Fin s.m} (hs : s.factors = pre ++ t' :: post) (hl : pre.length = c) :
    pre = s.factors.take c ∧ t' = s.factor c ∧ post = s.factors.drop (c + 1) := by
  rw [← s.take_append_factor_cons_drop c] at hs
  obtain ⟨h₁, h₂⟩ := List.append_inj hs.symm (by simp [hl])
  obtain ⟨h₃, h₄⟩ := List.cons.inj h₂
  exact ⟨h₁, h₃, h₄⟩

/-- The factors of a stratum, split at two factors `c < d`: those before the `c`-th, the
`c`-th, those between the two, the `d`-th, and those after it. -/
lemma take_append_factor_cons_append_factor_cons_drop {c d : Fin s.m} (h : c < d) :
    s.factors.take c ++ s.factor c :: ((s.factors.drop (c + 1)).take (d - (c + 1)) ++
      s.factor d :: s.factors.drop (d + 1)) = s.factors := by
  have : (c : ℕ) < d := h
  conv_rhs => rw [← s.take_append_factor_cons_drop c,
    ← List.take_append_drop (d - (c + 1)) (s.factors.drop (c + 1))]
  rw [List.drop_drop, show c + 1 + (d - (c + 1)) = (d : ℕ) by omega,
    List.drop_eq_getElem_cons (i := d) (by simp), getElem_factors]

@[simp]
lemma mem_factors {t' : Triple P} : t' ∈ s.factors ↔ ∃ i, s.factor i = t' := List.mem_ofFn' ..

/-- The dimensions of the factors of a stratum add up to `ℓ`. -/
lemma sum_map_n_factors : (s.factors.map Triple.n).sum = s.ℓ := by
  rw [factors_def, List.map_ofFn, List.sum_ofFn]
  apply Nat.cast_injective (R := ℤ)
  have := Fin.sum_univ_succ_sub_castSucc fun i ↦ ((s.a i : ℕ) : ℤ)
  simp only [s.a_zero, s.a_last, Fin.val_zero, Fin.val_last, Nat.cast_zero, sub_zero] at this
  rw [Nat.cast_sum, ← this]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Nat.cast_sub (s.a_castSucc_le_succ i)]

/-- The codimension `(m - 1) + (n - ℓ)` of a stratum, with `m` factors on `ℓ + 1` of the
`n + 1` vertices of `t.σ`. -/
def codim : ℕ := (s.m - 1) + (t.n - s.ℓ)

lemma codim_def : s.codim = (s.m - 1) + (t.n - s.ℓ) := (rfl)

variable (t) in
/-- The top stratum of a triple: all the vertices of `t.σ` and a single factor, `t` itself. -/
def top : Stratum t where
  ℓ := t.n
  j := RelEmbedding.refl _
  j_zero := rfl
  j_last := rfl
  m := 1
  one_le_m := le_rfl
  a := ⟨fun i ↦ if i = 0 then 0 else Fin.last t.n, by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all⟩
  a_zero := rfl
  a_last := rfl
  p i := if h : i = 0 then
      P.cast (congrArg (vertex t.σ) (ite_eq_left h).symm) t.p
    else P.cast (congrArg (vertex t.σ) (ite_eq_right h).symm) t.q
  p_zero := by simp only [dite_true]; exact Generators.cast_heq _ _
  p_last := by
    simp only [Fin.last_eq_zero_iff, one_ne_zero, dite_false]; exact Generators.cast_heq _ _
  lt i h := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hn : t.n = 0 := by
      have : (if (0 : Fin 2) = 0 then (0 : Fin (t.n + 1)) else Fin.last t.n) =
          if (1 : Fin 2) = 0 then 0 else Fin.last t.n := h
      simp [Fin.ext_iff] at this
      omega
    simpa using t.lt hn

@[simp]
lemma ℓ_top : (top t).ℓ = t.n := (rfl)

@[simp]
lemma m_top : (top t).m = 1 := (rfl)

@[simp]
lemma val_j_top (k : Fin ((top t).ℓ + 1)) : ((top t).j k : ℕ) = k := (rfl)

lemma val_a_top (i : Fin ((top t).m + 1)) :
    ((top t).a i : ℕ) = if i = 0 then 0 else t.n := by
  split_ifs with h
  · rw [h, a_zero, Fin.val_zero]
  · obtain rfl : i = Fin.last _ := by
      have := i.isLt
      simp only [Fin.ext_iff, Fin.val_zero, m_top, Fin.val_last] at h this ⊢
      omega
    rw [a_last, Fin.val_last, ℓ_top]

@[simp]
lemma codim_top : (top t).codim = 0 := by simp [codim_def]

lemma factor_top (i : Fin (top t).m) : (top t).factor i = t := by
  rcases i with ⟨_ | k, hk⟩
  swap; · simp at hk
  have hn : ((top t).factor ⟨0, hk⟩).n = t.n := by simp [val_a_top]
  have hσ : ∀ (d : ℕ) (e : Fin (d + 1) ↪o Fin (t.n + 1)), d = t.n → face t.σ e ≍ t.σ := by
    rintro d e rfl
    rw [face_eq_self]
  exact Triple.ext hn (hσ _ _ hn) (((top t).p_factor_heq _).trans (top t).p_zero)
    (((top t).q_factor_heq _).trans (top t).p_last)

@[simp]
lemma factors_top : (top t).factors = [t] := by
  simp [factors_def, List.ofFn_succ, factor_top]

/-! ### Vertices and cut pairs of a stratum -/

/-- The vertices of `t.σ` that a stratum keeps: the range of `s.j`. -/
def vertices : Set (Fin (t.n + 1)) := Set.range s.j

lemma vertices_def : s.vertices = Set.range s.j := (rfl)

@[simp]
lemma mem_vertices {v : Fin (t.n + 1)} : v ∈ s.vertices ↔ ∃ k, s.j k = v := Iff.rfl

lemma j_mem_vertices (k : Fin (s.ℓ + 1)) : s.j k ∈ s.vertices := ⟨k, rfl⟩

@[simp high]
lemma zero_mem_vertices : 0 ∈ s.vertices := ⟨0, s.j_zero⟩

@[simp high]
lemma last_mem_vertices : Fin.last t.n ∈ s.vertices := ⟨Fin.last s.ℓ, s.j_last⟩

@[simp]
lemma vertices_top : (top t).vertices = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ ⟨v, rfl⟩

/-- A stratum that keeps fewer than the `n + 1` vertices of `t.σ` misses one of them. -/
lemma exists_notMem_vertices_of_ℓ_lt (hℓ : s.ℓ < t.n) : ∃ v, v ∉ s.vertices := by
  by_contra! h
  have := Fintype.card_le_of_surjective s.j fun v ↦ s.mem_vertices.1 (h v)
  simp only [Fintype.card_fin] at this
  omega

/-- A vertex that a stratum does not keep is not the first vertex of `t.σ`. -/
lemma ne_zero_of_notMem_vertices {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) : v ≠ 0 :=
  fun h ↦ hv (h ▸ s.zero_mem_vertices)

/-- A vertex that a stratum does not keep is not the last vertex of `t.σ`. -/
lemma ne_last_of_notMem_vertices {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) : v ≠ Fin.last t.n :=
  fun h ↦ hv (h ▸ s.last_mem_vertices)

/-- The `i`-th cut pair of a stratum: the cut point `s.j (s.a i)`, as a vertex of `t.σ`, together
with the generator `s.p i` over it. -/
def cut (i : Fin (s.m + 1)) : Σ v : Fin (t.n + 1), P.P (vertex t.σ v) := ⟨s.j (s.a i), s.p i⟩

lemma cut_def (i : Fin (s.m + 1)) : s.cut i = ⟨s.j (s.a i), s.p i⟩ := (rfl)

@[simp]
lemma cut_fst (i : Fin (s.m + 1)) : (s.cut i).1 = s.j (s.a i) := (rfl)

/-- The first cut pair of a stratum is the first vertex with the generator `t.p`. -/
@[simp]
lemma cut_zero : s.cut 0 = ⟨0, t.p⟩ :=
  Sigma.ext ((congrArg s.j s.a_zero).trans s.j_zero) s.p_zero

/-- The last cut pair of a stratum is the last vertex with the generator `t.q`. -/
@[simp]
lemma cut_last : s.cut (Fin.last s.m) = ⟨Fin.last t.n, t.q⟩ :=
  Sigma.ext ((congrArg s.j s.a_last).trans s.j_last) s.p_last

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

/-- The cut pairs of a stratum: the range of `s.cut`. -/
def cuts : Set (Σ v : Fin (t.n + 1), P.P (vertex t.σ v)) := Set.range s.cut

lemma cuts_def : s.cuts = Set.range s.cut := (rfl)

@[simp]
lemma mem_cuts {x : Σ v : Fin (t.n + 1), P.P (vertex t.σ v)} :
    x ∈ s.cuts ↔ ∃ i, s.cut i = x := Iff.rfl

lemma cut_mem_cuts (i : Fin (s.m + 1)) : s.cut i ∈ s.cuts := ⟨i, rfl⟩

@[simp high]
lemma zero_mem_cuts : (⟨0, t.p⟩ : Σ v, P.P (vertex t.σ v)) ∈ s.cuts := ⟨0, s.cut_zero⟩

@[simp high]
lemma last_mem_cuts : (⟨Fin.last t.n, t.q⟩ : Σ v, P.P (vertex t.σ v)) ∈ s.cuts :=
  ⟨Fin.last s.m, s.cut_last⟩

/-- The cut pairs of the top stratum are the first vertex with `t.p` and the last vertex with
`t.q`. -/
@[simp]
lemma cuts_top : (top t).cuts = {⟨0, t.p⟩, ⟨Fin.last t.n, t.q⟩} := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset_iff.2
    ⟨(top t).zero_mem_cuts, Set.singleton_subset_iff.2 (top t).last_mem_cuts⟩)
  rintro _ ⟨i, rfl⟩
  obtain rfl | rfl : i = 0 ∨ i = Fin.last (top t).m := by
    rcases i with ⟨_ | _ | k, hk⟩
    · exact .inl rfl
    · exact .inr rfl
    · simp at hk
  · exact .inl (top t).cut_zero
  · exact .inr (top t).cut_last

/-- A stratum is determined by its vertices and its cut pairs: the vertices, listed in increasing
order, give `ℓ` and `j`, and the cut pairs, listed in the lexicographic order of vertex and action
(`strictMono_toLex_cut`), give `m`, `a` and `p`. -/
theorem ext_of_vertices_cuts {s s' : Stratum t} (hv : s.vertices = s'.vertices)
    (hc : s.cuts = s'.cuts) : s = s' := by
  obtain ⟨hℓ, hj⟩ :=
    Fin.exists_eq_cast_of_strictMono_of_range_eq s.j.strictMono s'.j.strictMono
      (by rwa [vertices_def, vertices_def] at hv)
  obtain ⟨hm, hk⟩ := Fin.exists_eq_cast_of_strictMono_of_range_eq s.strictMono_toLex_cut
    s'.strictMono_toLex_cut <| by
      simpa only [cuts_def, ← Set.range_comp, Function.comp_def] using
        congrArg (Set.image fun x : Σ v, P.P (vertex t.σ v) ↦ toLex (x.1, P.a x.2)) hc
  -- each cut pair of `s` is the cut pair of `s'` at the same index
  have hcut (i : Fin (s.m + 1)) : s.cut i = s'.cut (i.cast hm) := by
    obtain ⟨k, hk'⟩ := s'.mem_cuts.1 (hc ▸ s.cut_mem_cuts i)
    rw [← hk', s'.strictMono_toLex_cut.injective
      ((congrArg (fun x ↦ toLex (x.1, P.a x.2)) hk').trans (hk i))]
  clear hk hc hv
  revert hℓ hj hm hcut
  obtain ⟨ℓ, j, -, -, m, -, a, -, -, p, -, -, -⟩ := s
  obtain ⟨ℓ', j', -, -, m', -, a', -, -, p', -, -, -⟩ := s'
  intro hℓ hj hm hcut
  dsimp only at hℓ hm
  obtain rfl : ℓ = ℓ' := Nat.add_right_cancel hℓ
  obtain rfl : m = m' := Nat.add_right_cancel hm
  simp only [Fin.cast_eq_self, cut_def, Sigma.mk.injEq] at hj hcut
  obtain rfl : j = j' := DFunLike.ext _ _ hj
  obtain rfl : a = a' := OrderHom.ext _ _ (funext fun i ↦ j.injective (hcut i).1)
  obtain rfl : p = p' := funext fun i ↦ eq_of_heq (hcut i).2
  rfl

/-! ### Strata of codimension zero -/

/-- A stratum with a single factor that keeps every vertex of `t.σ` is the top stratum. -/
lemma eq_top_of_m_eq_one_of_ℓ_eq (hm : s.m = 1) (hℓ : s.ℓ = t.n) : s = top t := by
  obtain ⟨ℓ, j, j_zero, j_last, m, one_le_m, a, a_zero, a_last, p, p_zero, p_last, lt⟩ := s
  dsimp only at hm hℓ
  subst hm hℓ
  obtain rfl : j = RelEmbedding.refl _ := by
    ext k
    exact congrArg Fin.val (congrFun j.strictMono.eq_id k)
  obtain rfl : a = (top t).a := by
    ext i
    rcases i with ⟨_ | _ | k, hk⟩
    · exact congrArg Fin.val (a_zero.trans (top t).a_zero.symm)
    · exact congrArg Fin.val (a_last.trans (top t).a_last.symm)
    · omega
  obtain rfl : p = (top t).p := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩
    · exact eq_of_heq (p_zero.trans (top t).p_zero.symm)
    · exact eq_of_heq (p_last.trans (top t).p_last.symm)
    · omega
  -- every field is now that of `top t`, by its definition
  rfl

/-- A stratum has codimension zero exactly when it is the top stratum. -/
lemma codim_eq_zero_iff : s.codim = 0 ↔ s = top t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ codim_top⟩
  have := s.one_le_m
  have := s.ℓ_le
  rw [codim_def] at h
  exact s.eq_top_of_m_eq_one_of_ℓ_eq (by omega) (by omega)

/-! ### Factors are smaller than the triple -/

/-- The generator at the first cut point has the action of `t.p`. -/
@[simp]
lemma a_p_zero : P.a (s.p 0) = P.a t.p :=
  Generators.a_eq_of_heq (congrArg _ ((congrArg s.j s.a_zero).trans s.j_zero)) s.p_zero

/-- The generator at the last cut point has the action of `t.q`. -/
@[simp]
lemma a_p_last : P.a (s.p (Fin.last s.m)) = P.a t.q :=
  Generators.a_eq_of_heq (congrArg _ ((congrArg s.j s.a_last).trans s.j_last)) s.p_last

/-- On a stratum, the action of the generators does not decrease between two cut points that are
the same vertex. -/
lemma a_p_le_of_a_eq {k k' : Fin (s.m + 1)} (hk : k ≤ k') (h : s.a k = s.a k') :
    P.a (s.p k) ≤ P.a (s.p k') := by
  rcases hk.lt_or_eq with hk | rfl
  · exact (s.a_p_lt_of_a_eq hk h).le
  · exact le_rfl

/-- A factor of a stratum other than the top stratum is smaller than `t` in the lexicographic
order on the dimension of the simplex and then the difference `a q - a p` of the actions: either
it has fewer vertices, or it keeps every vertex and then the stratum has another factor, with a
single vertex, on which the action increases strictly. -/
theorem toLex_factor_lt (hs : s ≠ top t) (i : Fin s.m) :
    toLex ((s.factor i).n, P.a (s.factor i).q - P.a (s.factor i).p) <
      toLex (t.n, P.a t.q - P.a t.p) := by
  have h₁ := s.a_castSucc_le_succ i
  have := (s.a i.succ).isLt
  have hℓ := s.ℓ_le
  have hn := s.n_factor i
  rw [Prod.Lex.toLex_lt_toLex]
  rcases Nat.lt_or_ge (s.factor i).n t.n with h | h
  · exact .inl h
  refine .inr ⟨by omega, ?_⟩
  have hm : s.m ≠ 1 := fun hm ↦ hs (s.eq_top_of_m_eq_one_of_ℓ_eq hm (by omega))
  have := s.one_le_m
  have ha₀ : s.a 0 = s.a i.castSucc := s.a_zero.trans (Fin.ext (by simp; omega))
  have ha₁ : s.a i.succ = s.a (Fin.last s.m) := (Fin.ext (by simp; omega)).trans s.a_last.symm
  have h₀ := s.a_p_le_of_a_eq (Fin.zero_le _) ha₀
  have hl := s.a_p_le_of_a_eq (Fin.le_last _) ha₁
  rw [a_p_zero] at h₀
  rw [a_p_last] at hl
  rw [a_p_factor, a_q_factor]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · have := s.a_p_lt_of_a_eq (k := i.succ) (k' := Fin.last s.m)
      (by rw [Fin.lt_def]; simp; omega) ha₁
    rw [a_p_last] at this
    linarith
  · have := s.a_p_lt_of_a_eq (k := 0) (k' := i.castSucc) (by rw [Fin.lt_def]; simp; omega) ha₀
    rw [a_p_zero] at this
    linarith

variable {t' t₁ t₂ : Triple P} {k : ℕ}

/-! #### The stratum from a face map -/

/-- The stratum of `t` that a stratum `s` of the source `t'` of the face map of `t` at `k`
gives: the same cut points and generators, with the vertices of `s` carried into `t.σ` along
`h.emb`, which omits the vertex `k`. -/
def face (h : t.IsFace k t') (s : Stratum t') : Stratum t where
  ℓ := s.ℓ
  j := s.j.trans h.emb
  j_zero := by rw [RelEmbedding.trans_apply, s.j_zero, h.emb_zero]
  j_last := by rw [RelEmbedding.trans_apply, s.j_last, h.emb_last]
  m := s.m
  one_le_m := s.one_le_m
  a := s.a
  a_zero := s.a_zero
  a_last := s.a_last
  p i := P.cast (h.vertex_eq _) (s.p i)
  p_zero := (Generators.cast_heq _ _).trans (s.p_zero.trans h.p_heq)
  p_last := (Generators.cast_heq _ _).trans (s.p_last.trans h.q_heq)
  lt i hi := (Generators.a_cast _ _).trans_lt
    ((s.lt i hi).trans_eq (Generators.a_cast _ _).symm)

section face

variable (h : t.IsFace k t') (s : Stratum t')

@[simp]
lemma ℓ_face : (s.face h).ℓ = s.ℓ := (rfl)

@[simp]
lemma m_face : (s.face h).m = s.m := (rfl)

/-- The vertices of `s.face h` are those of `s`, carried into `t.σ` by `h.emb`. -/
@[simp]
lemma j_face (i : Fin ((s.face h).ℓ + 1)) :
    (s.face h).j i = h.emb (s.j (Fin.cast (congrArg (· + 1) (s.ℓ_face h)) i)) := (rfl)

/-- The cut points of `s.face h` are those of `s`. -/
@[simp]
lemma val_a_face (i : Fin ((s.face h).m + 1)) :
    ((s.face h).a i : ℕ) = s.a (Fin.cast (congrArg (· + 1) (s.m_face h)) i) := (rfl)

/-- The generators of `s.face h` are those of `s`. -/
lemma p_face_heq (i : Fin ((s.face h).m + 1)) :
    (s.face h).p i ≍ s.p (Fin.cast (congrArg (· + 1) (s.m_face h)) i) :=
  Generators.cast_heq (h.vertex_eq _) _

/-- The cut vertices of `s.face h` are those of `s`, carried into `t.σ` by `h.emb`. -/
lemma j_a_face (i : Fin ((s.face h).m + 1)) :
    (s.face h).j ((s.face h).a i) =
      h.emb (s.j (s.a (Fin.cast (congrArg (· + 1) (s.m_face h)) i))) := by
  rw [j_face]
  exact congrArg (fun x ↦ h.emb (s.j x)) (Fin.ext ((Fin.val_cast ..).trans (val_a_face h s i)))

/-- The cut pairs of `s.face h` are those of `s`, carried into `t.σ` along `h.emb`. -/
@[simp]
lemma cut_face (i : Fin ((s.face h).m + 1)) :
    (s.face h).cut i = Sigma.map h.emb (fun v ↦ P.cast (h.vertex_eq v))
      (s.cut (Fin.cast (congrArg (· + 1) (s.m_face h)) i)) := by
  rw [cut_def, cut_def]
  exact Sigma.ext (j_a_face h s i)
    ((s.p_face_heq h i).trans (Generators.cast_heq (h.vertex_eq _) _).symm)

/-- The vertices of `s.face h` are those of `s`, carried into `t.σ`. -/
@[simp]
lemma vertices_face : (s.face h).vertices = h.emb '' s.vertices := by
  rw [vertices_def, vertices_def,
    show ⇑(s.face h).j = h.emb ∘ s.j ∘ finCongr (congrArg (· + 1) (s.ℓ_face h)) from
    funext (j_face h s), Set.range_comp, Function.Surjective.range_comp (finCongr _).surjective]

/-- The cut pairs of `s.face h`, each a cut vertex with its generator, are those of `s`,
carried into `t.σ` along `h.emb`. -/
@[simp]
lemma cuts_face :
    (s.face h).cuts = Sigma.map h.emb (fun v ↦ P.cast (h.vertex_eq v)) '' s.cuts := by
  rw [cuts_def, cuts_def, ← Function.Surjective.range_comp
    (finCongr (congrArg (· + 1) (s.m_face h))).surjective, ← Set.range_comp]
  exact congrArg Set.range (funext (cut_face h s))

/-- A face map raises the codimension by one. -/
@[simp]
lemma codim_face : (s.face h).codim = s.codim + 1 := by
  have := h.n_eq; have := s.ℓ_le
  simp only [codim_def, m_face, ℓ_face]; omega

/-- The vertices of `t.σ` that the `i`-th factor of `s.face h` takes are those of the `i`-th
factor of `s`, carried into `t.σ` along `h.emb`. -/
lemma factorEmb_face (i : Fin (s.face h).m) (x : ℕ)
    (hx : x < ((s.face h).a i.succ : ℕ) - (s.face h).a i.castSucc + 1)
    (hx' : x < (s.a (Fin.cast (s.m_face h) i).succ : ℕ) -
      s.a (Fin.cast (s.m_face h) i).castSucc + 1) :
    (s.face h).factorEmb i ⟨x, hx⟩ = h.emb (s.factorEmb (Fin.cast (s.m_face h) i) ⟨x, hx'⟩) := by
  rw [factorEmb_apply, j_face, factorEmb_apply]
  exact congrArg (fun y ↦ h.emb (s.j y)) (Fin.ext (by simp))

/-- The factors of `s.face h` are those of `s`. -/
lemma factor_face (i : Fin (s.face h).m) :
    (s.face h).factor i = s.factor (Fin.cast (s.m_face h) i) := by
  have e₁ := val_a_face h s i.castSucc
  have e₂ := val_a_face h s i.succ
  rw [show Fin.cast (congrArg (· + 1) (s.m_face h)) i.castSucc =
      (Fin.cast (s.m_face h) i).castSucc from Fin.ext (by simp)] at e₁
  rw [show Fin.cast (congrArg (· + 1) (s.m_face h)) i.succ =
      (Fin.cast (s.m_face h) i).succ from Fin.ext (by simp)] at e₂
  refine (s.face h).factor_eq_of_σ_heq_face i (by rw [n_factor, n_factor, e₁, e₂])
    (s.n_factor _) ((s.factorEmb _).trans h.emb)
    (heq_of_eq (by rw [σ_factor, ← h.face_emb, face_face])) (fun x _ ↦ ?_)
    ((s.p_face_heq h _).trans
      ((congr_arg_heq s.p (Fin.ext (by simp))).trans (s.p_factor_heq _).symm))
    ((s.p_face_heq h _).trans
      ((congr_arg_heq s.p (Fin.ext (by simp))).trans (s.q_factor_heq _).symm))
  rw [RelEmbedding.coe_trans, Function.comp_apply]
  exact factorEmb_face h s i x _ _

/-- The factors of `s.face h` are those of `s`. -/
@[simp]
lemma factors_face : (s.face h).factors = s.factors := by
  rw [factors_def, factors_def, List.ofFn_congr (s.m_face h)]
  congr 1; funext i; simp [factor_face]

end face

/-- The strata given by two face maps, omitting the interior vertices `j < k` of `t.σ` first `k`
and then `j`, or first `j` and then `k - 1`, are the same, as the identity
`FlowModule.face_face` of a flow module asks of its face maps. -/
protected theorem face_face {t₃ : Triple P} {j : ℕ} (hjk : j < k) (h₁ : t.IsFace k t₁)
    (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃) (h₄ : t₃.IsFace (k - 1) t₂) (s : Stratum t₂) :
    (s.face h₂).face h₁ = (s.face h₄).face h₃ := by
  refine ext_of_vertices_cuts ?_ ?_
  · simp only [vertices_face, Set.image_image, Triple.IsFace.emb_emb hjk h₁ h₂ h₃ h₄]
  · rw [cuts_face, cuts_face, cuts_face, cuts_face,
      Generators.image_sigma_map_cast_image _ _ (Triple.IsFace.emb_emb hjk h₁ h₂ h₃ h₄),
      Generators.image_sigma_map_cast_image _ _ fun _ ↦ rfl]

/-! #### The stratum from a product map -/

section prod

open TauCeti.SimplexCategory

variable (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)

/-- The vertices of `prod h s₁ s₂`: the gluing `EndpointGluing.map` of `s₁.j`, which keeps the
last vertex, to `s₂.j`, which keeps the first, so that those of `s₂` are shifted by `t₁.n`. -/
private def prodJ : Fin (s₁.ℓ + s₂.ℓ + 1) → Fin (t.n + 1) := fun i ↦
  Fin.cast (congrArg (· + 1) h.n_eq)
    ((EndpointGluing.map (TopPreserving.homMk (SimplexCategory.Hom.mk s₁.j.toOrderHom) s₁.j_last)
      (BotPreserving.homMk (SimplexCategory.Hom.mk s₂.j.toOrderHom) s₂.j_zero)).toOrderHom i)

private lemma val_prodJ_of_le {i : Fin (s₁.ℓ + s₂.ℓ + 1)} (hi : (i : ℕ) ≤ s₁.ℓ) :
    (prodJ h s₁ s₂ i : ℕ) = s₁.j ⟨i, by omega⟩ := by
  simp only [prodJ, Fin.val_cast]
  rw [EndpointGluing.map_toOrderHom_val_of_le]
  · simp
  · exact hi

private lemma val_prodJ_of_ge {i : Fin (s₁.ℓ + s₂.ℓ + 1)} (hi : s₁.ℓ ≤ (i : ℕ)) :
    (prodJ h s₁ s₂ i : ℕ) = t₁.n + s₂.j ⟨i - s₁.ℓ, by omega⟩ := by
  simp only [prodJ, Fin.val_cast]
  rw [EndpointGluing.map_toOrderHom_val_of_ge]
  · simp
  · exact hi

private lemma prodJ_strictMono : StrictMono (prodJ h s₁ s₂) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i ↦ Fin.lt_def.2 ?_
  have := i.isLt
  by_cases hi : (i : ℕ) < s₁.ℓ
  · rw [val_prodJ_of_le h s₁ s₂ (by simp; omega), val_prodJ_of_le h s₁ s₂ (by simp; omega)]
    exact s₁.j.strictMono (Fin.lt_def.2 (by simp))
  · rw [val_prodJ_of_ge h s₁ s₂ (by simp; omega), val_prodJ_of_ge h s₁ s₂ (by simp; omega)]
    exact Nat.add_lt_add_left (s₂.j.strictMono (Fin.lt_def.2 (by simp; omega))) _

/-- The cut points of `prod h s₁ s₂`: the gluing `EndpointGluing.map` of `s₁.a` to `s₂.a`, so
that those of `s₂` are shifted by `s₁.ℓ`. -/
private def prodA : Fin (s₁.m + s₂.m + 1) →o Fin (s₁.ℓ + s₂.ℓ + 1) :=
  (EndpointGluing.map (TopPreserving.homMk (SimplexCategory.Hom.mk s₁.a) s₁.a_last)
    (BotPreserving.homMk (SimplexCategory.Hom.mk s₂.a) s₂.a_zero)).toOrderHom

-- `EndpointGluing.map_toOrderHom_val_of_le/_of_ge` at `prodA`: the generators of `prod` and the
-- proofs of its fields need them before `val_a_prod_of_le/_of_ge` can be stated.
private lemma val_prodA_of_le {i : Fin (s₁.m + s₂.m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    (prodA s₁ s₂ i : ℕ) = s₁.a ⟨i, by omega⟩ := by
  rw [prodA, EndpointGluing.map_toOrderHom_val_of_le]
  · simp
  · exact hi

private lemma val_prodA_of_ge {i : Fin (s₁.m + s₂.m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    (prodA s₁ s₂ i : ℕ) = s₁.ℓ + s₂.a ⟨i - s₁.m, by omega⟩ := by
  rw [prodA, EndpointGluing.map_toOrderHom_val_of_ge]
  · simp
  · exact hi

private lemma vertex_prod_left {i : Fin (s₁.m + s₂.m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    vertex t₁.σ (s₁.j (s₁.a ⟨i, by omega⟩)) = vertex t.σ (prodJ h s₁ s₂ (prodA s₁ s₂ i)) := by
  have := (s₁.a ⟨i, by omega⟩).isLt
  rw [h.vertex_left]; congr 1; ext
  rw [Triple.IsProd.val_embLeft, val_prodJ_of_le h s₁ s₂ (by rw [val_prodA_of_le s₁ s₂ hi]; omega)]
  congr 3; exact Fin.ext (val_prodA_of_le s₁ s₂ hi).symm

private lemma vertex_prod_right {i : Fin (s₁.m + s₂.m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    vertex t₂.σ (s₂.j (s₂.a ⟨i - s₁.m, by omega⟩)) =
      vertex t.σ (prodJ h s₁ s₂ (prodA s₁ s₂ i)) := by
  rw [h.vertex_right]; congr 1; ext
  rw [Triple.IsProd.val_embRight, val_prodJ_of_ge h s₁ s₂ (by rw [val_prodA_of_ge s₁ s₂ hi]; omega)]
  congr 3; exact Fin.ext (by simp only [val_prodA_of_ge s₁ s₂ hi]; omega)

/-- The generators of `prod h s₁ s₂`: those of `s₁`, followed by those of `s₂` after the
first; the last generator of `s₁` and the first of `s₂` are both the generator of the cut. -/
private def prodP (i : Fin (s₁.m + s₂.m + 1)) : P.P (vertex t.σ (prodJ h s₁ s₂ (prodA s₁ s₂ i))) :=
  if hi : (i : ℕ) ≤ s₁.m then P.cast (vertex_prod_left h s₁ s₂ hi) (s₁.p ⟨i, by omega⟩)
  else P.cast (vertex_prod_right h s₁ s₂ (by omega)) (s₂.p ⟨i - s₁.m, by omega⟩)

private lemma prodP_heq_of_le {i : Fin (s₁.m + s₂.m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    prodP h s₁ s₂ i ≍ s₁.p ⟨i, by omega⟩ := by
  simp only [prodP, hi, ↓reduceDIte]; exact Generators.cast_heq _ _

private lemma prodP_heq_of_ge {i : Fin (s₁.m + s₂.m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    prodP h s₁ s₂ i ≍ s₂.p ⟨i - s₁.m, by omega⟩ := by
  rcases hi.lt_or_eq with hi | hi
  · simp only [prodP, hi.not_ge, ↓reduceDIte]; exact Generators.cast_heq _ _
  · refine (prodP_heq_of_le h s₁ s₂ hi.ge).trans ?_
    have h₁ : (⟨i, by omega⟩ : Fin (s₁.m + 1)) = Fin.last _ := Fin.ext hi.symm
    have h₂ : (⟨i - s₁.m, by omega⟩ : Fin (s₂.m + 1)) = 0 := Fin.ext (by simp; omega)
    rw [h₁, h₂]
    exact s₁.p_last.trans (h.q_heq_p.trans s₂.p_zero.symm)

private lemma a_prodP_of_le {i : Fin (s₁.m + s₂.m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    P.a (prodP h s₁ s₂ i) = P.a (s₁.p ⟨i, by omega⟩) :=
  Generators.a_eq_of_heq (vertex_prod_left h s₁ s₂ hi).symm (prodP_heq_of_le h s₁ s₂ hi)

private lemma a_prodP_of_ge {i : Fin (s₁.m + s₂.m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    P.a (prodP h s₁ s₂ i) = P.a (s₂.p ⟨i - s₁.m, by omega⟩) :=
  Generators.a_eq_of_heq (vertex_prod_right h s₁ s₂ hi).symm (prodP_heq_of_ge h s₁ s₂ hi)

/-- The stratum of `t` that strata `s₁` and `s₂` of the two sources `t₁` and `t₂` of a product
map into `t` give: the vertices and cut points of `s₁`, followed by those of `s₂` shifted by
`t₁.n`, so that the vertex `t₁.n`, with the generator of the cut, becomes a cut point. -/
def prod : Stratum t where
  ℓ := s₁.ℓ + s₂.ℓ
  j := OrderEmbedding.ofStrictMono _ (prodJ_strictMono h s₁ s₂)
  j_zero := by
    ext
    rw [OrderEmbedding.coe_ofStrictMono, val_prodJ_of_le h s₁ s₂ (Nat.zero_le _)]
    simp [s₁.j_zero]
  j_last := by
    have := h.n_eq
    ext
    rw [OrderEmbedding.coe_ofStrictMono, val_prodJ_of_ge h s₁ s₂ (by simp)]
    simp only [Fin.val_last, Nat.add_sub_cancel_left]
    rw [show (⟨s₂.ℓ, by omega⟩ : Fin (s₂.ℓ + 1)) = Fin.last _ from rfl, s₂.j_last, Fin.val_last]
    omega
  m := s₁.m + s₂.m
  one_le_m := by have := s₁.one_le_m; omega
  a := prodA s₁ s₂
  a_zero := by
    ext
    rw [val_prodA_of_le s₁ s₂ (Nat.zero_le _)]
    simp [s₁.a_zero]
  a_last := by
    ext
    rw [val_prodA_of_ge s₁ s₂ (by simp)]
    simp only [Fin.val_last, Nat.add_sub_cancel_left]
    rw [show (⟨s₂.m, by omega⟩ : Fin (s₂.m + 1)) = Fin.last _ from rfl, s₂.a_last, Fin.val_last]
  p := prodP h s₁ s₂
  p_zero := (prodP_heq_of_le h s₁ s₂ (by simp)).trans (s₁.p_zero.trans h.p_heq)
  p_last := (prodP_heq_of_ge h s₁ s₂ (by simp)).trans
    ((congr_arg_heq s₂.p (Fin.ext (by simp))).trans (s₂.p_last.trans h.q_heq))
  lt i hi := by
    have hi' : (prodA s₁ s₂ i.castSucc : ℕ) = prodA s₁ s₂ i.succ := congrArg Fin.val hi
    by_cases hm : (i : ℕ) < s₁.m
    · have h₁ : (i.castSucc : ℕ) ≤ s₁.m := by simp; omega
      have h₂ : (i.succ : ℕ) ≤ s₁.m := by simp; omega
      refine (a_prodP_of_le h s₁ s₂ h₁).trans_lt
        (lt_of_lt_of_eq ?_ (a_prodP_of_le h s₁ s₂ h₂).symm)
      refine s₁.lt ⟨i, hm⟩ (Fin.ext ?_)
      rw [val_prodA_of_le s₁ s₂ h₁, val_prodA_of_le s₁ s₂ h₂] at hi'
      exact hi'
    · have h₁ : s₁.m ≤ (i.castSucc : ℕ) := by simp; omega
      have h₂ : s₁.m ≤ (i.succ : ℕ) := by simp; omega
      refine (a_prodP_of_ge h s₁ s₂ h₁).trans_lt
        (lt_of_lt_of_eq ?_ (a_prodP_of_ge h s₁ s₂ h₂).symm)
      rw [val_prodA_of_ge s₁ s₂ h₁, val_prodA_of_ge s₁ s₂ h₂, Nat.add_left_cancel_iff] at hi'
      have := s₂.lt ⟨i - s₁.m, by omega⟩ (Fin.ext (by convert hi' using 3 <;> simp; omega))
      rwa [show (⟨i.castSucc - s₁.m, by simp; omega⟩ : Fin (s₂.m + 1)) =
          (⟨i - s₁.m, by omega⟩ : Fin s₂.m).castSucc from Fin.ext (by simp),
        show (⟨i.succ - s₁.m, by simp; omega⟩ : Fin (s₂.m + 1)) =
          (⟨i - s₁.m, by omega⟩ : Fin s₂.m).succ from Fin.ext (by simp; omega)]

@[simp]
lemma ℓ_prod : (prod h s₁ s₂).ℓ = s₁.ℓ + s₂.ℓ := (rfl)

@[simp]
lemma m_prod : (prod h s₁ s₂).m = s₁.m + s₂.m := (rfl)

/-- The first vertices of `prod h s₁ s₂` are those of `s₁`. -/
lemma val_j_prod_of_le {i : Fin ((prod h s₁ s₂).ℓ + 1)} (hi : (i : ℕ) ≤ s₁.ℓ) :
    ((prod h s₁ s₂).j i : ℕ) = s₁.j ⟨i, by omega⟩ :=
  val_prodJ_of_le h s₁ s₂ hi

/-- The last vertices of `prod h s₁ s₂` are those of `s₂`, shifted by `t₁.n`. -/
lemma val_j_prod_of_ge {i : Fin ((prod h s₁ s₂).ℓ + 1)} (hi : s₁.ℓ ≤ (i : ℕ)) :
    ((prod h s₁ s₂).j i : ℕ) =
      t₁.n + s₂.j ⟨i - s₁.ℓ, by have := i.isLt; have := ℓ_prod h s₁ s₂; omega⟩ :=
  val_prodJ_of_ge h s₁ s₂ hi

/-- The first cut points of `prod h s₁ s₂` are those of `s₁`. -/
lemma val_a_prod_of_le {i : Fin ((prod h s₁ s₂).m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    ((prod h s₁ s₂).a i : ℕ) = s₁.a ⟨i, by omega⟩ :=
  val_prodA_of_le s₁ s₂ hi

/-- The last cut points of `prod h s₁ s₂` are those of `s₂`, shifted by `s₁.ℓ`. -/
lemma val_a_prod_of_ge {i : Fin ((prod h s₁ s₂).m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    ((prod h s₁ s₂).a i : ℕ) =
      s₁.ℓ + s₂.a ⟨i - s₁.m, by have := i.isLt; have := m_prod h s₁ s₂; omega⟩ :=
  val_prodA_of_ge s₁ s₂ hi

/-- The first generators of `prod h s₁ s₂` are those of `s₁`. -/
lemma p_prod_heq_of_le {i : Fin ((prod h s₁ s₂).m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    (prod h s₁ s₂).p i ≍ s₁.p ⟨i, by omega⟩ :=
  prodP_heq_of_le h s₁ s₂ hi

/-- The last generators of `prod h s₁ s₂` are those of `s₂`; the generator at the cut `t₁.n`
is both the last of `s₁` and the first of `s₂`. -/
lemma p_prod_heq_of_ge {i : Fin ((prod h s₁ s₂).m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    (prod h s₁ s₂).p i ≍
      s₂.p ⟨i - s₁.m, by have := i.isLt; have := m_prod h s₁ s₂; omega⟩ :=
  prodP_heq_of_ge h s₁ s₂ hi

/-- A product map adds the codimensions of its two strata, and one more for the new cut. -/
@[simp]
lemma codim_prod : (prod h s₁ s₂).codim = s₁.codim + s₂.codim + 1 := by
  have := h.n_eq; have := s₁.ℓ_le; have := s₂.ℓ_le; have := s₁.one_le_m; have := s₂.one_le_m
  simp only [codim_def, m_prod, ℓ_prod]; omega

/-- The vertices of `t.σ` that a first factor of `prod h s₁ s₂` takes are those of the factor of
`s₁`, carried into `t.σ` along `h.embLeft`. -/
lemma factorEmb_prod_of_lt (i : Fin (prod h s₁ s₂).m) (hi : (i : ℕ) < s₁.m) (x : ℕ)
    (hx : x < ((prod h s₁ s₂).a i.succ : ℕ) - (prod h s₁ s₂).a i.castSucc + 1)
    (hx' : x < (s₁.a (⟨i, hi⟩ : Fin s₁.m).succ : ℕ) - s₁.a (⟨i, hi⟩ : Fin s₁.m).castSucc + 1) :
    (prod h s₁ s₂).factorEmb i ⟨x, hx⟩ = h.embLeft (s₁.factorEmb ⟨i, hi⟩ ⟨x, hx'⟩) := by
  have h₁ : (i.castSucc : ℕ) ≤ s₁.m := by simp; omega
  have h₂ : (i.succ : ℕ) ≤ s₁.m := by simp; omega
  have e₁ := val_a_prod_of_le h s₁ s₂ h₁
  have e₂ := val_a_prod_of_le h s₁ s₂ h₂
  have := (s₁.a ⟨_, Nat.lt_succ_of_le h₂⟩).isLt
  refine Fin.ext ?_
  rw [factorEmb_apply]
  refine (val_j_prod_of_le h s₁ s₂ (by simp only [e₁, e₂] at hx this ⊢; omega)).trans ?_
  rw [Triple.IsProd.val_embLeft, factorEmb_apply]
  congr 3
  simp [e₁]

/-- The vertices of `t.σ` that a last factor of `prod h s₁ s₂` takes are those of the factor of
`s₂`, carried into `t.σ` along `h.embRight`. -/
lemma factorEmb_prod_of_ge (i : Fin (prod h s₁ s₂).m) (hi : s₁.m ≤ (i : ℕ)) (x : ℕ)
    (hx : x < ((prod h s₁ s₂).a i.succ : ℕ) - (prod h s₁ s₂).a i.castSucc + 1)
    (hx' : x < (s₂.a (⟨i - s₁.m, by have := i.isLt; simp at this; omega⟩ : Fin s₂.m).succ : ℕ) -
      s₂.a (⟨i - s₁.m, by have := i.isLt; simp at this; omega⟩ : Fin s₂.m).castSucc + 1) :
    (prod h s₁ s₂).factorEmb i ⟨x, hx⟩ =
      h.embRight (s₂.factorEmb ⟨i - s₁.m, by have := i.isLt; simp at this; omega⟩ ⟨x, hx'⟩) := by
  have := i.isLt; simp only [m_prod] at this
  have h₁ : s₁.m ≤ (i.castSucc : ℕ) := by simp; omega
  have e₁ := val_a_prod_of_ge h s₁ s₂ h₁
  have i₁ : (⟨i.castSucc - s₁.m, by simp; omega⟩ : Fin (s₂.m + 1)) =
      (⟨i - s₁.m, by omega⟩ : Fin s₂.m).castSucc := Fin.ext (by simp)
  rw [i₁] at e₁
  refine Fin.ext ?_
  rw [factorEmb_apply]
  refine (val_j_prod_of_ge h s₁ s₂ (by simp only [e₁]; omega)).trans ?_
  rw [Triple.IsProd.val_embRight, factorEmb_apply]
  congr 3
  ext; simp [e₁]; omega

/-- The first factors of `prod h s₁ s₂` are those of `s₁`. -/
lemma factor_prod_of_lt (i : Fin (prod h s₁ s₂).m) (hi : (i : ℕ) < s₁.m) :
    (prod h s₁ s₂).factor i = s₁.factor ⟨i, hi⟩ := by
  have h₁ : (i.castSucc : ℕ) ≤ s₁.m := by simp; omega
  have h₂ : (i.succ : ℕ) ≤ s₁.m := by simp; omega
  have e₁ := val_a_prod_of_le h s₁ s₂ h₁
  have e₂ := val_a_prod_of_le h s₁ s₂ h₂
  have hn : ((prod h s₁ s₂).factor i).n = (s₁.factor ⟨i, hi⟩).n := by
    rw [n_factor, n_factor, e₁, e₂]; rfl
  refine (prod h s₁ s₂).factor_eq_of_σ_heq_face i hn (s₁.n_factor _)
    ((s₁.factorEmb _).trans h.embLeft)
    (heq_of_eq (by rw [σ_factor, ← h.face_embLeft, face_face])) (fun x hx ↦ ?_)
    ((p_prod_heq_of_le h s₁ s₂ h₁).trans
      ((congr_arg_heq s₁.p (Fin.ext (by simp))).trans (s₁.p_factor_heq _).symm))
    ((p_prod_heq_of_le h s₁ s₂ h₂).trans
      ((congr_arg_heq s₁.p (Fin.ext (by simp))).trans (s₁.q_factor_heq _).symm))
  rw [RelEmbedding.coe_trans, Function.comp_apply]
  exact factorEmb_prod_of_lt h s₁ s₂ i hi x _ _

/-- The last factors of `prod h s₁ s₂` are those of `s₂`. -/
lemma factor_prod_of_ge (i : Fin (prod h s₁ s₂).m) (hi : s₁.m ≤ (i : ℕ)) :
    (prod h s₁ s₂).factor i = s₂.factor ⟨i - s₁.m, by have := i.isLt; simp at this; omega⟩ := by
  have := i.isLt; simp only [m_prod] at this
  have h₁ : s₁.m ≤ (i.castSucc : ℕ) := by simp; omega
  have h₂ : s₁.m ≤ (i.succ : ℕ) := by simp; omega
  have e₁ := val_a_prod_of_ge h s₁ s₂ h₁
  have e₂ := val_a_prod_of_ge h s₁ s₂ h₂
  have i₁ : (⟨i.castSucc - s₁.m, by simp; omega⟩ : Fin (s₂.m + 1)) =
      (⟨i - s₁.m, by omega⟩ : Fin s₂.m).castSucc := Fin.ext (by simp)
  have i₂ : (⟨i.succ - s₁.m, by simp; omega⟩ : Fin (s₂.m + 1)) =
      (⟨i - s₁.m, by omega⟩ : Fin s₂.m).succ := Fin.ext (by simp; omega)
  rw [i₁] at e₁; rw [i₂] at e₂
  have hn : ((prod h s₁ s₂).factor i).n = (s₂.factor ⟨i - s₁.m, by omega⟩).n := by
    rw [n_factor, n_factor, e₁, e₂]; omega
  refine (prod h s₁ s₂).factor_eq_of_σ_heq_face i hn (s₂.n_factor _)
    ((s₂.factorEmb _).trans h.embRight)
    (heq_of_eq (by rw [σ_factor, ← h.face_embRight, face_face])) (fun x hx ↦ ?_)
    ((p_prod_heq_of_ge h s₁ s₂ h₁).trans (by rw [i₁]; exact (s₂.p_factor_heq _).symm))
    ((p_prod_heq_of_ge h s₁ s₂ h₂).trans (by rw [i₂]; exact (s₂.q_factor_heq _).symm))
  rw [RelEmbedding.coe_trans, Function.comp_apply]
  exact factorEmb_prod_of_ge h s₁ s₂ i hi x _ _

/-- The factors of `prod h s₁ s₂` are those of `s₁` followed by those of `s₂`. -/
@[simp]
lemma factors_prod : (prod h s₁ s₂).factors = s₁.factors ++ s₂.factors := by
  rw [factors_def, factors_def, factors_def]
  refine (List.ofFn_add (f := ((prod h s₁ s₂).factor : Fin (s₁.m + s₂.m) → Triple P))).trans ?_
  congr 1 <;> congr 1 <;> funext i
  · exact (factor_prod_of_lt h s₁ s₂ _ (by simp)).trans (congrArg s₁.factor (Fin.ext (by simp)))
  · exact (factor_prod_of_ge h s₁ s₂ _ (by simp)).trans (congrArg s₂.factor (Fin.ext (by simp)))

/-- The vertices of `prod h s₁ s₂` are those of `s₁` and those of `s₂`, carried into `t.σ`. -/
@[simp]
lemma vertices_prod : (prod h s₁ s₂).vertices =
    h.embLeft '' s₁.vertices ∪ h.embRight '' s₂.vertices := by
  rw [vertices_def, vertices_def, vertices_def, ← Set.range_comp, ← Set.range_comp]
  refine
    (Fin.range_eq_range_castLEOrderEmb_union_range_intervalOrderEmb (prod h s₁ s₂).j).trans ?_
  congr 1 <;> congr 1 <;> funext x <;> refine Fin.ext ?_
  · exact (val_j_prod_of_le h s₁ s₂ (by simp; omega)).trans (by simp)
  · exact (val_j_prod_of_ge h s₁ s₂ (by simp)).trans (by simp)

/-- The cut vertices of `prod h s₁ s₂` up to the cut `t₁.n` are those of `s₁`. -/
lemma j_a_prod_of_le {i : Fin ((prod h s₁ s₂).m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    (prod h s₁ s₂).j ((prod h s₁ s₂).a i) = h.embLeft (s₁.j (s₁.a ⟨i, by omega⟩)) := by
  have := (s₁.a ⟨i, by omega⟩).isLt
  refine Fin.ext ((val_j_prod_of_le h s₁ s₂ (by rw [val_a_prod_of_le h s₁ s₂ hi]; omega)).trans ?_)
  rw [Triple.IsProd.val_embLeft]
  congr 2; ext; exact val_a_prod_of_le h s₁ s₂ hi

/-- The cut vertices of `prod h s₁ s₂` from the cut `t₁.n` on are those of `s₂`. -/
lemma j_a_prod_of_ge {i : Fin ((prod h s₁ s₂).m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    (prod h s₁ s₂).j ((prod h s₁ s₂).a i) =
      h.embRight (s₂.j (s₂.a ⟨i - s₁.m, by have := i.isLt; have := m_prod h s₁ s₂; omega⟩)) := by
  refine Fin.ext ((val_j_prod_of_ge h s₁ s₂
    ((Nat.le_add_right _ _).trans_eq (val_a_prod_of_ge h s₁ s₂ hi).symm)).trans ?_)
  rw [Triple.IsProd.val_embRight]
  congr 3; ext; simp [val_a_prod_of_ge h s₁ s₂ hi]

/-- The cut pairs of `prod h s₁ s₂` up to the cut `t₁.n` are those of `s₁`, carried into
`t.σ` along `h.embLeft`. -/
lemma cut_prod_of_le {i : Fin ((prod h s₁ s₂).m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    (prod h s₁ s₂).cut i =
      Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) (s₁.cut ⟨i, by omega⟩) := by
  rw [cut_def, cut_def]
  exact Sigma.ext (j_a_prod_of_le h s₁ s₂ hi)
    ((p_prod_heq_of_le h s₁ s₂ hi).trans (Generators.cast_heq (h.vertex_left _) _).symm)

/-- The cut pairs of `prod h s₁ s₂` from the cut `t₁.n` on are those of `s₂`, carried into
`t.σ` along `h.embRight`. -/
lemma cut_prod_of_ge {i : Fin ((prod h s₁ s₂).m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    (prod h s₁ s₂).cut i =
      Sigma.map h.embRight (fun v ↦ P.cast (h.vertex_right v))
        (s₂.cut ⟨i - s₁.m, by have := i.isLt; have := m_prod h s₁ s₂; omega⟩) := by
  rw [cut_def, cut_def]
  exact Sigma.ext (j_a_prod_of_ge h s₁ s₂ hi)
    ((p_prod_heq_of_ge h s₁ s₂ hi).trans (Generators.cast_heq (h.vertex_right _) _).symm)

/-- The cut pairs of `prod h s₁ s₂`, each a cut vertex with its generator, are those of `s₁` and
those of `s₂`, carried into `t.σ`; the last pair of `s₁` and the first of `s₂` both become the
vertex `t₁.n` with the generator of the cut. -/
@[simp]
lemma cuts_prod :
    (prod h s₁ s₂).cuts =
      Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) '' s₁.cuts ∪
        Sigma.map h.embRight (fun v ↦ P.cast (h.vertex_right v)) '' s₂.cuts := by
  rw [cuts_def, cuts_def, cuts_def, ← Set.range_comp, ← Set.range_comp]
  refine
    (Fin.range_eq_range_castLEOrderEmb_union_range_intervalOrderEmb (prod h s₁ s₂).cut).trans ?_
  congr 1 <;> congr 1 <;> funext x
  · exact (cut_prod_of_le h s₁ s₂ (by simp; omega)).trans (congrArg _ (congrArg s₁.cut (by simp)))
  · exact (cut_prod_of_ge h s₁ s₂ (by simp)).trans (congrArg _ (congrArg s₂.cut (by simp)))

end prod

end Stratum

end SymplecticGeometry

end
