/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Support
import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Refine
import SymplecticGeometry.Order.WellFoundedSet

/-!
# Boundary strata of a flow module, and the order of factors

For a flow module `W`, a predicate `empty` on the objects of its category and a triple `t`, the
boundary strata of `W` at `t` are the strata of `W` at `t` other than the top stratum; the
boundary colimit of `W` at `t` is taken over them [Pardon2016, §7.4]. A triple `t'` precedes `t`
in the order of factors of `W` when it is a factor of a boundary stratum of `W` at `t`. The
cofibrant replacement of a flow module is built by well-founded recursion along this order
[Pardon2016, §7.4].

## Main definitions and results

* `FlowModule.boundaryStrata W empty t`: the strata of `W` at `t` other than the top stratum;
  `FlowModule.boundaryStrata_eq_empty_of_notMem`: there are none at a triple outside the support.
* `FlowModule.prod_top_mem_boundaryStrata`, `FlowModule.face_top_mem_boundaryStrata`: the
  product of the top strata of the two sides of a product map, and the face of the top stratum
  along a face map, are boundary strata when their factors lie in the support; more generally,
  `FlowModule.prod_mem_boundaryStrata` and `FlowModule.face_mem_boundaryStrata`: the product of
  any strata of `W` along a product map, and the face of any stratum of `W` along a face map, are
  boundary strata.
* `FlowModule.mem_boundaryStrata_of_le`: a stratum of `W` below a boundary stratum is one.
* `FlowModule.boundaryStrata_subset_of_support_subset`: a flow module with a smaller support has
  fewer boundary strata.
* `FlowModule.factorLT W empty t' t`: `t'` is a factor of a boundary stratum of `W` at `t`.
  `FlowModule.factorLT_of_mem_factors` and `FlowModule.factorLT_factor` give it for the factors
  of a boundary stratum, and `FlowModule.factorLT_of_isProd_left`,
  `FlowModule.factorLT_of_isProd_right` and `FlowModule.factorLT_of_isFace` for the sources of a
  product or face map into `t` that lie in the support.
  `FlowModule.mem_support_of_factorLT`: a triple that precedes another lies in the support.
  `FlowModule.factorLT_of_support_subset`: the order grows with the support.
* `FlowModule.factorLT_trans`: the order is transitive, by refining a boundary stratum at one of
  its factors (`FlowModule.exists_le_factors_eq_mem_strata`).
* `FlowModule.factorLT_irrefl`: it is irreflexive, since a factor of a stratum other than the top
  one is smaller in the lexicographic order of dimension and `a q - a p`
  (`FlowModule.toLex_lt_of_factorLT`); so it is a strict order.
* `FlowModule.factorIio W empty t`: the triples below `t` in this order, with
  `FlowModule.mem_factorIio`; they lie in the support (`FlowModule.factorIio_subset_support`,
  `FlowModule.insert_factorIio_subset_support`), and by transitivity the triples at or below a
  triple at or below `t` are at or below `t` (`FlowModule.insert_factorIio_subset_factorIio`,
  `FlowModule.insert_factorIio_subset`).
* `FlowModule.wellFounded_factorLT`: when `W` has finitely many strata at every triple, the order
  is well-founded, as every triple then has finitely many predecessors
  (`FlowModule.finite_setOf_factorLT`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory

universe v u

namespace SymplecticGeometry

namespace FlowModule

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] (W : FlowModule P C) (empty : C → Prop) (t : Triple P)

/-! ### Boundary strata -/

/-- The boundary strata of a flow module `W` at a triple `t`: the strata of `W` at `t`, those
whose factors lie in the support of `W`, other than the top stratum of `t`. -/
def boundaryStrata : Set (Stratum t) :=
  {s | s ∈ W.strata empty t ∧ s ≠ Stratum.top t}

variable {W empty t} in
/-- A stratum is a boundary stratum of `W` when it is a stratum of `W` other than the top one. -/
lemma mem_boundaryStrata_iff {s : Stratum t} :
    s ∈ W.boundaryStrata empty t ↔ s ∈ W.strata empty t ∧ s ≠ Stratum.top t := Iff.rfl

variable {W empty t} in
/-- A stratum of `W` below a boundary stratum of `W` is a boundary stratum of `W`. -/
lemma mem_boundaryStrata_of_le {s s' : Stratum t} (hs : s ∈ W.strata empty t) (hle : s ≤ s')
    (hs' : s' ∈ W.boundaryStrata empty t) : s ∈ W.boundaryStrata empty t :=
  mem_boundaryStrata_iff.2 ⟨hs, ne_top_of_le_ne_top (mem_boundaryStrata_iff.1 hs').2 hle⟩

variable {W empty t} in
/-- A flow module has no boundary strata at a triple outside its support. -/
theorem boundaryStrata_eq_empty_of_notMem (ht : t ∉ W.support empty) :
    W.boundaryStrata empty t = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hs ↦ by
    simpa [strata_eq_empty_iff.2 ht] using (mem_boundaryStrata_iff.1 hs).1

variable {W empty t} {t₁ t₂ : Triple P} in
/-- For a product map `h : t.IsProd t₁ t₂`, the product of a stratum of `W` at `t₁` and a stratum
of `W` at `t₂` is a boundary stratum of `W` at `t`. -/
theorem prod_mem_boundaryStrata (h : t.IsProd t₁ t₂) {s₁ : Stratum t₁} {s₂ : Stratum t₂}
    (hs₁ : s₁ ∈ W.strata empty t₁) (hs₂ : s₂ ∈ W.strata empty t₂) :
    Stratum.prod h s₁ s₂ ∈ W.boundaryStrata empty t := by
  refine ⟨W.prod_mem_strata h hs₁ hs₂, fun e ↦ ?_⟩
  have := congrArg Stratum.codim e
  simp [Stratum.codim_prod] at this

variable {W empty t} {t₁ t₂ : Triple P} in
/-- For a product map `h : t.IsProd t₁ t₂` with `t₁` and `t₂` in the support of `W`, the
product of the top strata of `t₁` and `t₂` is a boundary stratum of `W` at `t`. -/
theorem prod_top_mem_boundaryStrata (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ W.support empty)
    (h₂ : t₂ ∈ W.support empty) :
    Stratum.prod h (Stratum.top t₁) (Stratum.top t₂) ∈ W.boundaryStrata empty t :=
  prod_mem_boundaryStrata h (top_mem_strata_iff.2 h₁) (top_mem_strata_iff.2 h₂)

variable {W empty t} {t' : Triple P} {k : ℕ} in
/-- For a face map `h : t.IsFace k t'`, the face of a stratum of `W` at `t'` is a boundary
stratum of `W` at `t`. -/
theorem face_mem_boundaryStrata (h : t.IsFace k t') {s : Stratum t'}
    (hs : s ∈ W.strata empty t') : s.face h ∈ W.boundaryStrata empty t := by
  refine ⟨W.face_mem_strata h hs, fun e ↦ ?_⟩
  have := congrArg Stratum.codim e
  simp at this

variable {W empty t} {t' : Triple P} {k : ℕ} in
/-- For a face map `h : t.IsFace k t'` with `t'` in the support of `W`, the face of the top
stratum of `t'` is a boundary stratum of `W` at `t`. -/
theorem face_top_mem_boundaryStrata (h : t.IsFace k t') (h' : t' ∈ W.support empty) :
    (Stratum.top t').face h ∈ W.boundaryStrata empty t :=
  face_mem_boundaryStrata h (top_mem_strata_iff.2 h')

variable {W empty t} {W' : FlowModule P C} in
/-- A flow module whose support lies in the support of another has fewer boundary strata. -/
theorem boundaryStrata_subset_of_support_subset (h : W.support empty ⊆ W'.support empty) :
    W.boundaryStrata empty t ⊆ W'.boundaryStrata empty t :=
  fun _ hs ↦ ⟨strata_subset_of_support_subset h hs.1, hs.2⟩

/-! ### The order of factors -/

section FactorLT

variable {W empty t} {t' t'' : Triple P}

variable (W empty) in
/-- The order on triples by factors of boundary strata: `t'` precedes `t` when `t'` is a factor
of a boundary stratum of `W` at `t`, a stratum of `W` at `t` other than the top stratum. These
are the triples whose objects make up the boundary colimit of `W` at `t` [Pardon2016, §7.4]. -/
def factorLT (t' t : Triple P) : Prop :=
  ∃ s ∈ W.boundaryStrata empty t, t' ∈ s.factors

variable (W empty) in
lemma factorLT_def (t' t : Triple P) :
    W.factorLT empty t' t ↔ ∃ s ∈ W.boundaryStrata empty t, t' ∈ s.factors := Iff.rfl

/-- Every factor of a boundary stratum of `W` at `t` precedes `t`. -/
lemma factorLT_of_mem_factors {s : Stratum t} (hs : s ∈ W.boundaryStrata empty t)
    (ht' : t' ∈ s.factors) : W.factorLT empty t' t :=
  ⟨s, hs, ht'⟩

/-- A triple that precedes `t` in the order of factors of a flow module precedes it in the order
of factors of every flow module with a larger support. -/
lemma factorLT_of_support_subset {W' : FlowModule P C} (h : W.support empty ⊆ W'.support empty)
    (h' : W.factorLT empty t' t) : W'.factorLT empty t' t :=
  let ⟨_, hs, ht'⟩ := h'
  ⟨_, boundaryStrata_subset_of_support_subset h hs, ht'⟩

/-- The `i`-th factor of a boundary stratum of `W` at `t` precedes `t`. -/
lemma factorLT_factor {s : Stratum t} (hs : s ∈ W.boundaryStrata empty t) (i : Fin s.m) :
    W.factorLT empty (s.factor i) t :=
  factorLT_of_mem_factors hs (s.mem_factors.2 ⟨i, rfl⟩)

/-- A triple that precedes another lies in the support of `W`: it is a factor of a stratum of
`W`. -/
lemma mem_support_of_factorLT (h : W.factorLT empty t' t) : t' ∈ W.support empty := by
  obtain ⟨s, hs, ht'⟩ := h
  exact mem_strata_iff.1 (mem_boundaryStrata_iff.1 hs).1 t' ht'

/-- The first source of a product map into `t`, with both sources in the support of `W`, precedes
`t`: it is a factor of the boundary stratum `prod_top_mem_boundaryStrata`. -/
lemma factorLT_of_isProd_left {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂)
    (h₁ : t₁ ∈ W.support empty) (h₂ : t₂ ∈ W.support empty) : W.factorLT empty t₁ t :=
  factorLT_of_mem_factors (prod_top_mem_boundaryStrata h h₁ h₂)
    (by simp [Stratum.factors_prod, Stratum.factors_top])

/-- The second source of a product map into `t`, with both sources in the support of `W`,
precedes `t`: it is a factor of the boundary stratum `prod_top_mem_boundaryStrata`. -/
lemma factorLT_of_isProd_right {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂)
    (h₁ : t₁ ∈ W.support empty) (h₂ : t₂ ∈ W.support empty) : W.factorLT empty t₂ t :=
  factorLT_of_mem_factors (prod_top_mem_boundaryStrata h h₁ h₂)
    (by simp [Stratum.factors_prod, Stratum.factors_top])

/-- The source of a face map into `t`, in the support of `W`, precedes `t`: it is the factor of
the boundary stratum `face_top_mem_boundaryStrata`. -/
lemma factorLT_of_isFace {t' : Triple P} {k : ℕ} (h : t.IsFace k t')
    (h' : t' ∈ W.support empty) : W.factorLT empty t' t :=
  factorLT_of_mem_factors (face_top_mem_boundaryStrata h h')
    (by simp [Stratum.factors_face, Stratum.factors_top])

/-- The relation `FlowModule.factorLT W empty` is transitive: refining a boundary stratum of `t`
at a factor `t'` by a boundary stratum of `t'` gives a boundary stratum of `t` that has the
factors of both. -/
lemma factorLT_trans (h₁ : W.factorLT empty t'' t') (h₂ : W.factorLT empty t' t) :
    W.factorLT empty t'' t := by
  obtain ⟨s', hs', ht''⟩ := h₁
  obtain ⟨s, hs, ht'⟩ := h₂
  obtain ⟨i, rfl⟩ := s.mem_factors.1 ht'
  obtain ⟨r, hr, hr', hrW⟩ := exists_le_factors_eq_mem_strata hs.1 i hs'.1
  exact ⟨r, mem_boundaryStrata_of_le hrW hr hs, by simp [hr', ht'']⟩

/-- A triple that precedes `t` is smaller in the lexicographic order on the dimension of the
simplex and then the difference `a q - a p` of the actions. -/
lemma toLex_lt_of_factorLT (h : W.factorLT empty t' t) :
    toLex (t'.n, P.a t'.q - P.a t'.p) < toLex (t.n, P.a t.q - P.a t.p) := by
  obtain ⟨s, hs, ht'⟩ := h
  obtain ⟨i, rfl⟩ := s.mem_factors.1 ht'
  exact s.toLex_factor_lt hs.2 i

variable (W empty t) in
/-- No triple precedes itself in the order of factors. -/
lemma factorLT_irrefl : ¬W.factorLT empty t t :=
  fun h ↦ lt_irrefl _ (toLex_lt_of_factorLT h)

instance : IsStrictOrder (Triple P) (W.factorLT empty) where
  irrefl := factorLT_irrefl W empty
  trans _ _ _ := factorLT_trans

variable (W empty) in
/-- The triples below `t` in the order of factors `FlowModule.factorLT W empty`. -/
def factorIio (t : Triple P) : Set (Triple P) :=
  {t' | W.factorLT empty t' t}

@[simp]
theorem mem_factorIio : t' ∈ W.factorIio empty t ↔ W.factorLT empty t' t :=
  Iff.rfl

variable (t) in
/-- The triples below `t` lie in the support of `W`. -/
theorem factorIio_subset_support : W.factorIio empty t ⊆ W.support empty :=
  fun _ h ↦ mem_support_of_factorLT (mem_factorIio.1 h)

/-- A triple of the support and the triples below it lie in the support of `W`. -/
theorem insert_factorIio_subset_support (ht : t ∈ W.support empty) :
    insert t (W.factorIio empty t) ⊆ W.support empty :=
  Set.insert_subset ht (factorIio_subset_support t)

/-- A triple below `t`, and the triples below it, are below `t`. -/
theorem insert_factorIio_subset_factorIio (ht' : t' ∈ W.factorIio empty t) :
    insert t' (W.factorIio empty t') ⊆ W.factorIio empty t :=
  Set.insert_subset ht' fun _ h ↦ mem_factorIio.2 (factorLT_trans (mem_factorIio.1 h) ht')

/-- A triple at or below `t`, and the triples below it, are at or below `t`. -/
theorem insert_factorIio_subset (ht' : t' ∈ insert t (W.factorIio empty t)) :
    insert t' (W.factorIio empty t') ⊆ insert t (W.factorIio empty t) := by
  rcases ht' with rfl | ht'
  · exact subset_rfl
  · exact (insert_factorIio_subset_factorIio ht').trans (Set.subset_insert _ _)

variable (t) in
/-- A triple at which `W` has finitely many strata has finitely many predecessors in the order
of factors, as each stratum has finitely many factors. -/
lemma finite_setOf_factorLT (h : (W.strata empty t).Finite) :
    {t' | W.factorLT empty t' t}.Finite := by
  refine (h.biUnion fun s _ ↦ s.factors.finite_toSet).subset ?_
  rintro t' ⟨s, hs, ht'⟩
  exact Set.mem_biUnion hs.1 ht'

variable (W empty) in
/-- The order of factors of a flow module with finitely many strata at every triple is
well-founded. -/
theorem wellFounded_factorLT (h : ∀ t, (W.strata empty t).Finite) :
    WellFounded (W.factorLT empty) :=
  .of_finite_setOf_rel fun t ↦ finite_setOf_factorLT t (h t)

end FactorLT

end FlowModule

end SymplecticGeometry

end
