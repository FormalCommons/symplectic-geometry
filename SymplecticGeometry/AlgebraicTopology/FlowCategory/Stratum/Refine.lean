/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Support
import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Face

/-!
# Refining a stratum at one of its factors

A stratum `s` of a triple `t` breaks `t` into its factors `s.factor i` [Pardon2016, §7.1]. A
stratum `s'` of one factor `s.factor i` breaks that factor further; this file shows that
putting the factors of `s'` in place of `s.factor i` gives the factors of a stratum of `t` below
`s`, and that this stratum is a stratum of a flow module when `s` and `s'` are.

## Main definitions and results

* `Stratum.IsFaceComposite f`: the map `f` from the strata of one triple to those of another is
  a composite of face maps `Stratum.face`; it is monotone (`Stratum.IsFaceComposite.monotone`)
  and keeps factors (`Stratum.IsFaceComposite.factors_apply`).
* `Stratum.singleFactorEmbedding e`: for a stratum `s` of `t` with the single factor `u`
  (`e : s.factors = [u]`), an order embedding of the strata of `u` into those of `t` that is a
  composite of face maps, sends the top stratum of `u` to `s` and has every stratum below `s` in
  its range (`Stratum.exists_isFaceComposite_of_factors_eq_singleton`); it sends a stratum to a
  stratum of a flow module `W` exactly when the stratum is one
  (`FlowModule.singleFactorEmbedding_mem_strata_iff`).
* `Stratum.exists_le_factors_eq_of_m_eq_one`: below a stratum with a single factor lies, for
  each stratum of that factor, a stratum of `t` with the same factors.
* `Stratum.exists_le_factors_eq`: for a stratum `s` of `t`, an index `i` and a stratum `s'` of
  `s.factor i`, there is a stratum of `t` below `s` whose factors are those of `s` with the
  factors of `s'` in place of the factor `i`.
* `FlowModule.exists_le_factors_eq_mem_strata`: if `s` and `s'` are strata of a flow module
  `W`, that stratum is a stratum of `W`.
* `Stratum.exists_le_prod_top_or_le_face_top`: a stratum other than the top one lies below the
  product of the top strata of the sources of a product map, or below the face of the top
  stratum of the source of a face map.

## Implementation notes

A stratum with a single factor is reached from the top stratum of `t` by removing the vertices
that it misses, one at a time, by `Stratum.face` (`Stratum.exists_face_eq_iff`). Composing these
face maps gives the embedding `Stratum.singleFactorEmbedding`, and
`Stratum.exists_le_factors_eq_of_m_eq_one` takes the image of a stratum under it. The general
case splits off the first factor with `Stratum.exists_prod_eq_of_lt` and argues by
induction on the number of factors.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

universe v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}

namespace Stratum

variable {t : Triple P}

/-- A map from the strata of `u` to those of `t` is a composite of face maps if it is the
identity of the strata of `u`, or a composite of face maps into the strata of `t'` followed by
`Stratum.face h` for a face map `h : t.IsFace k t'`. -/
inductive IsFaceComposite {u : Triple P} : {t : Triple P} → (Stratum u → Stratum t) → Prop
  | id : IsFaceComposite id
  | face_comp {t t' : Triple P} {k : ℕ} {f : Stratum u → Stratum t'} (hf : IsFaceComposite f)
      (h : t.IsFace k t') : IsFaceComposite (face h ∘ f)

/-- A composite of face maps keeps the factors of each stratum. -/
theorem IsFaceComposite.factors_apply {u : Triple P} {f : Stratum u → Stratum t}
    (hf : IsFaceComposite f) (r : Stratum u) : (f r).factors = r.factors := by
  induction hf with
  | id => rfl
  | face_comp _ h ih => exact (factors_face h _).trans ih

/-- A composite of face maps is monotone. -/
theorem IsFaceComposite.monotone {u : Triple P} {f : Stratum u → Stratum t}
    (hf : IsFaceComposite f) : Monotone f := by
  induction hf with
  | id => exact monotone_id
  | face_comp _ h ih => exact (face_mono h).comp ih

/-- For a stratum `s` of `t` with the single factor `u`, a composite of face maps, one for each
vertex that `s` misses, embeds the strata of `u` into those of `t`, sends the top stratum of `u`
to `s`, and has every stratum below `s` in its range. -/
theorem exists_isFaceComposite_of_factors_eq_singleton {s : Stratum t} {u : Triple P}
    (e : s.factors = [u]) :
    ∃ g : Stratum u ↪o Stratum t, IsFaceComposite g ∧ g (top u) = s ∧
      ∀ r ≤ s, ∃ r', g r' = r := by
  generalize hd : t.n - s.ℓ = d
  induction d using Nat.strong_induction_on generalizing t with
  | _ d ih =>
  have hm : s.m = 1 := by rw [← length_factors, e, List.length_singleton]
  rcases Nat.lt_or_ge s.ℓ t.n with hℓ | hℓ
  · obtain ⟨v, hv⟩ := s.exists_notMem_vertices_of_ℓ_lt hℓ
    have h₀ : 0 < (v : ℕ) := Fin.pos_iff_ne_zero.2 (s.ne_zero_of_notMem_vertices hv)
    have h₁ : (v : ℕ) < t.n := Fin.val_lt_last (s.ne_last_of_notMem_vertices hv)
    have hf := Triple.isFace_face t v h₀ h₁
    obtain ⟨s₀, rfl⟩ := (exists_face_eq_iff hf s).2 fun x hx ↦
      hv ((mem_vertices _).2 ⟨x, Fin.ext hx⟩)
    rw [factors_face] at e
    rw [ℓ_face] at hd hℓ
    obtain ⟨g, hg, hgtop, hgr⟩ := ih (t.n - 1 - s₀.ℓ) (by omega) e rfl
    refine ⟨g.trans (OrderEmbedding.ofMapLEIff (face hf) fun _ _ ↦ face_le_face_iff hf),
      by rw [RelEmbedding.coe_trans, OrderEmbedding.coe_ofMapLEIff]; exact hg.face_comp hf,
      by rw [RelEmbedding.trans_apply, hgtop, OrderEmbedding.coe_ofMapLEIff], fun r hr ↦ ?_⟩
    obtain ⟨r₀, rfl⟩ := (exists_face_eq_iff hf r).2 fun x hx ↦
      notMem_vertices_face hf s₀ (vertices_subset_of_le hr ((mem_vertices _).2 ⟨x, Fin.ext hx⟩))
    obtain ⟨r', hr'⟩ := hgr r₀ ((face_le_face_iff hf).1 hr)
    exact ⟨r', by rw [RelEmbedding.trans_apply, hr', OrderEmbedding.coe_ofMapLEIff]⟩
  · obtain rfl := s.eq_top_of_m_eq_one_of_ℓ_eq hm (le_antisymm s.ℓ_le hℓ)
    rw [factors_top, List.singleton_inj] at e
    subst e
    refine ⟨RelEmbedding.refl _, ?_, RelEmbedding.refl_apply _ _,
      fun r _ ↦ ⟨r, RelEmbedding.refl_apply _ _⟩⟩
    rw [show ⇑(RelEmbedding.refl (· ≤ ·) : Stratum t ↪o Stratum t) = id from
      funext (RelEmbedding.refl_apply _)]
    exact .id

section singleFactorEmbedding

variable {s : Stratum t} {u : Triple P} (e : s.factors = [u])

/-- For a stratum `s` of `t` with the single factor `u`, an order embedding of the strata of `u`
into those of `t` that is a composite of face maps, sends the top stratum of `u` to `s` and has
every stratum below `s` in its range, as `Stratum.exists_isFaceComposite_of_factors_eq_singleton`
gives. -/
noncomputable def singleFactorEmbedding : Stratum u ↪o Stratum t :=
  (exists_isFaceComposite_of_factors_eq_singleton e).choose

/-- The embedding `Stratum.singleFactorEmbedding` is a composite of face maps. -/
theorem isFaceComposite_singleFactorEmbedding : IsFaceComposite (singleFactorEmbedding e) :=
  (exists_isFaceComposite_of_factors_eq_singleton e).choose_spec.1

/-- The embedding `Stratum.singleFactorEmbedding` keeps the factors of each stratum. -/
@[simp]
theorem factors_singleFactorEmbedding (r : Stratum u) :
    (singleFactorEmbedding e r).factors = r.factors :=
  (isFaceComposite_singleFactorEmbedding e).factors_apply r

/-- The embedding `Stratum.singleFactorEmbedding` sends the top stratum of `u` to `s`. -/
@[simp]
theorem singleFactorEmbedding_top : singleFactorEmbedding e (top u) = s :=
  (exists_isFaceComposite_of_factors_eq_singleton e).choose_spec.2.1

/-- The embedding `Stratum.singleFactorEmbedding` takes its values below `s`. -/
theorem singleFactorEmbedding_le (r : Stratum u) : singleFactorEmbedding e r ≤ s :=
  ((singleFactorEmbedding e).le_iff_le.2 r.le_top).trans_eq (singleFactorEmbedding_top e)

/-- Every stratum of `t` below `s` is in the range of `Stratum.singleFactorEmbedding`. -/
theorem exists_singleFactorEmbedding_eq {r : Stratum t} (hr : r ≤ s) :
    ∃ r', singleFactorEmbedding e r' = r :=
  (exists_isFaceComposite_of_factors_eq_singleton e).choose_spec.2.2 r hr

end singleFactorEmbedding

/-- Below a stratum `s` of `t` with a single factor lies, for each stratum `s'` of that factor, a
stratum of `t` with the same factors as `s'`. The factor is given as `u'` with an equation, so
that the statement can be used where it is only equal to `s.factor i`. -/
theorem exists_le_factors_eq_of_m_eq_one (s : Stratum t) (hm : s.m = 1) (i : Fin s.m)
    {u' : Triple P} (e : s.factor i = u') (s' : Stratum u') :
    ∃ r ≤ s, r.factors = s'.factors := by
  have hs : s.factors = [u'] := by
    refine List.ext_getElem (by simp [hm]) fun n h₁ h₂ ↦ ?_
    rw [List.length_singleton] at h₂
    rw [getElem_factors, ← e, List.getElem_singleton]
    congr
    have := i.isLt
    omega
  exact ⟨singleFactorEmbedding hs s', singleFactorEmbedding_le hs s',
    factors_singleFactorEmbedding hs s'⟩

/-- `Stratum.exists_le_factors_eq` with the factor given as `u'` with an equation, so that the
induction on the number of factors can change the stratum. -/
private theorem exists_le_factors_eq_aux (s : Stratum t) (i : Fin s.m) {u' : Triple P}
    (e : s.factor i = u') (s' : Stratum u') :
    ∃ r ≤ s, r.factors = s.factors.take i ++ s'.factors ++ s.factors.drop (i + 1) := by
  obtain ⟨M, hM⟩ : ∃ M, s.m = M := ⟨_, rfl⟩
  induction M using Nat.strong_induction_on generalizing t with
  | _ M ih =>
  rcases Nat.lt_or_ge 1 M with hm | hm
  · obtain ⟨t₁, t₂, h, s₁, s₂, hm₁, rfl⟩ :=
      s.exists_prod_eq_of_lt ⟨1, by omega⟩ Nat.one_pos (hM ▸ hm)
    dsimp only at hm₁
    have hl₁ : s₁.factors.length = 1 := by simp [hm₁]
    rw [factors_prod, List.take_append, List.drop_append, hl₁]
    rcases Nat.lt_or_ge (i : ℕ) s₁.m with hi | hi
    · rw [factor_prod_of_lt h s₁ s₂ i hi] at e
      obtain ⟨r, hr, hr'⟩ := s₁.exists_le_factors_eq_of_m_eq_one hm₁ _ e s'
      refine ⟨prod h r s₂, prod_le_prod h hr le_rfl, ?_⟩
      have hi0 : (i : ℕ) = 0 := by omega
      simp [factors_prod, hr', hi0, ← List.length_eq_zero_iff, hl₁]
    · rw [factor_prod_of_ge h s₁ s₂ i hi] at e
      obtain ⟨r, hr, hr'⟩ := ih s₂.m (by simp at hM; omega) s₂ _ e rfl
      refine ⟨prod h s₁ r, prod_le_prod h le_rfl hr, ?_⟩
      rw [factors_prod, hr', List.take_of_length_le (l := s₁.factors) (by rw [hl₁]; omega),
        List.drop_eq_nil_of_le (as := s₁.factors) (by rw [hl₁]; omega)]
      simp only [List.nil_append, List.append_assoc]
      rw [hm₁, show (i : ℕ) - 1 + 1 = i + 1 - 1 by omega]
  · have hm₁ : s.m = 1 := by have := s.one_le_m; omega
    obtain ⟨r, hr, hr'⟩ := s.exists_le_factors_eq_of_m_eq_one hm₁ i e s'
    refine ⟨r, hr, ?_⟩
    have hi : (i : ℕ) = 0 := by have := i.isLt; omega
    rw [hr', hi, List.take_zero, List.drop_eq_nil_of_le (by simp [hm₁])]
    simp

/-- Refining a stratum `s` of `t` at its factor `i` by a stratum `s'` of that factor: there is a
stratum of `t` below `s` whose factors are those of `s` before the factor `i`, then those of
`s'`, then those of `s` after the factor `i`. -/
theorem exists_le_factors_eq (s : Stratum t) (i : Fin s.m) (s' : Stratum (s.factor i)) :
    ∃ r ≤ s, r.factors = s.factors.take i ++ s'.factors ++ s.factors.drop (i + 1) :=
  s.exists_le_factors_eq_aux i rfl s'

/-- A stratum of `t` other than the top one lies below the product of the top strata of the two
sources of a product map into `t`, or below the face of the top stratum of the source of a face
map into `t`: split off its first factor if it has several, and otherwise remove a vertex that it
misses. -/
theorem exists_le_prod_top_or_le_face_top {s : Stratum t} (hs : s ≠ top t) :
    (∃ (t₁ t₂ : Triple P) (h : t.IsProd t₁ t₂), s ≤ prod h (top t₁) (top t₂)) ∨
      ∃ (t' : Triple P) (k : ℕ) (h : t.IsFace k t'), s ≤ (top t').face h := by
  rcases Nat.lt_or_ge 1 s.m with hm | hm
  · obtain ⟨t₁, t₂, h, s₁, s₂, -, rfl⟩ := s.exists_prod_eq_of_lt ⟨1, by omega⟩ Nat.one_pos hm
    exact Or.inl ⟨t₁, t₂, h, prod_le_prod h (Stratum.le_top s₁) (Stratum.le_top s₂)⟩
  · have hm₁ : s.m = 1 := by have := s.one_le_m; omega
    have hℓ : s.ℓ < t.n :=
      lt_of_le_of_ne s.ℓ_le fun e ↦ hs (s.eq_top_of_m_eq_one_of_ℓ_eq hm₁ e)
    obtain ⟨v, hv⟩ := s.exists_notMem_vertices_of_ℓ_lt hℓ
    have h₀ : 0 < (v : ℕ) := Fin.pos_iff_ne_zero.2 (s.ne_zero_of_notMem_vertices hv)
    have h₁ : (v : ℕ) < t.n := Fin.val_lt_last (s.ne_last_of_notMem_vertices hv)
    have hf := Triple.isFace_face t v h₀ h₁
    obtain ⟨s₀, rfl⟩ := (exists_face_eq_iff hf s).2 fun x hx ↦
      hv ((mem_vertices _).2 ⟨x, Fin.ext hx⟩)
    exact Or.inr ⟨_, _, hf, face_le_face hf (Stratum.le_top s₀)⟩

end Stratum

namespace FlowModule

open CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C] {W : FlowModule P C} {empty : C → Prop}
  {t : Triple P}

/-- For a stratum `s` of `t` with the single factor `u`, the image of a stratum `r` of `u` under
`Stratum.singleFactorEmbedding` is a stratum of `W` exactly when `r` is: the embedding keeps
factors. -/
@[simp]
theorem singleFactorEmbedding_mem_strata_iff {s : Stratum t} {u : Triple P}
    (e : s.factors = [u]) {r : Stratum u} :
    Stratum.singleFactorEmbedding e r ∈ W.strata empty t ↔ r ∈ W.strata empty u :=
  mem_strata_iff_of_factors_eq (Stratum.factors_singleFactorEmbedding e r)

/-- Refining a stratum `s` of a flow module `W` at its factor `i` by a stratum `s'` of `W` at
that factor gives a stratum of `W` below `s`, whose factors are those of `s` with the factors of
`s'` in place of the factor `i`. -/
theorem exists_le_factors_eq_mem_strata {s : Stratum t} (hs : s ∈ W.strata empty t) (i : Fin s.m)
    {s' : Stratum (s.factor i)} (hs' : s' ∈ W.strata empty (s.factor i)) :
    ∃ r ≤ s, r.factors = s.factors.take i ++ s'.factors ++ s.factors.drop (i + 1) ∧
      r ∈ W.strata empty t := by
  obtain ⟨r, hr, hr'⟩ := s.exists_le_factors_eq i s'
  refine ⟨r, hr, hr', mem_strata_iff.2 fun u hu ↦ ?_⟩
  rw [hr', List.mem_append, List.mem_append] at hu
  rcases hu with (hu | hu) | hu
  · exact mem_strata_iff.1 hs u (List.mem_of_mem_take hu)
  · exact mem_strata_iff.1 hs' u hu
  · exact mem_strata_iff.1 hs u (List.mem_of_mem_drop hu)

end FlowModule

end SymplecticGeometry

end
