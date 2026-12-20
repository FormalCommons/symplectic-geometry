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

* `Stratum.exists_le_factors_eq_of_m_eq_one`: below a stratum with a single factor lies, for
  each stratum of that factor, a stratum of `t` with the same factors.
* `Stratum.exists_le_factors_eq`: for a stratum `s` of `t`, an index `i` and a stratum `s'` of
  `s.factor i`, there is a stratum of `t` below `s` whose factors are those of `s` with the
  factors of `s'` in place of the factor `i`.
* `FlowModule.exists_le_factors_eq_mem_strata`: if `s` and `s'` are strata of a flow module
  `W`, that stratum is a stratum of `W`.

## Implementation notes

A stratum with a single factor is reached from the top stratum of `t` by removing the vertices
that it misses, one at a time, by `Stratum.face` (`Stratum.exists_face_eq_iff`); the general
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

/-- A stratum that does not keep every vertex of `t.σ` misses an interior vertex. -/
private lemma exists_not_mem_vertices (s : Stratum t) (hℓ : s.ℓ < t.n) :
    ∃ v : Fin (t.n + 1), v ∉ s.vertices := by
  by_contra! hv
  have : Function.Surjective s.j := fun v ↦ (mem_vertices s).1 (hv v)
  have := Fintype.card_le_of_surjective _ this
  rw [Fintype.card_fin, Fintype.card_fin] at this
  omega

/-- Below a stratum `s` of `t` with a single factor lies, for each stratum `s'` of that factor, a
stratum of `t` with the same factors as `s'`. The factor is given as `u'` with an equation, so
that the statement can be used where it is only equal to `s.factor i`. -/
theorem exists_le_factors_eq_of_m_eq_one (s : Stratum t) (hm : s.m = 1) (i : Fin s.m)
    {u' : Triple P} (e : s.factor i = u') (s' : Stratum u') :
    ∃ r ≤ s, r.factors = s'.factors := by
  generalize hd : t.n - s.ℓ = d
  induction d using Nat.strong_induction_on generalizing t with
  | _ d ih =>
  rcases Nat.lt_or_ge s.ℓ t.n with hℓ | hℓ
  · obtain ⟨v, hv⟩ := s.exists_not_mem_vertices hℓ
    have h₀ : 0 < (v : ℕ) := Nat.pos_of_ne_zero fun h ↦
      hv (by rw [show v = 0 from Fin.ext h]; exact zero_mem_vertices s)
    have h₁ : (v : ℕ) < t.n := lt_of_le_of_ne (Nat.lt_succ_iff.1 v.isLt) fun h ↦
      hv (by rw [show v = Fin.last t.n from Fin.ext h]; exact last_mem_vertices s)
    have hf := Triple.isFace_face t v h₀ h₁
    obtain ⟨s₀, rfl⟩ := (exists_face_eq_iff hf s).2 fun x hx ↦
      hv ((mem_vertices _).2 ⟨x, Fin.ext hx⟩)
    rw [factor_face] at e
    rw [ℓ_face] at hd hℓ
    obtain ⟨r, hr, hr'⟩ := ih (t.n - 1 - s₀.ℓ) (by omega) s₀ (by simpa using hm) _ e rfl
    exact ⟨r.face hf, face_le_face hf hr, by rw [factors_face, hr']⟩
  · obtain rfl := s.eq_top_of_m_eq_one_of_ℓ_eq hm (le_antisymm s.ℓ_le hℓ)
    rw [factor_top] at e
    subst e
    exact ⟨s', Stratum.le_top s', rfl⟩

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

end Stratum

namespace FlowModule

open CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C] {W : FlowModule P C} {empty : C → Prop}
  {t : Triple P}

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
