/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic

/-!
# Merging two adjacent factors of a stratum

For a stratum `s` of a triple and `0 < i < s.m`, `Stratum.merge s i` is the stratum with the same
vertices whose factors `i - 1` and `i` are merged into one: it drops the cut point `s.a i` and its
generator. This is one of the one-step operations that generate the order on strata of
[Pardon2016, §7.1].

## Main definitions and results

* `Stratum.merge s i h₀ h₁`: the merged stratum, with its cut points and generators along
  `Fin.omitOrderEmb s.m i`.
* `Stratum.codim_merge`: merging lowers the codimension by one; `Stratum.vertices_merge`,
  `Stratum.cuts_merge`, `Stratum.cuts_merge_eq_diff`, `Stratum.insert_cut_cuts_merge` and
  `Stratum.cut_notMem_cuts_merge`: it keeps the vertices and removes exactly the cut pair at `i`.
* `Stratum.merge_prod_top`: merging the two factors of `Stratum.prod h (top t₁) (top t₂)` gives
  the top stratum.
* `Stratum.merge_merge`: two merges, at cut points `i < i'`, commute; `Stratum.merge_face`: a
  merge commutes with a face map.
* `Stratum.factors_merge` (through a given split: `Stratum.factors_merge_of_eq_append`),
  `Stratum.factor_merge_of_lt`, `Stratum.factor_merge_of_le`: the factors
  of the merged stratum are those of `s`, except that the merged factor (of index
  `Stratum.mergeIndex`) replaces the factors `i - 1` and `i`; `Stratum.isProd_factor_merge`: the
  merged factor is the target of a product map from these two factors, which are its sources
  `Triple.prodLeft` and `Triple.prodRight` (`Stratum.factor_eq_prodLeft_factor_merge`,
  `Stratum.factor_eq_prodRight_factor_merge`). `Stratum.exists_isProd_factors_merge_eq_append`
  says the same for any splitting of the factors of `s` around the factors `i - 1` and `i`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

namespace SymplecticGeometry

universe v u

namespace Stratum

open SemiSSet

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {t : Triple P} (s : Stratum t)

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

section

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
@[simp]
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

/-- The cut pairs of the merged stratum are those of `s` but the dropped pair `s.cut i`. -/
lemma cuts_merge_eq_diff : (s.merge i h₀ h₁).cuts = s.cuts \ {s.cut ⟨i, by omega⟩} := by
  rw [← s.insert_cut_cuts_merge i h₀ h₁]
  exact (Set.insert_sdiff_self_of_notMem (s.cut_notMem_cuts_merge i h₀ h₁)).symm

/-! ### The factors of the merged stratum -/

/-- A factor of the merged stratum is the factor `k'` of `s` when its cut points are those
around `k'`. -/
lemma factor_merge_eq (k : Fin (s.merge i h₀ h₁).m) (k' : Fin s.m)
    (hc : Fin.omitOrderEmb s.m i h₁ (k.castSucc.cast (by simp)) = k'.castSucc)
    (hs : Fin.omitOrderEmb s.m i h₁ (k.succ.cast (by simp)) = k'.succ) :
    (s.merge i h₀ h₁).factor k = s.factor k' := by
  have e₁ := val_a_merge s i h₀ h₁ k.castSucc
  have e₂ := val_a_merge s i h₀ h₁ k.succ
  rw [hc] at e₁
  rw [hs] at e₂
  have hn : ((s.merge i h₀ h₁).factor k).n = (s.factor k').n := by
    rw [n_factor, n_factor, e₁, e₂]
  refine factor_eq_factor _ _ _ hn (fun x _ ↦ ?_) ((p_merge_heq ..).trans (by rw [hc]))
    ((p_merge_heq ..).trans (by rw [hs]))
  rw [factorEmb_apply, factorEmb_apply, j_merge_apply]
  exact congrArg s.j (Fin.ext (by simp [e₁]))

/-- The factors of the merged stratum before the merged one are those of `s`. -/
lemma factor_merge_of_lt (k : Fin (s.merge i h₀ h₁).m) (hk : (k : ℕ) + 1 < i) :
    (s.merge i h₀ h₁).factor k = s.factor ⟨k, by omega⟩ :=
  s.factor_merge_eq i h₀ h₁ k _ (Fin.ext (by simp [Fin.val_omitOrderEmb]; omega))
    (Fin.ext (by simp [Fin.val_omitOrderEmb]; omega))

/-- The factors of the merged stratum after the merged one are those of `s`, with the index
moved up by one. -/
lemma factor_merge_of_le (k : Fin (s.merge i h₀ h₁).m) (hk : i ≤ (k : ℕ)) :
    (s.merge i h₀ h₁).factor k = s.factor ⟨k + 1, by have := k.isLt; simp at this; omega⟩ :=
  s.factor_merge_eq i h₀ h₁ k _ (Fin.ext (by simp [Fin.val_omitOrderEmb]; omega))
    (Fin.ext (by simp [Fin.val_omitOrderEmb]; omega))

/-- The index of the merged factor of `s.merge i h₀ h₁`. -/
abbrev mergeIndex : Fin (s.merge i h₀ h₁).m := ⟨i - 1, by simp; omega⟩

/-- The merged factor of `s.merge i h₀ h₁` starts at the cut point `i - 1` of `s`. -/
lemma val_a_merge_castSucc_mergeIndex :
    ((s.merge i h₀ h₁).a (s.mergeIndex i h₀ h₁).castSucc : ℕ) = s.a ⟨i - 1, by omega⟩ := by
  rw [val_a_merge]; congr 2; ext
  rw [Fin.val_omitOrderEmb_of_lt _ (by simp; omega)]; simp

/-- The merged factor of `s.merge i h₀ h₁` ends at the cut point `i + 1` of `s`. -/
lemma val_a_merge_succ_mergeIndex :
    ((s.merge i h₀ h₁).a (s.mergeIndex i h₀ h₁).succ : ℕ) = s.a ⟨i + 1, by omega⟩ := by
  rw [val_a_merge]; congr 2; ext
  rw [Fin.val_omitOrderEmb_of_le _ (by simp; omega)]; simp; omega

/-- The merged factor of `s.merge i h₀ h₁` starts at the generator `i - 1` of `s`. -/
lemma p_merge_castSucc_mergeIndex_heq :
    (s.merge i h₀ h₁).p (s.mergeIndex i h₀ h₁).castSucc ≍ s.p ⟨i - 1, by omega⟩ :=
  (p_merge_heq ..).trans (congr_arg_heq s.p (Fin.ext (by
    rw [Fin.val_omitOrderEmb_of_lt _ (by simp; omega)]; simp)))

/-- The merged factor of `s.merge i h₀ h₁` ends at the generator `i + 1` of `s`. -/
lemma p_merge_succ_mergeIndex_heq :
    (s.merge i h₀ h₁).p (s.mergeIndex i h₀ h₁).succ ≍ s.p ⟨i + 1, by omega⟩ :=
  (p_merge_heq ..).trans (congr_arg_heq s.p (Fin.ext (by
    rw [Fin.val_omitOrderEmb_of_le _ (by simp; omega)]; simp; omega)))

/-- The factor `i - 1` of `s` is the left source `Triple.prodLeft` of the merged factor of
`s.merge i h₀ h₁`, broken at the position `k` of the cut point `i` of `s` with a generator `q`
there that is `s.p i`. -/
lemma factor_eq_prodLeft_factor_merge {k : ℕ}
    (hk' : k = (s.a ⟨i, by omega⟩ : ℕ) - s.a ⟨i - 1, by omega⟩)
    (hk : k ≤ ((s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁)).n)
    (q : P.P (vertex ((s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁)).σ ⟨k, by omega⟩))
    (hq : q ≍ s.p ⟨i, by omega⟩) (hl) :
    s.factor ⟨i - 1, by omega⟩ =
      ((s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁)).prodLeft k hk q hl := by
  subst hk'
  have ha₀ := s.val_a_merge_castSucc_mergeIndex i h₀ h₁
  refine s.factor_eq_of_σ_heq_face _
    (by rw [n_factor, Triple.n_prodLeft]; congr 3; ext; simp; omega)
    (Triple.n_prodLeft ..) _ (heq_of_eq (face_face ..)) (fun x _ ↦ ?_)
    ((p_merge_castSucc_mergeIndex_heq ..).symm.trans
      (((s.merge i h₀ h₁).p_factor_heq _).symm.trans (Triple.p_prodLeft_heq ..).symm))
    ((congr_arg_heq s.p (Fin.ext (by simp; omega))).trans
      (hq.symm.trans (Triple.q_prodLeft_heq ..).symm))
  refine (s.factorEmb_apply _ _).trans
    (Eq.trans ?_ ((s.merge i h₀ h₁).factorEmb_apply _ _).symm)
  rw [j_merge_apply]
  refine congrArg s.j (Fin.ext ?_)
  simp only [Fin.val_cast, ha₀, RelEmbedding.coe_toEmbedding, Fin.coe_castLEOrderEmb,
    Fin.val_castLE]
  rw [Fin.castSucc_mk]

/-- The factor `i` of `s` is the right source `Triple.prodRight` of the merged factor of
`s.merge i h₀ h₁`, broken at the position `k` of the cut point `i` of `s` with a generator `q`
there that is `s.p i`. -/
lemma factor_eq_prodRight_factor_merge {k : ℕ}
    (hk' : k = (s.a ⟨i, by omega⟩ : ℕ) - s.a ⟨i - 1, by omega⟩)
    (hk : k ≤ ((s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁)).n)
    (q : P.P (vertex ((s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁)).σ ⟨k, by omega⟩))
    (hq : q ≍ s.p ⟨i, by omega⟩) (hr) :
    s.factor ⟨i, h₁⟩ =
      ((s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁)).prodRight k hk q hr := by
  subst hk'
  have ha₀ := s.val_a_merge_castSucc_mergeIndex i h₀ h₁
  have ha₁ := s.val_a_merge_succ_mergeIndex i h₀ h₁
  have hle₀ := s.a.monotone (show (⟨i - 1, by omega⟩ : Fin (s.m + 1)) ≤ ⟨i, by omega⟩ from
    Fin.le_def.2 (by simp))
  have hle₁ := s.a.monotone (show (⟨i, by omega⟩ : Fin (s.m + 1)) ≤ ⟨i + 1, by omega⟩ from
    Fin.le_def.2 (by simp))
  rw [Fin.le_def] at hle₀ hle₁
  refine s.factor_eq_of_σ_heq_face _ (by
      rw [n_factor, Triple.n_prodRight, n_factor, ha₀, ha₁]
      simp only [Fin.succ_mk, Fin.castSucc_mk]; omega)
    (Triple.n_prodRight ..) _ (heq_of_eq (face_face ..)) (fun x _ ↦ ?_)
    ((congr_arg_heq s.p (Fin.ext (by simp))).trans
      (hq.symm.trans (Triple.p_prodRight_heq ..).symm))
    ((congr_arg_heq s.p (Fin.ext (by simp))).trans ((p_merge_succ_mergeIndex_heq ..).symm.trans
      (((s.merge i h₀ h₁).q_factor_heq _).symm.trans (Triple.q_prodRight_heq ..).symm)))
  refine (s.factorEmb_apply _ _).trans
    (Eq.trans ?_ ((s.merge i h₀ h₁).factorEmb_apply _ _).symm)
  rw [j_merge_apply]
  refine congrArg s.j (Fin.ext ?_)
  simp only [Fin.val_cast, ha₀, RelEmbedding.coe_toEmbedding,
    Fin.intervalOrderEmb_apply_val]
  rw [Fin.castSucc_mk]
  omega

/-- The merged factor of `s.merge i h₀ h₁` is the target of a product map from the factors
`i - 1` and `i` of `s`. -/
lemma isProd_factor_merge :
    ((s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁)).IsProd (s.factor ⟨i - 1, by omega⟩)
      (s.factor ⟨i, h₁⟩) := by
  set M := s.merge i h₀ h₁
  set c := s.mergeIndex i h₀ h₁
  have ha₀ : (M.a c.castSucc : ℕ) = s.a ⟨i - 1, by omega⟩ :=
    s.val_a_merge_castSucc_mergeIndex i h₀ h₁
  have ha₁ : (M.a c.succ : ℕ) = s.a ⟨i + 1, by omega⟩ := s.val_a_merge_succ_mergeIndex i h₀ h₁
  have hle₀ := s.a.monotone (show (⟨i - 1, by omega⟩ : Fin (s.m + 1)) ≤ ⟨i, by omega⟩ from
    Fin.le_def.2 (by simp))
  have hle₁ := s.a.monotone (show (⟨i, by omega⟩ : Fin (s.m + 1)) ≤ ⟨i + 1, by omega⟩ from
    Fin.le_def.2 (by simp))
  rw [Fin.le_def] at hle₀ hle₁
  set k := (s.a ⟨i, by omega⟩ : ℕ) - s.a ⟨i - 1, by omega⟩ with hk_def
  have hk : k ≤ (M.factor c).n := by rw [n_factor, ha₀, ha₁]; omega
  have hv : M.factorEmb c ⟨k, by omega⟩ = s.j (s.a ⟨i, by omega⟩) := by
    rw [factorEmb_apply, j_merge_apply]
    exact congrArg s.j (Fin.ext (by simp only [Fin.val_cast, ha₀]; omega))
  have hq : vertex (M.factor c).σ ⟨k, by omega⟩ = vertex t.σ (s.j (s.a ⟨i, by omega⟩)) :=
    (vertex_face t.σ (M.factorEmb c) _).trans (congrArg _ hv)
  have hv₀ : vertex (M.factor c).σ 0 = vertex t.σ (s.j (s.a ⟨i - 1, by omega⟩)) :=
    (vertex_face t.σ (M.factorEmb c) 0).trans (congrArg _ ((M.factorEmb_zero c).trans
      (congrArg s.j (Fin.ext ha₀))))
  have hv₁ : vertex (M.factor c).σ (Fin.last _) = vertex t.σ (s.j (s.a ⟨i + 1, by omega⟩)) :=
    (vertex_face t.σ (M.factorEmb c) _).trans (congrArg _ ((M.factorEmb_last c).trans
      (congrArg s.j (Fin.ext ha₁))))
  have hl : k = 0 → P.a (M.factor c).p < P.a (P.cast hq.symm (s.p ⟨i, by omega⟩)) := by
    intro h0
    rw [Generators.a_cast, Generators.a_eq_of_heq hv₀
      ((M.p_factor_heq c).trans (s.p_merge_castSucc_mergeIndex_heq i h₀ h₁))]
    exact s.a_p_lt_of_a_eq (Fin.lt_def.2 (by simp; omega)) (Fin.ext (by omega))
  have hr : k = (M.factor c).n →
      P.a (P.cast hq.symm (s.p ⟨i, by omega⟩)) < P.a (M.factor c).q := by
    intro hn
    rw [Generators.a_cast, Generators.a_eq_of_heq hv₁
      ((M.q_factor_heq c).trans (s.p_merge_succ_mergeIndex_heq i h₀ h₁))]
    exact s.a_p_lt_of_a_eq (Fin.lt_def.2 (by simp))
      (Fin.ext (by rw [n_factor, ha₀, ha₁] at hn; omega))
  rw [s.factor_eq_prodLeft_factor_merge i h₀ h₁ hk_def hk _ (Generators.cast_heq _ _) hl,
    s.factor_eq_prodRight_factor_merge i h₀ h₁ hk_def hk _ (Generators.cast_heq _ _) hr]
  exact Triple.isProd_prodLeft_prodRight ..

/-- The factors of `s`, around the two factors `i - 1` and `i` that a merge at `i` joins. -/
lemma take_append_factor_cons_factor_cons_drop :
    s.factors.take (i - 1) ++ s.factor ⟨i - 1, by omega⟩ :: s.factor ⟨i, h₁⟩ ::
      s.factors.drop (i + 1) = s.factors := by
  conv_rhs => rw [← s.take_append_factor_cons_drop ⟨i - 1, by omega⟩]
  simp only
  rw [List.drop_eq_getElem_cons (i := i - 1 + 1) (by simp; omega), getElem_factors]
  congr 4 <;> simp <;> omega

/-- The factors of the merged stratum: those of `s` before the factor `i - 1`, the merged factor,
and those of `s` after the factor `i`. -/
lemma factors_merge :
    (s.merge i h₀ h₁).factors = s.factors.take (i - 1) ++
      (s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁) :: s.factors.drop (i + 1) := by
  refine List.ext_getElem (by simp; omega) fun k hk hk' ↦ ?_
  simp only [length_factors, m_merge] at hk
  rw [getElem_factors]
  have hl : (s.factors.take (i - 1)).length = i - 1 := by simp; omega
  rcases lt_trichotomy k (i - 1) with h | rfl | h
  · rw [List.getElem_append_left (by rw [hl]; omega), List.getElem_take, getElem_factors,
      factor_merge_of_lt _ _ _ _ _ (by simp; omega)]
  · rw [List.getElem_append_right (by simp [hl])]
    simp only [hl, Nat.sub_self, List.getElem_cons_zero]
  · rw [List.getElem_append_right (by rw [hl]; omega)]
    simp only [hl, show k - (i - 1) = k - i + 1 by omega, List.getElem_cons_succ,
      List.getElem_drop, getElem_factors]
    rw [factor_merge_of_le _ _ _ _ _ (by simp; omega)]
    congr 2; simp; omega

/-- A splitting of the factors of `s` into a prefix of length `i - 1`, two factors, and the rest
is the one around the factors `i - 1` and `i` of
`Stratum.take_append_factor_cons_factor_cons_drop`. -/
lemma eq_take_factors_of_factors_eq_append {pre post : List (Triple P)} {t₁ t₂ : Triple P}
    (hs : s.factors = pre ++ t₁ :: t₂ :: post) (hl : pre.length = i - 1) :
    pre = s.factors.take (i - 1) ∧ t₁ = s.factor ⟨i - 1, by omega⟩ ∧ t₂ = s.factor ⟨i, h₁⟩ ∧
      post = s.factors.drop (i + 1) := by
  rw [← s.take_append_factor_cons_factor_cons_drop i h₀ h₁] at hs
  obtain ⟨h₁, h₂⟩ := List.append_inj hs.symm (by simp [hl]; omega)
  simp only [List.cons.injEq] at h₂
  exact ⟨h₁, h₂.1, h₂.2.1, h₂.2.2⟩

/-- If the factors of `s` are a prefix `pre` of length `i - 1`, then `t₁` and `t₂`, then `post`,
the factors of `s.merge i h₀ h₁` are `pre`, then a factor `u` that is the target of a product map
from `t₁` and `t₂`, then `post`. -/
lemma exists_isProd_factors_merge_eq_append {pre post : List (Triple P)} {t₁ t₂ : Triple P}
    (hs : s.factors = pre ++ t₁ :: t₂ :: post) (hl : pre.length = i - 1) :
    ∃ u : Triple P, u.IsProd t₁ t₂ ∧ (s.merge i h₀ h₁).factors = pre ++ u :: post := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := s.eq_take_factors_of_factors_eq_append i h₀ h₁ hs hl
  exact ⟨_, s.isProd_factor_merge i h₀ h₁, s.factors_merge i h₀ h₁⟩

/-- `Stratum.factors_merge` through a given split of the factors of `s` around the factors
`i - 1` and `i`: the merged factor replaces these two. -/
lemma factors_merge_of_eq_append {pre post : List (Triple P)} {u₁ u₂ : Triple P}
    (hs : s.factors = pre ++ u₁ :: u₂ :: post) (hpre : pre.length = i - 1) :
    (s.merge i h₀ h₁).factors = pre ++ (s.merge i h₀ h₁).factor (s.mergeIndex i h₀ h₁) :: post := by
  obtain ⟨rfl, -, -, rfl⟩ := s.eq_take_factors_of_factors_eq_append i h₀ h₁ hs hpre
  exact s.factors_merge i h₀ h₁

end

/-- Merging the two factors of the stratum `prod h (top t₁) (top t₂)`, for a product map
`h : t.IsProd t₁ t₂`, gives the top stratum of `t`. -/
lemma merge_prod_top {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    (prod h (top t₁) (top t₂)).merge 1 one_pos (by simp) = top t := by
  refine (codim_eq_zero_iff _).1 ?_
  have := (prod h (top t₁) (top t₂)).codim_merge 1 one_pos (by simp)
  simp only [codim_prod, codim_top] at this
  omega

/-! ### Two merges -/

/-- Two merges of a stratum commute: for `0 < i < i' < s.m`, merging at `i` and then at
`i' - 1`, the index of the cut point `i'` of `s` in `s.merge i`, gives the same stratum as merging
at `i'` and then at `i`. -/
theorem merge_merge {i i' : ℕ} (h₀ : 0 < i) (hii' : i < i') (h₁ : i' < s.m) :
    (s.merge i h₀ (hii'.trans h₁)).merge (i' - 1) (by omega) (by simp; omega) =
      (s.merge i' (by omega) h₁).merge i h₀ (by simp; omega) := by
  refine ext_of_vertices_cuts (by simp) ?_
  rw [cuts_merge_eq_diff, cuts_merge_eq_diff, cuts_merge_eq_diff, cuts_merge_eq_diff, cut_merge,
    cut_merge, Set.sdiff_sdiff_comm]
  congr 4
  · exact Fin.ext ((Fin.val_omitOrderEmb_of_le _ (by simp; omega)).trans (by simp; omega))
  · exact (Fin.val_omitOrderEmb_of_lt h₁ (i := Fin.cast (by simp) ⟨i, by simp; omega⟩) hii').symm

/-! ### A merge of a face -/

/-- A merge and a face map commute: merging two factors of the face `s.face h` of a stratum `s`
of `t'` gives the face of the stratum that the same merge gives from `s`. -/
theorem merge_face {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (s : Stratum t') (i : ℕ)
    (h₀ : 0 < i) (h₁ : i < s.m) :
    (s.face h).merge i h₀ (by rwa [m_face]) = (s.merge i h₀ h₁).face h := by
  refine ext_of_vertices_cuts
    (by rw [vertices_merge, vertices_face, vertices_face, vertices_merge]) ?_
  rw [cuts_merge, cuts_face, cuts_merge, Set.image_image]
  ext x
  simp only [Set.mem_image, cut_face]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Fin.cast (by simp) y, by simpa [Fin.ext_iff] using hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Fin.cast (by simp) y, by simpa [Fin.ext_iff] using hy, rfl⟩

end Stratum

end SymplecticGeometry

end
