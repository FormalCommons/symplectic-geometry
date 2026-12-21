/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic

/-!
# The factors of a product of strata

For a product map with sources `t₁` and `t₂` into a triple `t` (`h : t.IsProd t₁ t₂`), the
stratum `Stratum.prod h s₁ s₂` of `t` glues strata `s₁` of `t₁` and `s₂` of `t₂` at the vertex
`t₁.n` [Pardon2016, §7.1]. This file shows that `s₁` and `s₂` can be read off from the product,
so that `Stratum.prod h` is injective, and that the strata of `t` that are products are exactly
those that have the cut pair of `h` among their cut pairs. It also proves the identities between
products and faces of strata that the flow module of strata needs.

## Main definitions and results

* `Triple.IsProd.cut`: the cut pair of a product map, the vertex `t₁.n` of `t.σ` with the
  generator at which `t₁` ends and `t₂` starts; it is the cut pair `s₁.m` of `Stratum.prod h s₁ s₂`
  (`Stratum.cut_prod_m`). For the product map at a vertex `k` with a generator `q`, it is the
  vertex `k` with `q` (`Triple.IsProd.cut_isProd_prodLeft_prodRight`).
* `Stratum.preimage_embLeft_vertices_prod`, `Stratum.preimage_embRight_vertices_prod`: the
  vertices of `s₁` and `s₂` are the preimages of those of the product.
* `Stratum.preimage_map_embLeft_cuts_prod`, `Stratum.preimage_map_embRight_cuts_prod`: the cut
  pairs of `s₁` are the preimages of those cut pairs of the product that are at most the cut pair
  of `h` in the lexicographic order of vertex and action, and those of `s₂` the preimages of
  those that are at least it. Both `s₁` and `s₂` may have several cut pairs at the vertex `t₁.n`,
  so the bound is needed.
* `Stratum.prod_inj`, `Stratum.prod_injective2`: `Stratum.prod h` is injective in both arguments.
* `Stratum.cut_mem_cuts_iff_exists_prod`: a stratum of `t` is a product of strata of `t₁` and
  `t₂` exactly when the cut pair of `h` is one of its cut pairs. Such a stratum splits at that
  cut pair into a stratum of `t₁`, which keeps its vertices up to `t₁.n` and its cut pairs up to
  the cut pair of `h`, and one of `t₂`, which keeps the rest from that cut pair on, with its
  vertices shifted back by `t₁.n`.
* `Stratum.exists_prod_eq_of_cut_eq`: if the cut pair `c` of a stratum is that of `h`, the
  stratum of `t₁` in that splitting has `c` factors; `Stratum.exists_prod_eq_of_lt`: so every
  stratum splits, at each of its interior cut pairs `c`, into a product of a stratum with `c`
  factors and a stratum of the rest.
* `Stratum.induction_on_factors`: induction on the number of factors of a stratum, with a case
  for one factor and a case for a product whose first stratum has one factor.
* `Stratum.prod_assoc`, `Stratum.prod_face_left`, `Stratum.prod_face_right`: the products and
  faces of strata satisfy the identities `FlowModule.prod_assoc`, `FlowModule.prod_face_left`
  and `FlowModule.prod_face_right` of a flow module, with the same hypotheses; these are the
  identities that the flow module of strata [Pardon2016, Definition 7.1.7] needs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

universe v u

namespace SymplecticGeometry

open SemiSSet

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {t t₁ t₂ : Triple P}

namespace Triple.IsProd

variable (h : t.IsProd t₁ t₂)

/-- The cut pair of a product map into `t`: the vertex `t₁.n` of `t.σ`, where the two sources
meet, with the last generator `t₁.q` of the first source. -/
def cut : Σ v : Fin (t.n + 1), P.P (vertex t.σ v) :=
  Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) ⟨Fin.last t₁.n, t₁.q⟩

lemma cut_def :
    h.cut = Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) ⟨Fin.last t₁.n, t₁.q⟩ :=
  (rfl)

@[simp]
lemma cut_fst : h.cut.1 = h.embLeft (Fin.last _) := by
  rw [cut_def, Sigma.fst_map]

@[simp]
lemma a_cut_snd : P.a h.cut.2 = P.a t₁.q := by
  rw [cut_def]
  exact Generators.a_cast (h.vertex_left _) _

/-- The cut pair of a product map is also the first vertex of the second source, with its first
generator `t₂.p`, carried into `t.σ`. -/
lemma cut_eq_map_embRight :
    h.cut = Sigma.map h.embRight (fun v ↦ P.cast (h.vertex_right v)) ⟨0, t₂.p⟩ := by
  rw [cut_def]
  refine Sigma.ext (Fin.ext (by simp)) ?_
  rw [Sigma.snd_map, Sigma.snd_map]
  exact (Generators.cast_heq _ _).trans (h.q_heq_p.trans (Generators.cast_heq _ _).symm)

/-- The cut pair of the product map that breaks `t` at the vertex `k` with the generator `q` is
the vertex `k` with `q`. -/
lemma cut_isProd_prodLeft_prodRight (t : Triple P) (k : ℕ) (hk : k ≤ t.n)
    (q : P.P (vertex t.σ ⟨k, by omega⟩)) (hl : k = 0 → P.a t.p < P.a q)
    (hr : k = t.n → P.a q < P.a t.q) :
    (t.isProd_prodLeft_prodRight k hk q hl hr).cut = ⟨⟨k, by omega⟩, q⟩ := by
  rw [cut_def]
  refine Sigma.ext (Fin.ext ?_) ?_
  · simp
  · exact (Generators.cast_heq _ _).trans (t.q_prodLeft_heq k hk q hl)

end Triple.IsProd

namespace Stratum

variable (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)

/-- The cut pair `s₁.m` of `prod h s₁ s₂`, where the factors of `s₁` end and those of `s₂`
start, is the cut pair of the product map. -/
lemma cut_prod_m : (prod h s₁ s₂).cut ⟨s₁.m, by simp only [m_prod]; omega⟩ = h.cut := by
  rw [cut_prod_of_le h s₁ s₂ le_rfl, Triple.IsProd.cut_def]
  exact congrArg _ s₁.cut_last

/-- A cut pair of `prod h s₁ s₂` is at most the cut pair of `h`, in the lexicographic order of
vertex and action, exactly when it comes from `s₁`. -/
private lemma toLex_cut_prod_le_iff (i : Fin ((prod h s₁ s₂).m + 1)) :
    toLex (((prod h s₁ s₂).cut i).1, P.a ((prod h s₁ s₂).cut i).2) ≤
      toLex (h.cut.1, P.a h.cut.2) ↔ (i : ℕ) ≤ s₁.m := by
  rw [← cut_prod_m h s₁ s₂]
  exact (prod h s₁ s₂).strictMono_toLex_cut.le_iff_le.trans Fin.le_def

/-- A cut pair of `prod h s₁ s₂` is at least the cut pair of `h`, in the lexicographic order of
vertex and action, exactly when it comes from `s₂`. -/
private lemma le_toLex_cut_prod_iff (i : Fin ((prod h s₁ s₂).m + 1)) :
    toLex (h.cut.1, P.a h.cut.2) ≤
      toLex (((prod h s₁ s₂).cut i).1, P.a ((prod h s₁ s₂).cut i).2) ↔ s₁.m ≤ (i : ℕ) := by
  rw [← cut_prod_m h s₁ s₂]
  exact (prod h s₁ s₂).strictMono_toLex_cut.le_iff_le.trans Fin.le_def

/-- The vertices of `s₁` are those of `prod h s₁ s₂` in the first source: the image of `s₂`
meets that of `t₁` only at the vertex `t₁.n`, which `s₁` keeps. -/
theorem preimage_embLeft_vertices_prod : h.embLeft ⁻¹' (prod h s₁ s₂).vertices = s₁.vertices := by
  rw [vertices_prod, Set.preimage_union, Set.preimage_image_eq _ h.embLeft.injective,
    Set.union_eq_left]
  rintro x ⟨y, -, hxy⟩
  obtain ⟨rfl, -⟩ := h.embLeft_eq_embRight_iff.1 hxy.symm
  exact s₁.last_mem_vertices

/-- The vertices of `s₂` are those of `prod h s₁ s₂` in the second source: the image of `s₁`
meets that of `t₂` only at the vertex `t₁.n`, which `s₂` keeps. -/
theorem preimage_embRight_vertices_prod :
    h.embRight ⁻¹' (prod h s₁ s₂).vertices = s₂.vertices := by
  rw [vertices_prod, Set.preimage_union, Set.preimage_image_eq _ h.embRight.injective,
    Set.union_eq_right]
  rintro y ⟨x, -, hxy⟩
  obtain ⟨-, rfl⟩ := h.embLeft_eq_embRight_iff.1 hxy
  exact s₂.zero_mem_vertices

/-- The cut pairs of `s₁` are those cut pairs of `prod h s₁ s₂` in the first source that are at
most the cut pair of `h`, in the lexicographic order of vertex and action. -/
theorem preimage_map_embLeft_cuts_prod :
    Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) ⁻¹'
      ((prod h s₁ s₂).cuts ∩ {x | toLex (x.1, P.a x.2) ≤ toLex (h.cut.1, P.a h.cut.2)}) =
      s₁.cuts := by
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cuts]
  constructor
  · rintro ⟨⟨i, hi⟩, hle⟩
    rw [← hi] at hle
    have hi' := (toLex_cut_prod_le_iff h s₁ s₂ i).1 hle
    rw [cut_prod_of_le h s₁ s₂ hi'] at hi
    exact ⟨_, Generators.sigma_map_cast_injective h.embLeft.injective h.vertex_left hi⟩
  · rintro ⟨i, rfl⟩
    have hi : ((⟨i, by simp; omega⟩ : Fin ((prod h s₁ s₂).m + 1)) : ℕ) ≤ s₁.m :=
      Nat.lt_succ_iff.1 i.isLt
    have e := cut_prod_of_le h s₁ s₂ hi
    refine ⟨⟨_, e⟩, ?_⟩
    rw [← e]
    exact (toLex_cut_prod_le_iff h s₁ s₂ _).2 hi

/-- The cut pairs of `s₂` are those cut pairs of `prod h s₁ s₂` in the second source that are at
least the cut pair of `h`, in the lexicographic order of vertex and action. -/
theorem preimage_map_embRight_cuts_prod :
    Sigma.map h.embRight (fun v ↦ P.cast (h.vertex_right v)) ⁻¹'
      ((prod h s₁ s₂).cuts ∩ {x | toLex (h.cut.1, P.a h.cut.2) ≤ toLex (x.1, P.a x.2)}) =
      s₂.cuts := by
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_cuts]
  constructor
  · rintro ⟨⟨i, hi⟩, hle⟩
    rw [← hi] at hle
    have hi' := (le_toLex_cut_prod_iff h s₁ s₂ i).1 hle
    rw [cut_prod_of_ge h s₁ s₂ hi'] at hi
    exact ⟨_, Generators.sigma_map_cast_injective h.embRight.injective h.vertex_right hi⟩
  · rintro ⟨i, rfl⟩
    have hi :
        s₁.m ≤ ((⟨s₁.m + i, by simp only [m_prod]; omega⟩ : Fin ((prod h s₁ s₂).m + 1)) : ℕ) :=
      Nat.le_add_right _ _
    have e := cut_prod_of_ge h s₁ s₂ hi
    simp only [Nat.add_sub_cancel_left, Fin.eta] at e
    refine ⟨⟨_, e⟩, ?_⟩
    rw [← e]
    exact (le_toLex_cut_prod_iff h s₁ s₂ _).2 hi

/-- `Stratum.prod h` is injective in both arguments: the strata `s₁` and `s₂` are determined by
`prod h s₁ s₂`, through their vertices and cut pairs (`ext_of_vertices_cuts`). -/
@[simp]
theorem prod_inj {s₁' : Stratum t₁} {s₂' : Stratum t₂} :
    prod h s₁ s₂ = prod h s₁' s₂' ↔ s₁ = s₁' ∧ s₂ = s₂' := by
  refine ⟨fun e ↦ ⟨ext_of_vertices_cuts ?_ ?_, ext_of_vertices_cuts ?_ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  · rw [← preimage_embLeft_vertices_prod h s₁ s₂, e, preimage_embLeft_vertices_prod]
  · rw [← preimage_map_embLeft_cuts_prod h s₁ s₂, e, preimage_map_embLeft_cuts_prod]
  · rw [← preimage_embRight_vertices_prod h s₁ s₂, e, preimage_embRight_vertices_prod]
  · rw [← preimage_map_embRight_cuts_prod h s₁ s₂, e, preimage_map_embRight_cuts_prod]

/-- `Stratum.prod h` is injective in both arguments. -/
theorem prod_injective2 : Function.Injective2 (prod h) :=
  fun _ _ _ _ e ↦ (prod_inj h _ _).1 e

end Stratum

/-! ### Splitting a stratum at the cut pair of a product map -/

namespace Stratum

section split

variable {h : t.IsProd t₁ t₂} (s : Stratum t) {i : Fin (s.m + 1)}

/-- The vertex of a cut pair of `s` that is the cut pair of `h` is the vertex `t₁.n`. -/
private lemma val_j_a_of_cut_eq (hi : s.cut i = h.cut) : (s.j (s.a i) : ℕ) = t₁.n := by
  simpa using congrArg (fun x ↦ (x.1 : ℕ)) hi

private lemma p_heq_q_of_cut_eq (hi : s.cut i = h.cut) : s.p i ≍ t₁.q := by
  rw [cut_def] at hi
  refine (Sigma.ext_iff.1 hi).2.trans ?_
  rw [Triple.IsProd.cut_def, Sigma.snd_map]
  exact Generators.cast_heq _ _

private lemma ne_zero_of_cut_eq (hi : s.cut i = h.cut) : i ≠ 0 := by
  rintro rfl
  have := (prod h (top t₁) (top t₂)).cut_injective
    ((cut_prod_m h _ _).trans (hi.symm.trans (s.cut_zero.trans (cut_zero _).symm)))
  simp [Fin.ext_iff] at this

private lemma ne_last_of_cut_eq (hi : s.cut i = h.cut) : i ≠ Fin.last s.m := by
  rintro rfl
  have := (prod h (top t₁) (top t₂)).cut_injective
    ((cut_prod_m h _ _).trans (hi.symm.trans (s.cut_last.trans (cut_last _).symm)))
  simp [Fin.ext_iff] at this

/-- The cut points of the left factor: those of `s` up to the `i`-th. -/
private def leftA (i : Fin (s.m + 1)) : Fin (i + 1) →o Fin (s.a i + 1) :=
  ⟨fun x ↦ ⟨s.a ⟨x, by omega⟩, Nat.lt_succ_of_le
    (Fin.le_def.1 (s.a.monotone (Fin.le_def.2 (Nat.lt_succ_iff.1 x.isLt))))⟩,
    fun x y hxy ↦ Fin.le_def.2 (Fin.le_def.1 (s.a.monotone (Fin.le_def.2 hxy)))⟩

private lemma val_leftA (i : Fin (s.m + 1)) (x : Fin (i + 1)) :
    (s.leftA i x : ℕ) = s.a ⟨x, by omega⟩ := (rfl)

variable (hi : s.cut i = h.cut)
include hi

private lemma val_j_le_of_cut_eq {x : ℕ} (hx : x ≤ s.a i) :
    (s.j ⟨x, by omega⟩ : ℕ) ≤ t₁.n :=
  (s.val_j_a_of_cut_eq hi).symm ▸ Fin.le_def.1 (s.j.monotone (Fin.le_def.2 hx))

private lemma le_val_j_of_cut_eq {x : ℕ} (hx : s.a i ≤ x) (hx' : x < s.ℓ + 1) :
    t₁.n ≤ s.j ⟨x, hx'⟩ :=
  (s.val_j_a_of_cut_eq hi).symm ▸ Fin.le_def.1 (s.j.monotone (Fin.le_def.2 hx))

/-- The vertices of the left factor: those of `s` up to the vertex `t₁.n`. -/
private def leftJ (x : Fin (s.a i + 1)) : Fin (t₁.n + 1) :=
  ⟨s.j ⟨x, by omega⟩, Nat.lt_succ_of_le (s.val_j_le_of_cut_eq hi (Nat.lt_succ_iff.1 x.isLt))⟩

private lemma embLeft_leftJ (x : Fin (s.a i + 1)) :
    h.embLeft (s.leftJ hi x) = s.j ⟨x, by omega⟩ :=
  Fin.ext (by simp [leftJ])

private lemma leftJ_strictMono : StrictMono (s.leftJ hi) := fun x y hxy ↦ by
  rw [← h.embLeft.lt_iff_lt, embLeft_leftJ, embLeft_leftJ]
  exact s.j.strictMono (Fin.lt_def.2 hxy)

private lemma embLeft_leftJ_leftA (x : Fin (i + 1)) :
    h.embLeft (s.leftJ hi (s.leftA i x)) = s.j (s.a ⟨x, by omega⟩) :=
  (s.embLeft_leftJ hi _).trans (congrArg s.j (Fin.ext (s.val_leftA i x)))

private lemma vertex_leftJ_leftA (x : Fin (i + 1)) :
    vertex t.σ (s.j (s.a ⟨x, by omega⟩)) = vertex t₁.σ (s.leftJ hi (s.leftA i x)) :=
  (congrArg _ (s.embLeft_leftJ_leftA hi x).symm).trans (h.vertex_left _).symm

/-- The left factor of a stratum `s` with the cut pair of `h`, a stratum of `t₁`: the vertices,
cut points and generators of `s` up to that cut pair. -/
private def splitLeft : Stratum t₁ where
  ℓ := s.a i
  j := OrderEmbedding.ofStrictMono _ (s.leftJ_strictMono hi)
  j_zero := Fin.ext <| by
    simp only [OrderEmbedding.coe_ofStrictMono, leftJ, Fin.val_zero]
    exact congrArg Fin.val s.j_zero
  j_last := Fin.ext <| by
    simp only [OrderEmbedding.coe_ofStrictMono, leftJ, Fin.val_last, Fin.eta]
    exact s.val_j_a_of_cut_eq hi
  m := i
  one_le_m := Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 (s.ne_zero_of_cut_eq hi))
  a := s.leftA i
  a_zero := Fin.ext <| by
    rw [val_leftA]
    exact congrArg Fin.val s.a_zero
  a_last := Fin.ext <| by
    simp [val_leftA]
  p x := P.cast (s.vertex_leftJ_leftA hi x) (s.p ⟨x, by omega⟩)
  p_zero := (Generators.cast_heq _ _).trans (s.p_zero.trans h.p_heq.symm)
  p_last := (Generators.cast_heq _ _).trans (s.p_heq_q_of_cut_eq hi)
  lt x hx := (Generators.a_cast _ _).trans_lt
    ((s.lt ⟨x, by omega⟩ (Fin.ext (by simpa [val_leftA] using congrArg Fin.val hx))).trans_eq
      (Generators.a_cast _ _).symm)

/-- The vertices of the right factor: those of `s` from the vertex `t₁.n` on, shifted back by
`t₁.n`. -/
private def rightJ (h : t.IsProd t₁ t₂) (i : Fin (s.m + 1)) (x : Fin (s.ℓ - s.a i + 1)) :
    Fin (t₂.n + 1) :=
  ⟨s.j ⟨s.a i + x, by have := (s.a i).isLt; omega⟩ - t₁.n, by
    have := (s.j ⟨s.a i + x, by have := (s.a i).isLt; omega⟩).isLt; have := h.n_eq; omega⟩

private lemma embRight_rightJ (x : Fin (s.ℓ - s.a i + 1)) :
    h.embRight (s.rightJ h i x) = s.j ⟨s.a i + x, by have := (s.a i).isLt; omega⟩ :=
  Fin.ext <| by
    have := s.le_val_j_of_cut_eq hi (x := s.a i + x) (Nat.le_add_right _ _)
      (by have := (s.a i).isLt; omega)
    simp only [Triple.IsProd.val_embRight, rightJ]
    omega

private lemma rightJ_strictMono : StrictMono (s.rightJ h i) := fun x y hxy ↦ by
  rw [← h.embRight.lt_iff_lt, s.embRight_rightJ hi, s.embRight_rightJ hi]
  exact s.j.strictMono (Fin.lt_def.2 (by simp only; omega))

/-- The cut points of the right factor: those of `s` from the `i`-th on, shifted back by
`s.a i`. -/
private def rightA (i : Fin (s.m + 1)) : Fin (s.m - i + 1) →o Fin (s.ℓ - s.a i + 1) :=
  ⟨fun x ↦ ⟨s.a ⟨i + x, by omega⟩ - s.a i, by
      have := (s.a ⟨i + x, by omega⟩).isLt; omega⟩,
    fun x y hxy ↦ Fin.le_def.2 (Nat.sub_le_sub_right
      (Fin.le_def.1 (s.a.monotone (Fin.le_def.2 (by simp only; have := Fin.le_def.1 hxy; omega))))
      _)⟩

omit hi in
private lemma val_rightA (x : Fin (s.m - i + 1)) :
    (s.rightA i x : ℕ) = s.a ⟨i + x, by omega⟩ - s.a i := (rfl)

private lemma embRight_rightJ_rightA (x : Fin (s.m - i + 1)) :
    h.embRight (s.rightJ h i (s.rightA i x)) = s.j (s.a ⟨i + x, by omega⟩) := by
  refine (s.embRight_rightJ hi _).trans (congrArg s.j (Fin.ext ?_))
  have := Fin.le_def.1 (s.a.monotone (Fin.le_def.2 (Nat.le_add_right (i : ℕ) x) :
    i ≤ ⟨i + x, by omega⟩))
  simp only [val_rightA]
  omega

private lemma vertex_rightJ_rightA (x : Fin (s.m - i + 1)) :
    vertex t.σ (s.j (s.a ⟨i + x, by omega⟩)) = vertex t₂.σ (s.rightJ h i (s.rightA i x)) :=
  (congrArg _ (s.embRight_rightJ_rightA hi x).symm).trans (h.vertex_right _).symm

/-- The right factor of a stratum `s` with the cut pair of `h`, a stratum of `t₂`: the vertices,
cut points and generators of `s` from that cut pair on. -/
private def splitRight : Stratum t₂ where
  ℓ := s.ℓ - s.a i
  j := OrderEmbedding.ofStrictMono _ (s.rightJ_strictMono hi)
  j_zero := Fin.ext <| by
    simp only [OrderEmbedding.coe_ofStrictMono, rightJ, Fin.val_zero, Nat.add_zero, Fin.eta]
    rw [s.val_j_a_of_cut_eq hi, Nat.sub_self]
  j_last := Fin.ext <| by
    have := (s.a i).isLt
    have e : (⟨s.a i + (s.ℓ - s.a i), by omega⟩ : Fin (s.ℓ + 1)) = Fin.last _ :=
      Fin.ext (by simp; omega)
    simp only [OrderEmbedding.coe_ofStrictMono, rightJ, Fin.val_last, e, s.j_last]
    have := h.n_eq
    omega
  m := s.m - i
  one_le_m := by
    have := Fin.val_lt_last (s.ne_last_of_cut_eq hi)
    omega
  a := s.rightA i
  a_zero := Fin.ext <| by
    simp only [val_rightA, Fin.val_zero, Nat.add_zero, Fin.eta, Nat.sub_self]
  a_last := Fin.ext <| by
    have e : (⟨i + (s.m - i), by omega⟩ : Fin (s.m + 1)) = Fin.last _ :=
      Fin.ext (by simp; omega)
    simp only [val_rightA, Fin.val_last, e, s.a_last]
  p x := P.cast (s.vertex_rightJ_rightA hi x) (s.p ⟨i + x, by omega⟩)
  p_zero := (Generators.cast_heq _ _).trans
    ((congr_arg_heq s.p (Fin.ext (by simp))).trans ((s.p_heq_q_of_cut_eq hi).trans h.q_heq_p))
  p_last := (Generators.cast_heq _ _).trans
    ((congr_arg_heq s.p (Fin.ext (by simp; omega))).trans (s.p_last.trans h.q_heq.symm))
  lt x hx := (Generators.a_cast _ _).trans_lt
    ((s.lt ⟨i + x, by omega⟩ (Fin.ext (by
      have h₁ := Fin.le_def.1 (s.a.monotone (Fin.le_def.2 (Nat.le_add_right (i : ℕ) x) :
        i ≤ ⟨i + x, by omega⟩))
      have h₂ := congrArg Fin.val hx
      have h₃ := Fin.le_def.1 (s.a.monotone (Fin.le_def.2 (Nat.le_add_right (i : ℕ) (x + 1)) :
        i ≤ ⟨i + x + 1, by omega⟩))
      simp only [val_rightA, Fin.val_castSucc, Fin.val_succ, ← Nat.add_assoc] at h₂
      simp only [Fin.castSucc_mk, Fin.succ_mk]
      omega))).trans_eq (Generators.a_cast _ _).symm)

private lemma ℓ_splitLeft : (s.splitLeft hi).ℓ = s.a i := (rfl)

private lemma m_splitLeft : (s.splitLeft hi).m = i := (rfl)

private lemma ℓ_splitRight : (s.splitRight hi).ℓ = s.ℓ - s.a i := (rfl)

private lemma m_splitRight : (s.splitRight hi).m = s.m - i := (rfl)

private lemma embLeft_j_splitLeft (x : Fin ((s.splitLeft hi).ℓ + 1)) :
    h.embLeft ((s.splitLeft hi).j x) =
      s.j ⟨x, by have := x.isLt; have := s.ℓ_splitLeft hi; omega⟩ :=
  s.embLeft_leftJ hi x

private lemma embRight_j_splitRight (x : Fin ((s.splitRight hi).ℓ + 1)) :
    h.embRight ((s.splitRight hi).j x) =
      s.j ⟨s.a i + x, by have := x.isLt; have := s.ℓ_splitRight hi; omega⟩ :=
  s.embRight_rightJ hi x

private lemma map_embLeft_cut_splitLeft (x : Fin ((s.splitLeft hi).m + 1)) :
    Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) ((s.splitLeft hi).cut x) =
      s.cut ⟨x, by have := x.isLt; have := s.m_splitLeft hi; omega⟩ := by
  rw [cut_def, cut_def]
  exact Sigma.ext (s.embLeft_leftJ_leftA hi x)
    ((Generators.cast_heq (h.vertex_left _) _).trans
      (Generators.cast_heq (s.vertex_leftJ_leftA hi x) _))

private lemma map_embRight_cut_splitRight (x : Fin ((s.splitRight hi).m + 1)) :
    Sigma.map h.embRight (fun v ↦ P.cast (h.vertex_right v)) ((s.splitRight hi).cut x) =
      s.cut ⟨i + x, by have := x.isLt; have := s.m_splitRight hi; omega⟩ := by
  rw [cut_def, cut_def]
  exact Sigma.ext (s.embRight_rightJ_rightA hi x)
    ((Generators.cast_heq (h.vertex_right _) _).trans
      (Generators.cast_heq (s.vertex_rightJ_rightA hi x) _))

private lemma vertices_prod_split :
    (prod h (s.splitLeft hi) (s.splitRight hi)).vertices = s.vertices := by
  ext v
  simp only [vertices_prod, Set.mem_union, Set.mem_image, mem_vertices]
  constructor
  · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
    · exact ⟨_, (s.embLeft_j_splitLeft hi x).symm⟩
    · exact ⟨_, (s.embRight_j_splitRight hi x).symm⟩
  · rintro ⟨y, rfl⟩
    have := y.isLt
    by_cases hy : (y : ℕ) ≤ s.a i
    · exact .inl ⟨_, ⟨⟨y, Nat.lt_succ_of_le hy⟩, rfl⟩, s.embLeft_j_splitLeft hi _⟩
    · refine .inr ⟨_, ⟨⟨y - s.a i, by have := s.ℓ_splitRight hi; omega⟩, rfl⟩,
        (s.embRight_j_splitRight hi _).trans (congrArg s.j (Fin.ext ?_))⟩
      simp only
      omega

private lemma cuts_prod_split :
    (prod h (s.splitLeft hi) (s.splitRight hi)).cuts = s.cuts := by
  ext v
  simp only [cuts_prod, Set.mem_union, Set.mem_image, mem_cuts]
  constructor
  · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
    · exact ⟨_, (s.map_embLeft_cut_splitLeft hi x).symm⟩
    · exact ⟨_, (s.map_embRight_cut_splitRight hi x).symm⟩
  · rintro ⟨y, rfl⟩
    have := y.isLt
    by_cases hy : (y : ℕ) ≤ i
    · exact .inl ⟨_, ⟨⟨y, Nat.lt_succ_of_le hy⟩, rfl⟩, s.map_embLeft_cut_splitLeft hi _⟩
    · refine .inr ⟨_, ⟨⟨y - i, by have := s.m_splitRight hi; omega⟩, rfl⟩,
        (s.map_embRight_cut_splitRight hi _).trans (congrArg s.cut (Fin.ext ?_))⟩
      simp only
      omega

end split

variable (h : t.IsProd t₁ t₂) {s : Stratum t}

/-- A stratum of the target of a product map is a product of strata of its two sources exactly
when the cut pair of the product map, the vertex `t₁.n` with the generator `t₁.q`, is one of its
cut pairs. -/
theorem cut_mem_cuts_iff_exists_prod : h.cut ∈ s.cuts ↔ ∃ s₁ s₂, prod h s₁ s₂ = s := by
  rw [mem_cuts]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨_, _, ext_of_vertices_cuts (s.vertices_prod_split hi)
    (s.cuts_prod_split hi)⟩, ?_⟩
  rintro ⟨s₁, s₂, rfl⟩
  exact ⟨_, cut_prod_m h s₁ s₂⟩

/-- A stratum `s` of `t` whose cut pair `c` is the cut pair of a product map into `t` is the
product of a stratum of the first source with `c` factors and a stratum of the second. -/
theorem exists_prod_eq_of_cut_eq {c : Fin (s.m + 1)} (hc : h.cut = s.cut c) :
    ∃ (s₁ : Stratum t₁) (s₂ : Stratum t₂), s₁.m = c ∧ prod h s₁ s₂ = s := by
  obtain ⟨s₁, s₂, rfl⟩ := (cut_mem_cuts_iff_exists_prod h).1 ((mem_cuts _).2 ⟨c, hc.symm⟩)
  exact ⟨s₁, s₂, congrArg Fin.val ((prod h s₁ s₂).cut_injective ((cut_prod_m h s₁ s₂).trans hc)),
    rfl⟩

variable (s) in
/-- A stratum is the product of a stratum with `c` factors and a stratum of the rest, along the
product map at its cut pair `c`, for each `0 < c < s.m`. -/
theorem exists_prod_eq_of_lt (c : Fin (s.m + 1)) (h₀ : 0 < (c : ℕ))
    (h₁ : (c : ℕ) < s.m) :
    ∃ (t₁ t₂ : Triple P) (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂),
      s₁.m = c ∧ prod h s₁ s₂ = s := by
  have hk : (s.j (s.a c) : ℕ) ≤ t.n := Nat.lt_succ_iff.1 (s.j (s.a c)).isLt
  have hl : (s.j (s.a c) : ℕ) = 0 → P.a t.p < P.a (s.p c) := fun h0 ↦ by
    have ha : s.a 0 = s.a c :=
      s.j.injective (by rw [s.a_zero, s.j_zero]; exact (Fin.ext h0).symm)
    rw [← s.a_p_zero]
    exact s.a_p_lt_of_a_eq (Fin.lt_def.2 (by simpa using h₀)) ha
  have hr : (s.j (s.a c) : ℕ) = t.n → P.a (s.p c) < P.a t.q := fun hn ↦ by
    have ha : s.a c = s.a (Fin.last s.m) :=
      s.j.injective (by rw [s.a_last, s.j_last]; exact Fin.ext hn)
    rw [← s.a_p_last]
    exact s.a_p_lt_of_a_eq (Fin.lt_def.2 (by simpa using h₁)) ha
  obtain ⟨s₁, s₂, hm₁, hs⟩ := exists_prod_eq_of_cut_eq _
    ((Triple.IsProd.cut_isProd_prodLeft_prodRight t _ hk (s.p c) hl hr).trans (s.cut_def c).symm)
  exact ⟨_, _, _, s₁, s₂, hm₁, hs⟩

/-- Induction on the number of factors of a stratum: a property of strata at every triple holds
when it holds for the strata with one factor, and for `prod h s₁ s₂` whenever `s₁` has one factor
and the property holds for `s₁` and `s₂`. Every stratum with several factors is such a product,
by splitting off its first factor (`Stratum.exists_prod_eq_of_lt`). -/
@[elab_as_elim]
theorem induction_on_factors {motive : ∀ {t : Triple P}, Stratum t → Prop}
    {t : Triple P} (s : Stratum t)
    (one : ∀ {t : Triple P} (s : Stratum t), s.m = 1 → motive s)
    (prod : ∀ {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂),
      s₁.m = 1 → motive s₁ → motive s₂ → motive (prod h s₁ s₂)) :
    motive s := by
  induction hm : s.m using Nat.strong_induction_on generalizing t with
  | _ m ih =>
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · obtain ⟨t₁, t₂, h, s₁, s₂, hm₁, rfl⟩ :=
      s.exists_prod_eq_of_lt ⟨1, by omega⟩ Nat.one_pos (show 1 < s.m by omega)
    replace hm₁ : s₁.m = 1 := hm₁
    rw [m_prod] at hm
    exact prod h s₁ s₂ hm₁ (ih _ (by omega) s₁ rfl) (ih _ (by omega) s₂ rfl)
  · exact one s (by have := s.one_le_m; omega)

/-! ### The identities of products and faces of strata -/

variable {t' t₃ t₁₂ t₂₃ t₁' t₂' : Triple P} {j : ℕ}

/-- Products of strata are associative: for the two ways of writing a triple `t` as a product of
`t₁`, `t₂` and `t₃`, the products of three strata agree [Pardon2016, Definition 7.1.7]. -/
theorem prod_assoc (h₁₂ : t₁₂.IsProd t₁ t₂) (h : t.IsProd t₁₂ t₃) (h₂₃ : t₂₃.IsProd t₂ t₃)
    (h' : t.IsProd t₁ t₂₃) (s₁ : Stratum t₁) (s₂ : Stratum t₂) (s₃ : Stratum t₃) :
    prod h (prod h₁₂ s₁ s₂) s₃ = prod h' s₁ (prod h₂₃ s₂ s₃) := by
  refine ext_of_vertices_cuts ?_ ?_
  · simp only [vertices_prod, Set.image_union, Set.image_image, Set.union_assoc,
      h₁₂.embLeft_embLeft h h', h₁₂.embLeft_embRight h h₂₃ h', h₁₂.embRight_embRight h h₂₃ h']
  · rw [cuts_prod, cuts_prod, cuts_prod, cuts_prod, Set.image_union, Set.image_union,
      Set.union_assoc,
      Generators.image_sigma_map_cast_image _ _ (h₁₂.embLeft_embLeft h h'),
      Generators.image_sigma_map_cast_image _ _ (h₁₂.embRight_embRight h h₂₃ h'),
      Generators.image_sigma_map_cast_image _ _ (h₁₂.embLeft_embRight h h₂₃ h'),
      Generators.image_sigma_map_cast_image _ _ fun _ ↦ rfl]

/-- A product of strata with a face of the first one is a face of a product of strata
[Pardon2016, Definition 7.1.7]. -/
theorem prod_face_left (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂)
    (hf : t.IsFace j t') (s₁ : Stratum t₁') (s₂ : Stratum t₂) :
    prod h (s₁.face h₁) s₂ = (prod h' s₁ s₂).face hf := by
  refine ext_of_vertices_cuts ?_ ?_
  · simp only [vertices_prod, vertices_face, Set.image_union, Set.image_image,
      h₁.emb_embLeft_of_isFace_left h h' hf, h₁.emb_embRight_of_isFace_left h h' hf]
  · rw [cuts_prod, cuts_face, cuts_face, cuts_prod, Set.image_union,
      Generators.image_sigma_map_cast_image _ _ fun _ ↦ rfl,
      Generators.image_sigma_map_cast_image _ _ (h₁.emb_embLeft_of_isFace_left h h' hf),
      Generators.image_sigma_map_cast_image _ _ (h₁.emb_embRight_of_isFace_left h h' hf)]

/-- A product of strata with a face of the second one is a face of a product of strata
[Pardon2016, Definition 7.1.7]. -/
theorem prod_face_right (h₂ : t₂.IsFace j t₂') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂')
    (hf : t.IsFace (t₁.n + j) t') (s₁ : Stratum t₁) (s₂ : Stratum t₂') :
    prod h s₁ (s₂.face h₂) = (prod h' s₁ s₂).face hf := by
  refine ext_of_vertices_cuts ?_ ?_
  · simp only [vertices_prod, vertices_face, Set.image_union, Set.image_image,
      h₂.emb_embLeft_of_isFace_right h h' hf, h₂.emb_embRight_of_isFace_right h h' hf]
  · rw [cuts_prod, cuts_face, cuts_face, cuts_prod, Set.image_union,
      Generators.image_sigma_map_cast_image _ _ fun _ ↦ rfl,
      Generators.image_sigma_map_cast_image _ _ (h₂.emb_embRight_of_isFace_right h h' hf),
      Generators.image_sigma_map_cast_image _ _ (h₂.emb_embLeft_of_isFace_right h h' hf)]

end Stratum

end SymplecticGeometry

end
