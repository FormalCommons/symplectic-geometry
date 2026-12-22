/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Matrix
public import Mathlib.Analysis.Convex.Side
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.AffineSpace.Matrix
import TauCeti.LinearAlgebra.AffineSpace.Independent
import SymplecticGeometry.Analysis.Convex.Side

/-!
# The sign comparing two ordered simplices with the same affine span

Let `p q : ι → P` be affinely independent families of points of an affine space over a linearly
ordered field, indexed by the same finite type, with the same affine span `S`. Then `p` is an
affine basis of `S` (`AffineIndependent.affineBasisOf`), and the matrix of barycentric coordinates
of the points `q i` with respect to it (`AffineBasis.toMatrix`) is invertible. By the usual
row reduction of a matrix of barycentric coordinates, which this file does not formalize, its
determinant has the sign of the change of basis from the frame `p i -ᵥ p i₀` of the direction of
`S` to the frame `q i -ᵥ q i₀`. The sign of the barycentric determinant,
`SymplecticGeometry.simplexSign k p q : ℤˣ`, is `1` when the ordered simplices `p`
and `q` have the same orientation, and `-1` otherwise.

## Main results

* `SymplecticGeometry.simplexSign_self`, `SymplecticGeometry.simplexSign_comm`,
  `SymplecticGeometry.simplexSign_mul_simplexSign`: the sign is `1` on the diagonal, symmetric and
  multiplicative.
* `SymplecticGeometry.simplexSign_comp_perm_left`, `SymplecticGeometry.simplexSign_comp_perm_right`:
  reordering the vertices of either simplex by a permutation multiplies the sign by the sign of
  the permutation.
* `SymplecticGeometry.simplexSign_cons_cons_eq_neg_one_iff` and
  `SymplecticGeometry.simplexSign_cons_cons_eq_one_iff`: two simplices that share a facet `t` and
  differ in the vertex `a` or `b` opposite to it have sign `-1` exactly when `a` and `b` lie
  strictly on opposite sides of the affine span of `t`, and `1` exactly when strictly on the same
  side.
* `SymplecticGeometry.simplexSign_cons_cons_of_sSameSide`: for simplices with facets `t`, `t'`
  spanning the same affine subspace `Q` and opposite vertices strictly on the same side of `Q`,
  the sign is that of `t` against `t'`.

These are the facts behind the orientation induced on a subdivision in the proof of
[Pardon2016], Lemma 8.7.4. The proof of the exchange across a facet uses Tau Ceti's
`AffineBasis.det_toMatrix_update`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

open Set

namespace AffineIndependent

variable {k V P ι : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- An affinely independent family `p` of points of an affine subspace `S` that spans `S` is an
affine basis of `S`. -/
noncomputable def affineBasisOf {p : ι → P} (hp : AffineIndependent k p) (S : AffineSubspace k P)
    [Nonempty S] (hpS : ∀ i, p i ∈ S) (hspan : affineSpan k (range p) = S) : AffineBasis ι k S :=
  ⟨fun i => ⟨p i, hpS i⟩, AffineIndependent.of_comp S.subtype hp, by
      subst hspan
      have : Nonempty (range p) := by
        obtain ⟨x⟩ := ‹Nonempty (affineSpan k (range p))›
        exact ((affineSpan_nonempty (k := k)).1 ⟨(x : P), x.property⟩).to_subtype
      convert affineSpan_coe_preimage_eq_top (k := k) (range p)
      ext x
      simp only [mem_range, mem_preimage]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← hy]⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩⟩

@[simp]
theorem coe_affineBasisOf {p : ι → P} (hp : AffineIndependent k p) (S : AffineSubspace k P)
    [Nonempty S] (hpS : ∀ i, p i ∈ S) (hspan : affineSpan k (range p) = S) :
    ⇑(hp.affineBasisOf S hpS hspan) = fun i => ⟨p i, hpS i⟩ :=
  (rfl)

end AffineIndependent

namespace AffineBasis

variable {k V P ι ι' : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The points of an affine basis of an affine subspace `S` span `S`. -/
theorem affineSpan_range_coe {S : AffineSubspace k P} [Nonempty S] (b : AffineBasis ι k S) :
    affineSpan k (range fun i => (b i : P)) = S := by
  rw [show (fun i => (b i : P)) = S.subtype ∘ b from rfl, range_comp, ← AffineSubspace.map_span,
    b.tot]
  ext x
  exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩

/-- The barycentric coordinates of a family `q` with respect to an affine basis `b` are those of
`q` with respect to another affine basis `b₂`, multiplied by the matrix of the coordinates of
`b₂` with respect to `b`. -/
theorem toMatrix_mul_toMatrix_eq_toMatrix [Fintype ι'] (b : AffineBasis ι k P)
    (b₂ : AffineBasis ι' k P) {κ : Type*} (q : κ → P) :
    b₂.toMatrix q * b.toMatrix b₂ = b.toMatrix q := by
  ext l m
  exact congr_fun (b.toMatrix_vecMul_coords b₂ (q l)) m

/-- Let `b` be an affine basis of an affine subspace `S`, indexed by `Fin (n + 2)`, and `bt` one
of an affine subspace `Q`, whose points are those of `b` at the indices `j.succ`. A point `y`
of `S` that lies in `Q` has barycentric coordinate `0` at the index `0` with respect to `b`,
and its other coordinates are those with respect to `bt`. -/
theorem coord_zero_eq_zero_and_coord_succ_eq {n : ℕ} {S Q : AffineSubspace k P} [Nonempty S]
    [Nonempty Q]
    (b : AffineBasis (Fin (n + 2)) k S) (bt : AffineBasis (Fin (n + 1)) k Q)
    (hbt : ∀ j, (bt j : P) = b j.succ) {y : P} (hyS : y ∈ S) (hyQ : y ∈ Q) :
    b.coord 0 ⟨y, hyS⟩ = 0 ∧ ∀ j, b.coord j.succ ⟨y, hyS⟩ = bt.coord j ⟨y, hyQ⟩ := by
  set c := fun j => bt.coord j ⟨y, hyQ⟩
  have hc : ∑ j, c j = 1 := bt.sum_coord_apply_eq_one _
  set s := (Finset.univ : Finset (Fin (n + 1))).map (Fin.succEmb (n + 1))
  set w : Fin (n + 2) → k := Fin.cons 0 c
  have hw : s.sum w = 1 := by simp [s, w, Finset.sum_map, hc]
  have hy : (⟨y, hyS⟩ : S) = s.affineCombination k b w := by
    apply Subtype.ext
    have h₁ := Finset.map_affineCombination s (⇑b) w hw S.subtype
    have h₂ := Finset.map_affineCombination Finset.univ (⇑bt) c hc Q.subtype
    rw [affineCombination_coord_eq_self] at h₂
    simp only [AffineSubspace.subtype_apply] at h₁ h₂
    have e₁ : (Q.subtype ∘ bt) = (S.subtype ∘ b) ∘ Fin.succEmb (n + 1) :=
      funext fun j => by simp [hbt]
    have e₂ : c = w ∘ Fin.succEmb (n + 1) := funext fun j => by simp [w]
    rw [e₁, e₂, ← Finset.affineCombination_map, ← h₁] at h₂
    exact h₂
  refine ⟨?_, fun j => ?_⟩
  · rw [hy, b.coord_apply_combination_of_notMem (by simp [s]) hw]
  · rw [hy, b.coord_apply_combination_of_mem (by simp [s]) hw]
    simp [w, c]

end AffineBasis

variable {k V P ι : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [AddCommGroup V]
  [Module k V] [AddTorsor V P]

namespace SymplecticGeometry

open scoped Classical in
variable (k) in
/-- The sign comparing two ordered simplices `p` and `q` with the same affine span: the sign of the
determinant of the matrix of barycentric coordinates of the points `q i` with respect to the
affine basis `p` of their affine span. It is `1` when `p` is not affinely independent, `ι` is
empty, or some `q i` lies outside the affine span of `p`. -/
noncomputable def simplexSign [Fintype ι] [DecidableEq ι] (p q : ι → P) : ℤˣ :=
  if h : Nonempty ι ∧ AffineIndependent k p ∧ ∀ i, q i ∈ affineSpan k (range p) then
    haveI := h.1
    if 0 < ((h.2.1.affineBasisOf (affineSpan k (range p))
      (fun i => subset_affineSpan k _ (mem_range_self i)) rfl).toMatrix
        fun i => (⟨q i, h.2.2 i⟩ : affineSpan k (range p))).det then 1 else -1
  else 1

variable [Fintype ι] [DecidableEq ι]

omit [IsStrictOrderedRing k] in
/-- The sign `simplexSign k p q`, computed in an affine basis `b` of an affine subspace `S` whose
points are those of `p`. -/
theorem simplexSign_eq_of_affineBasis {p q : ι → P} {S : AffineSubspace k P} [Nonempty S]
    (b : AffineBasis ι k S) (hb : ∀ i, (b i : P) = p i) (hq : ∀ i, q i ∈ S) :
    simplexSign k p q =
      if 0 < (b.toMatrix fun i => (⟨q i, hq i⟩ : S)).det then 1 else -1 := by
  have hbp : (fun i => (b i : P)) = p := funext hb
  have hS := b.affineSpan_range_coe
  rw [hbp] at hS
  subst hS
  have hp : AffineIndependent k p := by
    have := b.ind.map' _ (AffineSubspace.subtype_injective _)
    rwa [← hbp]
  have h : Nonempty ι ∧ AffineIndependent k p ∧ ∀ i, q i ∈ affineSpan k (range p) :=
    ⟨b.nonempty, hp, hq⟩
  rw [simplexSign, dite_eq_left_of_eq_true (eq_true h)]
  have : hp.affineBasisOf (affineSpan k (range p))
      (fun i => subset_affineSpan k _ (mem_range_self i)) rfl = b :=
    DFunLike.ext _ _ fun i => Subtype.ext (by simp [hb])
  simp only [this]

private theorem ite_pos_mul {d e : k} (hd : d ≠ 0) (he : e ≠ 0) :
    (if 0 < d * e then (1 : ℤˣ) else -1) =
      (if 0 < d then 1 else -1) * (if 0 < e then 1 else -1) := by
  rcases hd.lt_or_gt with hd | hd <;> rcases he.lt_or_gt with he | he <;>
    simp [mul_pos_iff, hd, he, hd.not_gt, he.not_gt]

/-- The sign of a simplex against itself is `1`. -/
@[simp]
theorem simplexSign_self (p : ι → P) : simplexSign k p p = 1 := by
  by_cases h : Nonempty ι ∧ AffineIndependent k p
  · obtain ⟨_, hp⟩ := h
    have hpS : ∀ i, p i ∈ affineSpan k (range p) :=
      fun i => subset_affineSpan k _ (mem_range_self i)
    rw [simplexSign_eq_of_affineBasis (p := p) (hp.affineBasisOf _ hpS rfl) (fun _ => rfl) hpS]
    have : (fun i => (⟨p i, hpS i⟩ : affineSpan k (range p))) = hp.affineBasisOf _ hpS rfl := rfl
    rw [this, AffineBasis.toMatrix_self, Matrix.det_one]
    simp
  · rw [simplexSign, dite_eq_right_of_eq_false (eq_false fun h' => h ⟨h'.1, h'.2.1⟩)]

/-- The sign is multiplicative: for three affinely independent families with the same affine
span, the sign of `p` against `q` times that of `q` against `r` is that of `p` against `r`. -/
theorem simplexSign_mul_simplexSign {p q r : ι → P} (hp : AffineIndependent k p)
    (hq : AffineIndependent k q) (hr : AffineIndependent k r)
    (hpq : affineSpan k (range p) = affineSpan k (range q))
    (hqr : affineSpan k (range q) = affineSpan k (range r)) :
    simplexSign k p q * simplexSign k q r = simplexSign k p r := by
  cases isEmpty_or_nonempty ι
  · simp [simplexSign, not_nonempty_iff.2 ‹_›]
  set S := affineSpan k (range p)
  have hpS : ∀ i, p i ∈ S := fun i => subset_affineSpan k _ (mem_range_self i)
  have hqS : ∀ i, q i ∈ S := fun i => hpq ▸ subset_affineSpan k _ (mem_range_self i)
  have hrS : ∀ i, r i ∈ S := fun i => hpq ▸ hqr ▸ subset_affineSpan k _ (mem_range_self i)
  let bp := hp.affineBasisOf S hpS rfl
  let bq := hq.affineBasisOf S hqS hpq.symm
  let br := hr.affineBasisOf S hrS (hqr.symm.trans hpq.symm)
  rw [simplexSign_eq_of_affineBasis (p := p) bp (fun _ => rfl) hqS,
    simplexSign_eq_of_affineBasis (p := q) bq (fun _ => rfl) hrS,
    simplexSign_eq_of_affineBasis (p := p) bp (fun _ => rfl) hrS]
  have e₁ : (fun i => (⟨q i, hqS i⟩ : S)) = bq := rfl
  have e₂ : (fun i => (⟨r i, hrS i⟩ : S)) = br := rfl
  rw [e₁, e₂, ← bp.toMatrix_mul_toMatrix_eq_toMatrix bq (⇑br), Matrix.det_mul,
    mul_comm (bq.toMatrix _).det,
    ite_pos_mul ((Matrix.isUnit_iff_isUnit_det _).1 (bp.isUnit_toMatrix bq)).ne_zero
      ((Matrix.isUnit_iff_isUnit_det _).1 (bq.isUnit_toMatrix br)).ne_zero]

/-- The sign is symmetric. -/
theorem simplexSign_comm {p q : ι → P} (hp : AffineIndependent k p) (hq : AffineIndependent k q)
    (hpq : affineSpan k (range p) = affineSpan k (range q)) :
    simplexSign k q p = simplexSign k p q := by
  have h := simplexSign_mul_simplexSign hp hq hp hpq hpq.symm
  rw [simplexSign_self] at h
  rw [eq_inv_of_mul_eq_one_right h, Int.units_inv_eq_self]

/-- Reordering the vertices of a simplex by a permutation `σ` gives the sign of `σ`. -/
theorem simplexSign_self_comp_perm {p : ι → P} (hp : AffineIndependent k p) (σ : Equiv.Perm ι) :
    simplexSign k p (p ∘ σ) = Equiv.Perm.sign σ := by
  cases isEmpty_or_nonempty ι
  · rw [Subsingleton.elim σ 1, map_one]
    simp [simplexSign, not_nonempty_iff.2 ‹_›]
  set S := affineSpan k (range p)
  have hpS : ∀ i, p i ∈ S := fun i => subset_affineSpan k _ (mem_range_self i)
  let bp := hp.affineBasisOf S hpS rfl
  rw [simplexSign_eq_of_affineBasis (p := p) (q := p ∘ σ) bp (fun _ => rfl) (fun i => hpS (σ i))]
  have hM : (bp.toMatrix fun i => (⟨(p ∘ σ) i, hpS (σ i)⟩ : S)) = σ.permMatrix k := by
    ext i j
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, AffineBasis.toMatrix_apply,
      show (⟨(p ∘ σ) i, hpS (σ i)⟩ : S) = bp (σ i) from rfl, AffineBasis.coord_apply]
    simp [eq_comm]
  rw [hM, Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Reordering the vertices of the first simplex by a permutation `σ` multiplies the sign by the
sign of `σ`. -/
theorem simplexSign_comp_perm_left {p q : ι → P} (hp : AffineIndependent k p)
    (hq : AffineIndependent k q) (hpq : affineSpan k (range p) = affineSpan k (range q))
    (σ : Equiv.Perm ι) :
    simplexSign k (p ∘ σ) q = Equiv.Perm.sign σ * simplexSign k p q := by
  have hpσ : AffineIndependent k (p ∘ σ) := hp.comp_embedding σ.toEmbedding
  have hr : range (p ∘ σ) = range p := σ.surjective.range_comp p
  rw [← simplexSign_mul_simplexSign hpσ hp hq (by rw [hr]) hpq,
    simplexSign_comm hp hpσ (by rw [hr]), simplexSign_self_comp_perm hp]

/-- Reordering the vertices of the second simplex by a permutation `σ` multiplies the sign by the
sign of `σ`. -/
theorem simplexSign_comp_perm_right {p q : ι → P} (hp : AffineIndependent k p)
    (hq : AffineIndependent k q) (hpq : affineSpan k (range p) = affineSpan k (range q))
    (σ : Equiv.Perm ι) :
    simplexSign k p (q ∘ σ) = simplexSign k p q * Equiv.Perm.sign σ := by
  have hqσ : AffineIndependent k (q ∘ σ) := hq.comp_embedding σ.toEmbedding
  have hr : range (q ∘ σ) = range q := σ.surjective.range_comp q
  rw [← simplexSign_mul_simplexSign hp hq hqσ hpq (by rw [hr]), simplexSign_self_comp_perm hq]

section Facet

variable {n : ℕ}

/-- The core of the exchange across a facet: the barycentric coordinate `r` of `b` at the vertex
`a`, with respect to `Fin.cons a t`, is nonzero, gives the sign, and its sign gives the side of
the affine span of `t` on which `b` lies. -/
private theorem exists_simplexSign_cons_cons {t : Fin (n + 1) → P} {a b : P}
    (ha : AffineIndependent k (Fin.cons a t : Fin (n + 2) → P))
    (hb : AffineIndependent k (Fin.cons b t : Fin (n + 2) → P))
    (hab : affineSpan k (range (Fin.cons a t : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons b t : Fin (n + 2) → P))) :
    ∃ r : k, r ≠ 0 ∧ simplexSign k (Fin.cons a t) (Fin.cons b t) = (if 0 < r then 1 else -1) ∧
      (0 < r → (affineSpan k (range t)).SSameSide b a) ∧
      (r < 0 → (affineSpan k (range t)).SOppSide b a) := by
  set S := affineSpan k (range (Fin.cons a t : Fin (n + 2) → P))
  set Q := affineSpan k (range t)
  obtain ⟨ht, haQ⟩ := TauCeti.affineIndependent_fin_cons.1 ha
  have hpS : ∀ i, (Fin.cons a t : Fin (n + 2) → P) i ∈ S :=
    fun i => subset_affineSpan k _ (mem_range_self i)
  have hqS : ∀ i, (Fin.cons b t : Fin (n + 2) → P) i ∈ S :=
    fun i => hab ▸ subset_affineSpan k _ (mem_range_self i)
  have htQ : ∀ j, t j ∈ Q := fun j => subset_affineSpan k _ (mem_range_self j)
  let B := ha.affineBasisOf S hpS rfl
  let Bb := hb.affineBasisOf S hqS hab.symm
  let bt := ht.affineBasisOf Q htQ rfl
  have hbS : b ∈ S := by simpa using hqS 0
  have hq : (fun i => (⟨(Fin.cons b t : Fin (n + 2) → P) i, hqS i⟩ : S)) =
      Function.update B 0 ⟨b, hbS⟩ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [B]
  set r := B.coord 0 ⟨b, hbS⟩
  have hdet : (B.toMatrix fun i => (⟨(Fin.cons b t : Fin (n + 2) → P) i, hqS i⟩ : S)).det = r := by
    rw [hq, AffineBasis.det_toMatrix_update, AffineBasis.toMatrix_self, Matrix.det_one, one_mul]
  have hr0 : r ≠ 0 := by
    rw [← hdet]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (B.isUnit_toMatrix Bb)).ne_zero
  -- write `b` as `r' • (a -ᵥ t 0) +ᵥ p₀` with `p₀ ∈ Q`, and identify `r'` with `r`
  have hbins : b ∈ affineSpan k (insert a (Q : Set P)) := by
    have : S ≤ affineSpan k (insert a (Q : Set P)) := by
      rw [affineSpan_insert_affineSpan]
      exact affineSpan_mono k (by rw [Fin.range_cons])
    exact this hbS
  obtain ⟨r', p₀, hp₀, hbr⟩ := (AffineSubspace.mem_affineSpan_insert_iff (htQ 0) a b).1 hbins
  have hp₀S : p₀ ∈ S :=
    affineSpan_mono k (by rw [Fin.range_cons]; exact subset_insert _ _) hp₀
  have hrr : r = r' := by
    have hsub : (⟨b, hbS⟩ : S) = r' • ((B 0 : S) -ᵥ B (Fin.succ 0)) +ᵥ (⟨p₀, hp₀S⟩ : S) := by
      apply Subtype.ext
      simp [B, hbr]
    have h₀ := (B.coord_zero_eq_zero_and_coord_succ_eq bt (fun _ => rfl) hp₀S hp₀).1
    have h₁ : B.coord 0 (B (Fin.succ 0)) = 0 := B.coord_apply_ne (Fin.succ_ne_zero 0).symm
    simp only [r, hsub, AffineMap.map_vadd, AffineMap.linear_apply_vsub, B.coord_apply_eq, h₁, h₀,
      vsub_eq_sub, vadd_eq_add, map_smul, smul_eq_mul]
    simp
  refine ⟨r, hr0, ?_, fun hr => ?_, fun hr => ?_⟩
  · rw [simplexSign_eq_of_affineBasis (p := Fin.cons a t) B (fun _ => rfl) hqS, hdet]
  · rw [hbr]
    exact AffineSubspace.sSameSide_smul_vsub_vadd_left haQ (htQ 0) hp₀ (hrr ▸ hr)
  · rw [hbr]
    exact AffineSubspace.sOppSide_smul_vsub_vadd_left haQ (htQ 0) hp₀ (hrr ▸ hr)

/-- **Exchange across a facet.** Two simplices `Fin.cons a t` and `Fin.cons b t` with the same
affine span, which share the facet `t`, have sign `-1` exactly when `a` and `b` lie strictly on
opposite sides of the affine span of `t`. -/
theorem simplexSign_cons_cons_eq_neg_one_iff {t : Fin (n + 1) → P} {a b : P}
    (ha : AffineIndependent k (Fin.cons a t : Fin (n + 2) → P))
    (hb : AffineIndependent k (Fin.cons b t : Fin (n + 2) → P))
    (hab : affineSpan k (range (Fin.cons a t : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons b t : Fin (n + 2) → P))) :
    simplexSign k (Fin.cons a t) (Fin.cons b t) = -1 ↔ (affineSpan k (range t)).SOppSide a b := by
  obtain ⟨r, hr0, hs, hpos, hneg⟩ := exists_simplexSign_cons_cons ha hb hab
  rw [hs]
  rcases hr0.lt_or_gt with hr | hr
  · simp [hr.not_gt, (hneg hr).symm]
  · simp only [hr, ↓reduceIte]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h.symm (hpos hr).not_sOppSide⟩

/-- **Exchange across a facet.** Two simplices `Fin.cons a t` and `Fin.cons b t` with the same
affine span, which share the facet `t`, have sign `1` exactly when `a` and `b` lie strictly on the
same side of the affine span of `t`. -/
theorem simplexSign_cons_cons_eq_one_iff {t : Fin (n + 1) → P} {a b : P}
    (ha : AffineIndependent k (Fin.cons a t : Fin (n + 2) → P))
    (hb : AffineIndependent k (Fin.cons b t : Fin (n + 2) → P))
    (hab : affineSpan k (range (Fin.cons a t : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons b t : Fin (n + 2) → P))) :
    simplexSign k (Fin.cons a t) (Fin.cons b t) = 1 ↔ (affineSpan k (range t)).SSameSide a b := by
  have hneg := simplexSign_cons_cons_eq_neg_one_iff ha hb hab
  obtain ⟨-, hbQ⟩ := TauCeti.affineIndependent_fin_cons.1 hb
  have hbins : b ∈ affineSpan k (insert a (affineSpan k (range t) : Set P)) := by
    rw [affineSpan_insert_affineSpan, ← Fin.range_cons, hab]
    exact subset_affineSpan k _ ⟨0, rfl⟩
  have hor := AffineSubspace.sSameSide_or_sOppSide_of_mem_affineSpan_insert
    ⟨t 0, subset_affineSpan k _ (mem_range_self 0)⟩ hbQ hbins
  constructor
  · intro h
    rcases hor with h' | h'
    · exact h'.symm
    · exact absurd (hneg.2 h'.symm) (by rw [h]; decide)
  · intro h
    rcases Int.units_eq_one_or (simplexSign k (Fin.cons a t) (Fin.cons b t)) with h' | h'
    · exact h'
    · exact absurd (hneg.1 h') h.not_sOppSide

omit [IsStrictOrderedRing k] in
/-- Two simplices with the same apex `a` over facets `t` and `t'` with the same affine span have
the sign of `t` against `t'`. -/
private theorem simplexSign_cons_cons_same {t t' : Fin (n + 1) → P} {a : P}
    (ha : AffineIndependent k (Fin.cons a t : Fin (n + 2) → P))
    (htt' : affineSpan k (range t) = affineSpan k (range t')) :
    simplexSign k (Fin.cons a t) (Fin.cons a t') = simplexSign k t t' := by
  set S := affineSpan k (range (Fin.cons a t : Fin (n + 2) → P))
  set Q := affineSpan k (range t)
  obtain ⟨ht, -⟩ := TauCeti.affineIndependent_fin_cons.1 ha
  have hpS : ∀ i, (Fin.cons a t : Fin (n + 2) → P) i ∈ S :=
    fun i => subset_affineSpan k _ (mem_range_self i)
  have htQ : ∀ j, t j ∈ Q := fun j => subset_affineSpan k _ (mem_range_self j)
  have ht'Q : ∀ j, t' j ∈ Q := fun j => htt' ▸ subset_affineSpan k _ (mem_range_self j)
  have hQS : Q ≤ S := affineSpan_mono k (by rw [Fin.range_cons]; exact subset_insert _ _)
  have hqS : ∀ i, (Fin.cons a t' : Fin (n + 2) → P) i ∈ S :=
    fun i => Fin.cases (hpS 0) (fun j => hQS (ht'Q j)) i
  let B := ha.affineBasisOf S hpS rfl
  let bt := ht.affineBasisOf Q htQ rfl
  rw [simplexSign_eq_of_affineBasis (p := Fin.cons a t) B (fun _ => rfl) hqS,
    simplexSign_eq_of_affineBasis (p := t) bt (fun _ => rfl) ht'Q, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have h₀₀ : B.toMatrix (fun i => (⟨(Fin.cons a t' : Fin (n + 2) → P) i, hqS i⟩ : S)) 0 0 = 1 :=
      B.coord_apply_eq 0
    have hsub : (B.toMatrix fun i => (⟨(Fin.cons a t' : Fin (n + 2) → P) i, hqS i⟩ : S)).submatrix
        Fin.succ (Fin.succAbove 0) = bt.toMatrix fun i => (⟨t' i, ht'Q i⟩ : Q) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, AffineBasis.toMatrix_apply]
      exact (B.coord_zero_eq_zero_and_coord_succ_eq bt (fun _ => rfl) (hqS i.succ) (ht'Q i)).2 j
    rw [h₀₀, hsub, Fin.val_zero, pow_zero, one_mul, one_mul]
  · intro j _
    have : B.toMatrix (fun i => (⟨(Fin.cons a t' : Fin (n + 2) → P) i, hqS i⟩ : S)) 0 j.succ =
        0 :=
      B.coord_apply_ne (i := j.succ) (j := 0) (Fin.succ_ne_zero j)
    rw [this, mul_zero, zero_mul]

/-- **Restriction to a facet.** Let `t` and `t'` be families with the same affine span `Q`, and
let `a` and `a'` lie strictly on the same side of `Q`. If `Fin.cons a t` and `Fin.cons a' t'` are
affinely independent with the same affine span, then their sign is the sign of `t` against `t'`. -/
theorem simplexSign_cons_cons_of_sSameSide {t t' : Fin (n + 1) → P} {a a' : P}
    (ha : AffineIndependent k (Fin.cons a t : Fin (n + 2) → P))
    (ha' : AffineIndependent k (Fin.cons a' t' : Fin (n + 2) → P))
    (hspan : affineSpan k (range (Fin.cons a t : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons a' t' : Fin (n + 2) → P)))
    (htt' : affineSpan k (range t) = affineSpan k (range t'))
    (hside : (affineSpan k (range t)).SSameSide a a') :
    simplexSign k (Fin.cons a t) (Fin.cons a' t') = simplexSign k t t' := by
  obtain ⟨-, haQ⟩ := TauCeti.affineIndependent_fin_cons.1 ha
  obtain ⟨ht', -⟩ := TauCeti.affineIndependent_fin_cons.1 ha'
  have hat' : AffineIndependent k (Fin.cons a t' : Fin (n + 2) → P) :=
    TauCeti.affineIndependent_fin_cons.2 ⟨ht', htt' ▸ haQ⟩
  have hspan₁ : affineSpan k (range (Fin.cons a t : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons a t' : Fin (n + 2) → P)) := by
    rw [Fin.range_cons, Fin.range_cons, ← affineSpan_insert_affineSpan, htt',
      affineSpan_insert_affineSpan]
  have hside' : (affineSpan k (range t')).SSameSide a a' := htt' ▸ hside
  have hspan₂ : affineSpan k (range (Fin.cons a t' : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons a' t' : Fin (n + 2) → P)) := hspan₁.symm.trans hspan
  rw [← simplexSign_mul_simplexSign ha hat' ha' hspan₁ hspan₂,
    simplexSign_cons_cons_same ha htt', (simplexSign_cons_cons_eq_one_iff hat' ha' hspan₂).2
      hside', mul_one]

end Facet

end SymplecticGeometry

end
