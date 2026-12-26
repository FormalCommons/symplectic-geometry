/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Matrix
public import Mathlib.Analysis.Convex.Side
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.AffineSpace.Restrict
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.AffineSpace.Basis
import TauCeti.LinearAlgebra.AffineSpace.Matrix
import TauCeti.LinearAlgebra.AffineSpace.Independent
import SymplecticGeometry.Analysis.Convex.Side
import SymplecticGeometry.Data.Fin.Tuple.RemoveNth
import SymplecticGeometry.LinearAlgebra.AffineSpace.Basis
import SymplecticGeometry.LinearAlgebra.AffineSpace.Independent
import SymplecticGeometry.LinearAlgebra.AffineSpace.Matrix
public import SymplecticGeometry.Data.Finset.Sort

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
and `q` have the same orientation, and `-1` otherwise. Outside this setting it is a junk value:
`-1` when `p` is affinely independent, every `q i` lies in its affine span and `q` is affinely
dependent (the determinant is then `0`), and `1` when `ι` is empty, `p` is affinely dependent, or
some `q i` lies outside the affine span of `p`.

## Main results

* `SymplecticGeometry.simplexSign_self`, `SymplecticGeometry.simplexSign_comm`,
  `SymplecticGeometry.simplexSign_mul_simplexSign`: the sign is `1` on the diagonal, symmetric and
  multiplicative.
* `SymplecticGeometry.simplexSign_comp_perm_left`, `SymplecticGeometry.simplexSign_comp_perm_right`:
  reordering the vertices of either simplex by a permutation multiplies the sign by the sign of
  the permutation.
* `SymplecticGeometry.simplexSign_map`: the sign is invariant under an injective affine map.
* `SymplecticGeometry.simplexSign_cons_cons_eq_neg_one_iff` and
  `SymplecticGeometry.simplexSign_cons_cons_eq_one_iff`: two simplices that share a facet `t` and
  differ in the vertex `a` or `b` opposite to it have sign `-1` exactly when `a` and `b` lie
  strictly on opposite sides of the affine span of `t`, and `1` exactly when strictly on the same
  side.
* `SymplecticGeometry.simplexSign_cons_cons_of_affineSpan_eq`: two simplices with a common apex
  over facets `t`, `t'` with the same affine span have the sign of `t` against `t'`.
* `SymplecticGeometry.simplexSign_cons_cons_of_sSameSide`: for simplices with facets `t`, `t'`
  spanning the same affine subspace `Q` and opposite vertices strictly on the same side of `Q`,
  the sign is that of `t` against `t'`.
* `SymplecticGeometry.neg_one_pow_mul_simplexSign_orderEmbOfFin_eq`: the same for finite sets of
  vertices listed in increasing order, where removing the `i`-th and the `j`-th vertex gives the
  facets: the signs then differ by `(-1) ^ i` and `(-1) ^ j`, the coefficients of the facets in
  the ordered boundaries.
* `SymplecticGeometry.simplexSign_cons_removeNth_left`,
  `SymplecticGeometry.simplexSign_cons_removeNth_right`: moving the vertex `i` of either simplex to
  the front multiplies the sign by `(-1) ^ i`.
* `SymplecticGeometry.neg_one_pow_mul_simplexSign_eq_neg_of_sOppSide` and
  `SymplecticGeometry.neg_one_pow_mul_simplexSign_orderEmbOfFin_eq_neg_of_sOppSide`: if two
  simplices share a facet, which they leave by removing their vertices `i` and `i'`, and these
  vertices lie strictly on opposite sides of it, then their signs against a third simplex,
  weighted by `(-1) ^ i` and `(-1) ^ i'`, are opposite. So the facet's coefficients in the two
  boundaries cancel when each simplex is oriented by its sign. The second form lists the vertices
  of finsets of a linear order in increasing order.

These are the facts behind the orientation induced on a subdivision in the proof of
[Pardon2016], Lemma 8.7.7. The proof of the exchange across a facet uses Tau Ceti's
`AffineBasis.det_toMatrix_update`, and reads off the side of the facet from Mathlib's
`Affine.Simplex.sSameSide_affineSpan_faceOpposite_point_left_iff` and
`Affine.Simplex.sOppSide_affineSpan_faceOpposite_point_left_iff`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

open Set

variable {k V P ι : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [AddCommGroup V]
  [Module k V] [AddTorsor V P]

namespace SymplecticGeometry

open scoped Classical in
variable (k) in
/-- The sign comparing two ordered simplices `p` and `q` with the same affine span: `1` when the
determinant of the matrix of barycentric coordinates of the points `q i` with respect to the
affine basis `p` of their affine span is positive, and `-1` when it is not. So it is `-1` also when
`p` is affinely independent and every `q i` lies in the affine span of `p` but `q` is affinely
dependent, since the determinant is then `0`. It is `1` when `p` is not affinely independent, `ι`
is empty, or some `q i` lies outside the affine span of `p`. -/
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
    rw [simplexSign_eq_of_affineBasis (p := p) (hp.affineBasisOf _ hpS rfl) (fun _ => by simp) hpS]
    have : (fun i => (⟨p i, hpS i⟩ : affineSpan k (range p))) = hp.affineBasisOf _ hpS rfl :=
      (hp.coe_affineBasisOf _ hpS rfl).symm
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
  rw [simplexSign_eq_of_affineBasis (p := p) bp (fun _ => by simp [bp]) hqS,
    simplexSign_eq_of_affineBasis (p := q) bq (fun _ => by simp [bq]) hrS,
    simplexSign_eq_of_affineBasis (p := p) bp (fun _ => by simp [bp]) hrS]
  have e₁ : (fun i => (⟨q i, hqS i⟩ : S)) = bq := by simp [bq]
  have e₂ : (fun i => (⟨r i, hrS i⟩ : S)) = br := by simp [br]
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
  rw [simplexSign_eq_of_affineBasis (p := p) (q := p ∘ σ) bp (fun _ => by simp [bp])
    (fun i => hpS (σ i))]
  have hM : (bp.toMatrix fun i => (⟨(p ∘ σ) i, hpS (σ i)⟩ : S)) = σ.permMatrix k := by
    ext i j
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, AffineBasis.toMatrix_apply,
      show (⟨(p ∘ σ) i, hpS (σ i)⟩ : S) = bp (σ i) by simp [bp], AffineBasis.coord_apply]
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

omit [IsStrictOrderedRing k] in
/-- The sign is invariant under an injective affine map: the images of `p` and `q` under `f` have
the sign of `p` against `q`. -/
theorem simplexSign_map {V₂ P₂ : Type*} [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]
    (f : P →ᵃ[k] P₂) (hf : Function.Injective f) (p q : ι → P) :
    simplexSign k (f ∘ p) (f ∘ q) = simplexSign k p q := by
  have hmem : ∀ x, f x ∈ affineSpan k (range (f ∘ p)) ↔ x ∈ affineSpan k (range p) := fun x => by
    rw [range_comp, ← AffineSubspace.map_span, AffineSubspace.mem_map_iff_mem_of_injective hf]
  by_cases h : Nonempty ι ∧ AffineIndependent k p ∧ ∀ i, q i ∈ affineSpan k (range p)
  · obtain ⟨_, hp, hq⟩ := h
    have hpS : ∀ i, p i ∈ affineSpan k (range p) :=
      fun i => subset_affineSpan k _ (mem_range_self i)
    have hfpS : ∀ i, (f ∘ p) i ∈ affineSpan k (range (f ∘ p)) :=
      fun i => subset_affineSpan k _ (mem_range_self i)
    let b := hp.affineBasisOf _ hpS rfl
    let b' := (hp.map' f hf).affineBasisOf _ hfpS rfl
    rw [simplexSign_eq_of_affineBasis b (fun _ => by simp [b]) hq,
      simplexSign_eq_of_affineBasis (p := f ∘ p) (q := f ∘ q) b' (fun _ => by simp [b'])
        fun i => (hmem _).mpr (hq i)]
    congr 3
    ext i j
    have hspan : (affineSpan k (range p)).map f = affineSpan k (range (f ∘ p)) := by
      rw [AffineSubspace.map_span, range_comp]
    rw [AffineBasis.toMatrix_apply, AffineBasis.toMatrix_apply]
    exact b.coord_apply_of_forall_apply_eq b' (f := f.restrict hspan.le)
      (fun _ => Subtype.ext (by simp [b, b', AffineMap.restrict_coe_apply])) j ⟨q i, hq i⟩
  · have h' : ¬(Nonempty ι ∧ AffineIndependent k (f ∘ p) ∧
        ∀ i, (f ∘ q) i ∈ affineSpan k (range (f ∘ p))) := fun ⟨hι, hp, hq⟩ =>
      h ⟨hι, hp.of_comp f, fun i => (hmem _).mp (hq i)⟩
    simp only [simplexSign, h, h', ↓reduceDIte]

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
      ((affineSpan k (range t)).SSameSide a b ↔ 0 < r) ∧
      ((affineSpan k (range t)).SOppSide a b ↔ r < 0) := by
  set S := affineSpan k (range (Fin.cons a t : Fin (n + 2) → P))
  have hpS : ∀ i, (Fin.cons a t : Fin (n + 2) → P) i ∈ S :=
    fun i => subset_affineSpan k _ (mem_range_self i)
  have hqS : ∀ i, (Fin.cons b t : Fin (n + 2) → P) i ∈ S :=
    fun i => hab ▸ subset_affineSpan k _ (mem_range_self i)
  let B := ha.affineBasisOf S hpS rfl
  let Bb := hb.affineBasisOf S hqS hab.symm
  have hbS : b ∈ S := by simpa using hqS 0
  have hq : (fun i => (⟨(Fin.cons b t : Fin (n + 2) → P) i, hqS i⟩ : S)) =
      Function.update B 0 ⟨b, hbS⟩ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [B]
  set r := B.coord 0 ⟨b, hbS⟩
  have hdet : (B.toMatrix fun i => (⟨(Fin.cons b t : Fin (n + 2) → P) i, hqS i⟩ : S)).det = r := by
    rw [hq, AffineBasis.det_toMatrix_update, AffineBasis.toMatrix_self, Matrix.det_one, one_mul]
  -- the side of the facet on which `b` lies, through Mathlib's faces of a simplex
  let s : Affine.Simplex k P (n + 1) := ⟨Fin.cons a t, ha⟩
  have hface : range (s.faceOpposite 0).points = range t := by
    rw [Affine.Simplex.range_faceOpposite_points]
    ext x
    simp [s, Fin.exists_fin_succ]
  have hw := B.sum_coord_apply_eq_one ⟨b, hbS⟩
  have hb' : b = Finset.univ.affineCombination k s.points fun i => B.coord i ⟨b, hbS⟩ := by
    have h := Finset.map_affineCombination Finset.univ (⇑B) _ hw S.subtype
    rw [B.affineCombination_coord_eq_self] at h
    rw [show s.points = S.subtype ∘ B from funext fun i => by simp [s, B]]
    exact h
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · have hBb : (fun i => (⟨(Fin.cons b t : Fin (n + 2) → P) i, hqS i⟩ : S)) = ⇑Bb := by
      simp [Bb]
    rw [← hdet, hBb]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (B.isUnit_toMatrix Bb)).ne_zero
  · rw [simplexSign_eq_of_affineBasis (p := Fin.cons a t) B (fun _ => by simp [B]) hqS, hdet]
  · have h := s.sSameSide_affineSpan_faceOpposite_point_left_iff hw (i := 0)
    rw [hface, ← hb'] at h
    simpa [s] using h
  · have h := s.sOppSide_affineSpan_faceOpposite_point_left_iff hw (i := 0)
    rw [hface, ← hb'] at h
    simpa [s] using h

/-- **Exchange across a facet.** Two simplices `Fin.cons a t` and `Fin.cons b t` with the same
affine span, which share the facet `t`, have sign `-1` exactly when `a` and `b` lie strictly on
opposite sides of the affine span of `t`. -/
theorem simplexSign_cons_cons_eq_neg_one_iff {t : Fin (n + 1) → P} {a b : P}
    (ha : AffineIndependent k (Fin.cons a t : Fin (n + 2) → P))
    (hb : AffineIndependent k (Fin.cons b t : Fin (n + 2) → P))
    (hab : affineSpan k (range (Fin.cons a t : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons b t : Fin (n + 2) → P))) :
    simplexSign k (Fin.cons a t) (Fin.cons b t) = -1 ↔ (affineSpan k (range t)).SOppSide a b := by
  obtain ⟨r, hr0, hs, -, hopp⟩ := exists_simplexSign_cons_cons ha hb hab
  rw [hs, hopp]
  rcases hr0.lt_or_gt with hr | hr <;> simp [hr, hr.not_gt]

/-- **Exchange across a facet.** Two simplices `Fin.cons a t` and `Fin.cons b t` with the same
affine span, which share the facet `t`, have sign `1` exactly when `a` and `b` lie strictly on the
same side of the affine span of `t`. -/
theorem simplexSign_cons_cons_eq_one_iff {t : Fin (n + 1) → P} {a b : P}
    (ha : AffineIndependent k (Fin.cons a t : Fin (n + 2) → P))
    (hb : AffineIndependent k (Fin.cons b t : Fin (n + 2) → P))
    (hab : affineSpan k (range (Fin.cons a t : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons b t : Fin (n + 2) → P))) :
    simplexSign k (Fin.cons a t) (Fin.cons b t) = 1 ↔ (affineSpan k (range t)).SSameSide a b := by
  obtain ⟨r, hr0, hs, hsame, -⟩ := exists_simplexSign_cons_cons ha hb hab
  rw [hs, hsame]
  rcases hr0.lt_or_gt with hr | hr <;> simp [hr, hr.not_gt]

omit [IsStrictOrderedRing k] in
/-- **Common apex.** If `Fin.cons a t` is affinely independent and `t'` has the same affine span as
`t`, then the sign of `Fin.cons a t` against `Fin.cons a t'` is the sign of `t` against `t'`. -/
theorem simplexSign_cons_cons_of_affineSpan_eq {t t' : Fin (n + 1) → P} {a : P}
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
  rw [simplexSign_eq_of_affineBasis (p := Fin.cons a t) B (fun _ => by simp [B]) hqS,
    simplexSign_eq_of_affineBasis (p := t) bt (fun _ => by simp [bt]) ht'Q,
    Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have hB0 : (⟨(Fin.cons a t' : Fin (n + 2) → P) 0, hqS 0⟩ : S) = B 0 := by simp [B]
    have h₀₀ :
        B.toMatrix (fun i => (⟨(Fin.cons a t' : Fin (n + 2) → P) i, hqS i⟩ : S)) 0 0 = 1 := by
      rw [AffineBasis.toMatrix_apply, hB0, B.coord_apply_eq]
    have hsub : (B.toMatrix fun i => (⟨(Fin.cons a t' : Fin (n + 2) → P) i, hqS i⟩ : S)).submatrix
        Fin.succ (Fin.succAbove 0) = bt.toMatrix fun i => (⟨t' i, ht'Q i⟩ : Q) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, AffineBasis.toMatrix_apply]
      exact B.coord_comp_embedding_eq_coord bt (Fin.succEmb _) (fun _ => by simp [B, bt])
        (hqS i.succ) (ht'Q i) j
    rw [h₀₀, hsub, Fin.val_zero, pow_zero, one_mul, one_mul]
  · intro j _
    have hB0 : (⟨(Fin.cons a t' : Fin (n + 2) → P) 0, hqS 0⟩ : S) = B 0 := by simp [B]
    have : B.toMatrix (fun i => (⟨(Fin.cons a t' : Fin (n + 2) → P) i, hqS i⟩ : S)) 0 j.succ =
        0 := by
      rw [AffineBasis.toMatrix_apply, hB0, B.coord_apply_ne (Fin.succ_ne_zero j)]
    rw [this, mul_zero, zero_mul]
/-- **Restriction to a facet.** Let `t` and `t'` be families with the same affine span `Q`, and
let `a` and `a'` lie strictly on the same side of `Q`. If `Fin.cons a t` is affinely independent,
then its sign against `Fin.cons a' t'` is the sign of `t` against `t'`. (Then `Fin.cons a' t'` is
affinely independent too, and has the same affine span as `Fin.cons a t`.) -/
theorem simplexSign_cons_cons_of_sSameSide {t t' : Fin (n + 1) → P} {a a' : P}
    (ha : AffineIndependent k (Fin.cons a t : Fin (n + 2) → P))
    (htt' : affineSpan k (range t) = affineSpan k (range t'))
    (hside : (affineSpan k (range t)).SSameSide a a') :
    simplexSign k (Fin.cons a t) (Fin.cons a' t') = simplexSign k t t' := by
  have hside' : (affineSpan k (range t')).SSameSide a a' := htt' ▸ hside
  have hspan₁ : affineSpan k (range (Fin.cons a t : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons a t' : Fin (n + 2) → P)) := by
    rw [Fin.range_cons, Fin.range_cons, ← affineSpan_insert_affineSpan, htt',
      affineSpan_insert_affineSpan]
  have hspan₂ : affineSpan k (range (Fin.cons a t' : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons a' t' : Fin (n + 2) → P)) := by
    rw [Fin.range_cons, Fin.range_cons, ← affineSpan_insert_affineSpan,
      hside'.affineSpan_insert_eq, affineSpan_insert_affineSpan]
  have hat' := ha.of_affineSpan_range_eq hspan₁
  have ha' := hat'.of_affineSpan_range_eq hspan₂
  rw [← simplexSign_mul_simplexSign ha hat' ha' hspan₁ hspan₂,
    simplexSign_cons_cons_of_affineSpan_eq ha htt',
    (simplexSign_cons_cons_eq_one_iff hat' ha' hspan₂).2 hside', mul_one]

/-- Moving the vertex `p i` of a simplex to the front, and keeping the others in their order,
multiplies its sign against a simplex `q` with the same affine span by `(-1) ^ i`. -/
theorem simplexSign_cons_removeNth_left {p q : Fin (n + 1) → P} (hp : AffineIndependent k p)
    (hq : AffineIndependent k q) (hpq : affineSpan k (range p) = affineSpan k (range q))
    (i : Fin (n + 1)) :
    simplexSign k (Fin.cons (p i) (i.removeNth p)) q = (-1) ^ (i : ℕ) * simplexSign k p q := by
  rw [Fin.cons_removeNth_eq_comp_cycleRange_symm, simplexSign_comp_perm_left hp hq hpq,
    Equiv.Perm.sign_symm, Fin.sign_cycleRange]

/-- Moving the vertex `q i` of the second simplex to the front, and keeping the others in their
order, multiplies the sign of a simplex `p` with the same affine span against it by `(-1) ^ i`. -/
theorem simplexSign_cons_removeNth_right {p q : Fin (n + 1) → P} (hp : AffineIndependent k p)
    (hq : AffineIndependent k q) (hpq : affineSpan k (range p) = affineSpan k (range q))
    (i : Fin (n + 1)) :
    simplexSign k p (Fin.cons (q i) (i.removeNth q)) = (-1) ^ (i : ℕ) * simplexSign k p q := by
  rw [Fin.cons_removeNth_eq_comp_cycleRange_symm, simplexSign_comp_perm_right hp hq hpq,
    Equiv.Perm.sign_symm, Fin.sign_cycleRange, mul_comm]

open Finset in
/-- **Restriction to a facet, for finite sets of vertices.** Let `t` and `σ` be finite sets of
`n + 2` vertices, in linearly ordered types, placed in `P` by `v` and `w`, and listed in increasing
order. Suppose that the listing of `t` is affinely independent, that removing the `i`-th vertex of
`t` and the `j`-th vertex of `σ` leaves facets with the same affine span `Q`, and that the removed
vertices lie strictly on the same side of `Q`. Then the sign of `t` against `σ`, weighted by
`(-1) ^ i`, is the sign of the facet of `t` against that of `σ`, weighted by `(-1) ^ j`. -/
theorem neg_one_pow_mul_simplexSign_orderEmbOfFin_eq {α β : Type*} [LinearOrder α]
    [LinearOrder β] {v : α → P} {w : β → P} {t : Finset α} {σ : Finset β} (ht : #t = n + 2)
    (hσ : #σ = n + 2) (i j : Fin (n + 2))
    (hti : AffineIndependent k (v ∘ t.orderEmbOfFin ht))
    (hfacet : affineSpan k (v '' (t.erase (t.orderEmbOfFin ht i))) =
      affineSpan k (w '' (σ.erase (σ.orderEmbOfFin hσ j))))
    (hside : (affineSpan k (v '' (t.erase (t.orderEmbOfFin ht i)))).SSameSide
      (v (t.orderEmbOfFin ht i)) (w (σ.orderEmbOfFin hσ j))) :
    (-1) ^ (i : ℕ) * simplexSign k (v ∘ t.orderEmbOfFin ht) (w ∘ σ.orderEmbOfFin hσ) =
      (-1) ^ (j : ℕ) * simplexSign k
        (v ∘ (t.erase (t.orderEmbOfFin ht i)).orderEmbOfFin (card_erase_orderEmbOfFin ht i))
        (w ∘ (σ.erase (σ.orderEmbOfFin hσ j)).orderEmbOfFin (card_erase_orderEmbOfFin hσ j)) := by
  have hτ : #(t.erase (t.orderEmbOfFin ht i)) = n + 1 := card_erase_orderEmbOfFin ht i
  have hρ : #(σ.erase (σ.orderEmbOfFin hσ j)) = n + 1 := card_erase_orderEmbOfFin hσ j
  set p := v ∘ t.orderEmbOfFin ht
  set q := w ∘ σ.orderEmbOfFin hσ
  -- the facets, listed in increasing order, are what remains of the two listings
  have hp : i.removeNth p = v ∘ (t.erase (t.orderEmbOfFin ht i)).orderEmbOfFin hτ := by
    rw [← removeNth_orderEmbOfFin ht i hτ]
    exact Fin.removeNth_comp v i _
  have hq : j.removeNth q = w ∘ (σ.erase (σ.orderEmbOfFin hσ j)).orderEmbOfFin hρ := by
    rw [← removeNth_orderEmbOfFin hσ j hρ]
    exact Fin.removeNth_comp w j _
  -- the two simplices span the same affine subspace, since their removed vertices lie on the same
  -- side of the common span of their facets
  have hpi : p i = v (t.orderEmbOfFin ht i) := Function.comp_apply
  have hqj : q j = w (σ.orderEmbOfFin hσ j) := Function.comp_apply
  have hpq : affineSpan k (range p) = affineSpan k (range q) := by
    rw [← Fin.range_cons_removeNth p i, ← Fin.range_cons_removeNth q j, Fin.range_cons,
      Fin.range_cons, hpi, hqj, hp, hq, range_comp, range_comp, range_orderEmbOfFin,
      range_orderEmbOfFin, ← affineSpan_insert_affineSpan, hside.affineSpan_insert_eq, hfacet,
      affineSpan_insert_affineSpan]
  have hσi : AffineIndependent k q := hti.of_affineSpan_range_eq hpq
  have key := simplexSign_cons_cons_of_sSameSide (t' := j.removeNth q) (a' := q j)
    (hti.cons_removeNth i) (by simp only [hp, hq, range_comp, range_orderEmbOfFin, hfacet])
    (by simpa only [hp, p, q, Function.comp_apply, range_comp, range_orderEmbOfFin] using hside)
  rw [simplexSign_cons_removeNth_left hti (hσi.cons_removeNth j)
      (by rw [Fin.range_cons_removeNth, hpq]) i,
    simplexSign_cons_removeNth_right hti hσi hpq j, hp, hq] at key
  rw [← key, mul_left_comm ((-1 : ℤˣ) ^ (i : ℕ)), ← mul_assoc, Int.units_mul_self, one_mul]

/-- **Cancellation across a common facet.** Let `p` be a simplex with the same affine span as a
simplex `q`, and `p'` a family such that removing the vertex `i` of `p` and the vertex `i'` of
`p'` leaves the same facet, listed in the same order, and such that `p i` and `p' i'` lie strictly
on opposite sides of the affine span of that facet. Then the signs of `p` and `p'` against `q`,
weighted by `(-1) ^ i` and `(-1) ^ i'`, are opposite. (Then `p'` is affinely independent too, and
has the same affine span as `q`.) -/
theorem neg_one_pow_mul_simplexSign_eq_neg_of_sOppSide {p p' q : Fin (n + 2) → P}
    {i i' : Fin (n + 2)} (hp : AffineIndependent k p)
    (hq : AffineIndependent k q) (hpq : affineSpan k (range p) = affineSpan k (range q))
    (hface : i.removeNth p = i'.removeNth p')
    (hside : (affineSpan k (range (i.removeNth p))).SOppSide (p i) (p' i')) :
    (-1) ^ (i : ℕ) * simplexSign k p q = -((-1) ^ (i' : ℕ) * simplexSign k p' q) := by
  have hra' : range (Fin.cons (p' i') (i.removeNth p) : Fin (n + 2) → P) = range p' := by
    rw [hface, Fin.range_cons_removeNth]
  -- `p` and `p'` span the same affine subspace, since `p i` and `p' i'` lie on opposite sides of
  -- the span of their common facet
  have hspan : affineSpan k (range (Fin.cons (p i) (i.removeNth p) : Fin (n + 2) → P)) =
      affineSpan k (range (Fin.cons (p' i') (i.removeNth p) : Fin (n + 2) → P)) := by
    rw [Fin.range_cons, Fin.range_cons, ← affineSpan_insert_affineSpan,
      hside.affineSpan_insert_eq, affineSpan_insert_affineSpan]
  have hp'q : affineSpan k (range p') = affineSpan k (range q) := by
    rw [← hra', ← hspan, Fin.range_cons_removeNth, hpq]
  have hp' : AffineIndependent k p' := hp.of_affineSpan_range_eq (hpq.trans hp'q.symm)
  have ha' := (hp.cons_removeNth i).of_affineSpan_range_eq hspan
  rw [← simplexSign_cons_removeNth_left hp hq hpq i,
    ← simplexSign_cons_removeNth_left hp' hq hp'q i', ← hface,
    ← simplexSign_mul_simplexSign (hp.cons_removeNth i) ha' hq hspan (by rw [hra', hp'q]),
    (simplexSign_cons_cons_eq_neg_one_iff (hp.cons_removeNth i) ha' hspan).2 hside, neg_one_mul]

/-- **Cancellation across a common facet**, for simplices listed in increasing order. Let `t` and
`t'` be finsets of `n + 2` elements of a linear order `α`, whose elements name points `v x`, such
that removing the `i`-th smallest element from `t` and the `i'`-th smallest element from `t'`
leaves the same finset `τ`. If the increasing listing of `t` gives an affinely independent family
with the same affine span as a simplex `q`, and the two removed elements name points strictly on
opposite sides of the affine span of the points of `τ`, then the signs of the increasing listings
of `t` and `t'` against `q`, weighted by `(-1) ^ i` and `(-1) ^ i'`, are opposite. -/
theorem neg_one_pow_mul_simplexSign_orderEmbOfFin_eq_neg_of_sOppSide {α : Type*} [LinearOrder α]
    {v : α → P} {t t' : Finset α} (ht : t.card = n + 2) (ht' : t'.card = n + 2)
    {i i' : Fin (n + 2)} {q : Fin (n + 2) → P}
    (hp : AffineIndependent k (v ∘ t.orderEmbOfFin ht)) (hq : AffineIndependent k q)
    (hpq : affineSpan k (range (v ∘ t.orderEmbOfFin ht)) = affineSpan k (range q))
    (hface : t.erase (t.orderEmbOfFin ht i) = t'.erase (t'.orderEmbOfFin ht' i'))
    (hside : (affineSpan k (v '' ↑(t.erase (t.orderEmbOfFin ht i)))).SOppSide
      (v (t.orderEmbOfFin ht i)) (v (t'.orderEmbOfFin ht' i'))) :
    (-1) ^ (i : ℕ) * simplexSign k (v ∘ t.orderEmbOfFin ht) q =
      -((-1) ^ (i' : ℕ) * simplexSign k (v ∘ t'.orderEmbOfFin ht') q) := by
  have hτ := Finset.card_erase_orderEmbOfFin ht i
  have hτ' := Finset.card_erase_orderEmbOfFin ht' i'
  -- the facet, listed in increasing order, is what remains of either listing
  have hrem : i.removeNth (v ∘ t.orderEmbOfFin ht) =
      v ∘ (t.erase (t.orderEmbOfFin ht i)).orderEmbOfFin hτ := by
    rw [← Finset.removeNth_orderEmbOfFin ht i hτ]
    ext l
    simp [Fin.removeNth_apply]
  have hrem' : i'.removeNth (v ∘ t'.orderEmbOfFin ht') =
      v ∘ (t.erase (t.orderEmbOfFin ht i)).orderEmbOfFin hτ := by
    simp only [hface, ← Finset.removeNth_orderEmbOfFin ht' i' hτ']
    ext l
    simp [Fin.removeNth_apply]
  refine neg_one_pow_mul_simplexSign_eq_neg_of_sOppSide hp hq hpq (hrem.trans hrem'.symm) ?_
  rwa [hrem, range_comp, Finset.range_orderEmbOfFin]

end Facet

end SymplecticGeometry

end
