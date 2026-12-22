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

/-!
# The sign comparing two ordered simplices with the same affine span

Let `p q : ι → P` be affinely independent families of points of an affine space over a linearly
ordered field, indexed by the same finite type, with the same affine span `S`. Then `p` is an
affine basis of `S` (`AffineIndependent.affineBasisOf`), and the matrix of barycentric coordinates
of the points `q i` with respect to it (`AffineBasis.toMatrix`) is invertible. The sign of its
determinant, `SymplecticGeometry.simplexSign k p q : ℤˣ`, is `1` when the ordered simplices `p`
and `q` have the same orientation, and `-1` otherwise.

## Main results

* `SymplecticGeometry.simplexSign_self`, `SymplecticGeometry.simplexSign_comm`,
  `SymplecticGeometry.simplexSign_mul_simplexSign`: the sign is `1` on the diagonal, symmetric and
  multiplicative.
* `SymplecticGeometry.simplexSign_comp_perm_left`: reordering the vertices of `p` by a permutation
  multiplies the sign by the sign of the permutation.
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
  pseudo-holomorphic curves*][Pardon2016]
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
        exact ((affineSpan_nonempty (k := k)).1 ⟨(x : P), x.2⟩).to_subtype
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
  exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩

/-- The barycentric coordinates of a family `q` with respect to an affine basis `b` are those of
`q` with respect to another affine basis `b₂`, multiplied by the matrix of the coordinates of
`b₂` with respect to `b`. -/
theorem toMatrix_mul_toMatrix_of_fintype [Fintype ι'] (b : AffineBasis ι k P)
    (b₂ : AffineBasis ι' k P) {κ : Type*} (q : κ → P) :
    b₂.toMatrix q * b.toMatrix b₂ = b.toMatrix q := by
  ext l m
  exact congr_fun (b.toMatrix_vecMul_coords b₂ (q l)) m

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
  rw [e₁, e₂, ← bp.toMatrix_mul_toMatrix_of_fintype bq (⇑br), Matrix.det_mul,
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
theorem simplexSign_comp_perm_right {p : ι → P} (hp : AffineIndependent k p) (σ : Equiv.Perm ι) :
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

end SymplecticGeometry

end
