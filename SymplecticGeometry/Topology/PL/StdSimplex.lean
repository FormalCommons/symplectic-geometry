/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.Faces
public import TauCeti.Topology.PL.Map
import Mathlib.Analysis.Convex.Topology
import SymplecticGeometry.Topology.PL.Map
import TauCeti.Topology.PL.Cone
import TauCeti.Topology.PL.Product

/-!
# Extending piecewise-linear functions from faces of the standard simplex

The standard simplex on a finite type `ι` is the set of weight vectors
`range fun w : Convexity.StdSimplex ℝ ι => ⇑w.weights` in `ι → ℝ`, and the face spanned by a set
of vertices `V` is the convex hull of the coordinate vertices `Pi.single i 1`, `i ∈ V`, which
consists of the points of the simplex whose coordinates vanish off `V`
(`TauCeti.mem_convexHull_pi_single_iff`).

Real-valued functions that are piecewise linear on finitely many faces, and agree where two of
these faces meet, have a common extension that is piecewise linear on the whole simplex.

The extension from one face `V` is a cone construction. A point `x` of the simplex has weight
`t = ∑ i ∈ V, x i` on `V`, and its projection `x_V` to the coordinates of `V`, divided by `t`, is a
point of the face when `t ≠ 0`. The value at `x` is `t` times the value of the given function at
that point, and `0` when `t = 0`. This is the first coordinate of Tau Ceti's homogeneous extension
`TauCeti.coneMap` evaluated at `(x_V, t)`, so it is piecewise linear by `TauCeti.IsPLOn.coneMap`.
It vanishes on every face on whose meeting with `V` the given function vanishes. Faces are then
added one at a time, each time extending the difference between the new function and the
extension built so far.

## Main results

* `SymplecticGeometry.mem_convexHull_pi_single_iff_sum`: the face spanned by a finite set of
  vertices `V` consists of the nonnegative vectors that vanish off `V` and whose coordinates in `V`
  sum to one.
* `SymplecticGeometry.exists_isPLOn_stdSimplex_eqOn_face`: the extension from one face, which
  vanishes on every face on whose meeting with `V` the given function vanishes.
* `SymplecticGeometry.exists_isPLOn_stdSimplex_eqOn_faces`: functions piecewise linear on finitely
  many faces of the standard simplex that agree on the meetings of these faces have a common
  extension piecewise linear on the simplex.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

open Set Convexity TauCeti

namespace SymplecticGeometry

section Face

variable {R ι : Type*} [Semifield R] [LinearOrder R] [IsStrictOrderedRing R] [Finite ι]
  [DecidableEq ι]

/-- The face of the standard simplex spanned by a finite set of vertices `V`, the convex hull of
the coordinate vertices `Pi.single i 1` with `i ∈ V`, consists of the vectors with nonnegative
coordinates that vanish off `V` and whose coordinates in `V` sum to one. -/
theorem mem_convexHull_pi_single_iff_sum {V : Finset ι} {x : ι → R} :
    x ∈ convexHull R ((fun i : ι => Pi.single i (1 : R)) '' (V : Set ι)) ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i ∉ V, x i = 0) ∧ ∑ i ∈ V, x i = 1 := by
  have := Fintype.ofFinite ι
  rw [mem_convexHull_pi_single_iff, StdSimplex.mem_range_toFun_comp_weights_iff]
  simp only [Finset.mem_coe]
  have hsum (hV : ∀ i ∉ V, x i = 0) : ∑ i ∈ V, x i = ∑ i, x i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hV i hi
  exact ⟨fun ⟨⟨h0, h1⟩, hV⟩ => ⟨h0, hV, (hsum hV).trans h1⟩,
    fun ⟨h0, hV, h1⟩ => ⟨⟨h0, (hsum hV).symm.trans h1⟩, hV⟩⟩

end Face

variable {ι : Type*} [DecidableEq ι]

/-- The continuous linear map `x ↦ (x_V, ∑ i ∈ V, x i)`, where `x_V` is `x` with its coordinates
off `V` replaced by `0`: the cone coordinates over the face of `V` of a point of the simplex. -/
private noncomputable def faceConeCoord (V : Finset ι) : (ι → ℝ) →L[ℝ] (ι → ℝ) × ℝ :=
  (ContinuousLinearMap.pi fun i => (if i ∈ V then (1 : ℝ) else 0) • ContinuousLinearMap.proj i).prod
    (∑ i ∈ V, ContinuousLinearMap.proj i)

private theorem faceConeCoord_apply (V : Finset ι) (x : ι → ℝ) :
    faceConeCoord V x = (fun i => if i ∈ V then x i else 0, ∑ i ∈ V, x i) := by
  ext i
  · by_cases hi : i ∈ V <;> simp [faceConeCoord, hi]
  · simp [faceConeCoord]

variable [Finite ι]

/-- A point `x` of the standard simplex either has no weight on `V`, so that its projection to the
coordinates of `V` vanishes, or has positive weight `t` on `V`, and its projection divided by `t` is
a point of the face of `V` that vanishes wherever `x` does. -/
private theorem faceConeCoord_cases (V : Finset ι) {x : ι → ℝ}
    (hx : x ∈ range fun w : StdSimplex ℝ ι => ⇑w.weights) :
    (faceConeCoord V x = 0) ∨
      (0 < (faceConeCoord V x).2 ∧
        (faceConeCoord V x).2⁻¹ • (faceConeCoord V x).1 ∈
          convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V : Set ι)) ∧
        ∀ i, x i = 0 → ((faceConeCoord V x).2⁻¹ • (faceConeCoord V x).1) i = 0) := by
  have := Fintype.ofFinite ι
  obtain ⟨h0, -⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
  rw [faceConeCoord_apply]
  rcases (Finset.sum_nonneg fun i (_ : i ∈ V) => h0 i).eq_or_lt with ht | ht
  · left
    have hV := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ V) => h0 i).mp ht.symm
    ext i
    · by_cases hi : i ∈ V <;> simp [hi, hV]
    · exact ht.symm
  · right
    refine ⟨ht, mem_convexHull_pi_single_iff_sum.mpr ⟨fun i => ?_, fun i hi => by simp [hi], ?_⟩,
      fun i hi => by simp [hi]⟩
    · by_cases hi : i ∈ V
      · simpa [hi] using mul_nonneg (inv_nonneg.mpr ht.le) (h0 i)
      · simp [hi]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i (hi : i ∈ V) => ite_eq_left_iff.mpr fun h => (h hi).elim]
      exact inv_mul_cancel₀ ht.ne'

/-- **Extension from one face.** A real-valued function `d` piecewise linear on the face of the
standard simplex spanned by a finite set of vertices `V` extends to a function `e` piecewise linear
on the simplex. The extension vanishes on the face of every set of vertices `W` such that `d`
vanishes where the faces of `V` and `W` meet; in particular when `V` and `W` are disjoint. -/
theorem exists_isPLOn_stdSimplex_eqOn_face (V : Finset ι) {d : (ι → ℝ) → ℝ}
    (hd : IsPLOn d (convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V : Set ι)))) :
    ∃ e : (ι → ℝ) → ℝ, IsPLOn e (range fun w : StdSimplex ℝ ι => ⇑w.weights) ∧
      EqOn e d (convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V : Set ι))) ∧
      ∀ W : Finset ι, EqOn d 0 (convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V : Set ι)) ∩
          convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (W : Set ι))) →
        EqOn e 0 (convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (W : Set ι))) := by
  set F := convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V : Set ι))
  have hFc : IsCompact F :=
    (V.finite_toSet.image fun i : ι => Pi.single i (1 : ℝ)).isCompact_convexHull (𝕜 := ℝ)
  refine ⟨fun x => (coneMap ℝ d (faceConeCoord V x)).1, ?_, fun x hx => ?_, fun W hW x hx => ?_⟩
  · have hcone : IsPLOn (fun p => (coneMap ℝ d p).1) (F.cone ℝ) :=
      (isPLOn_prod_iff.mp (hd.coneMap hFc)).1
    refine hcone.comp (isPLOn_continuousAffineMap (faceConeCoord V).toContinuousAffineMap _)
      fun x hx => ?_
    rcases faceConeCoord_cases V hx with h | ⟨ht, hmem, -⟩
    · exact mem_cone.mpr (Or.inl h)
    · exact mem_cone.mpr (Or.inr ⟨ht, hmem⟩)
  · obtain ⟨-, hV, h1⟩ := mem_convexHull_pi_single_iff_sum.mp hx
    have hx' : faceConeCoord V x = (x, 1) := by
      rw [faceConeCoord_apply, h1]
      congr 1
      ext i
      by_cases hi : i ∈ V <;> simp [hi, hV]
    simp only [hx', coneMap_one]
  · have hxs : x ∈ range fun w : StdSimplex ℝ ι => ⇑w.weights :=
      convexHull_pi_single_subset_range_toFun_comp_weights _ hx
    obtain ⟨-, hW', -⟩ := mem_convexHull_pi_single_iff_sum.mp hx
    rcases faceConeCoord_cases V hxs with h | ⟨-, hmem, hvan⟩
    · simp [h]
    · have hmemW : (faceConeCoord V x).2⁻¹ • (faceConeCoord V x).1 ∈
          convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (W : Set ι)) := by
        rw [mem_convexHull_pi_single_iff]
        exact ⟨convexHull_pi_single_subset_range_toFun_comp_weights _ hmem,
          fun i hi => hvan i (hW' i (by simpa using hi))⟩
      simp [coneMap_fst, hW ⟨hmem, hmemW⟩]

/-- **Extension from finitely many faces.** Let `S` be a finite set of sets of vertices of the
standard simplex on a finite type `ι`, and for each `V ∈ S` let `h V` be a real-valued function
piecewise linear on the face spanned by `V`. If `h V` and `h W` agree where the faces of `V` and
`W` meet, for all `V, W ∈ S`, then some function piecewise linear on the whole simplex agrees with
each `h V` on the face of `V`. -/
theorem exists_isPLOn_stdSimplex_eqOn_faces (S : Finset (Finset ι))
    (h : Finset ι → (ι → ℝ) → ℝ)
    (hPL : ∀ V ∈ S, IsPLOn (h V) (convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V : Set ι))))
    (hagree : ∀ V ∈ S, ∀ W ∈ S, EqOn (h V) (h W)
      (convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V : Set ι)) ∩
        convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (W : Set ι)))) :
    ∃ H : (ι → ℝ) → ℝ, IsPLOn H (range fun w : StdSimplex ℝ ι => ⇑w.weights) ∧
      ∀ V ∈ S, EqOn H (h V) (convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V : Set ι))) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, (isPLOn_continuousAffineMap 0 _).congr fun _ _ => by simp, by simp⟩
  | insert V S _ ih =>
    obtain ⟨H, hH, hHS⟩ := ih (fun W hW => hPL W (Finset.mem_insert_of_mem hW))
      fun W hW U hU => hagree W (Finset.mem_insert_of_mem hW) U (Finset.mem_insert_of_mem hU)
    have hF : convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V : Set ι)) ⊆
        range fun w : StdSimplex ℝ ι => ⇑w.weights :=
      convexHull_pi_single_subset_range_toFun_comp_weights _
    obtain ⟨e, he, heV, hevan⟩ := exists_isPLOn_stdSimplex_eqOn_face V
      ((hPL V (Finset.mem_insert_self V S)).sub (hH.mono hF))
    refine ⟨fun x => H x + e x, hH.add he, ?_⟩
    simp only [Finset.mem_insert, forall_eq_or_imp]
    refine ⟨fun x hx => by simp [heV hx], fun W hW x hx => ?_⟩
    have hW' : EqOn (fun x => h V x - H x) 0
        (convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (V : Set ι)) ∩
          convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (W : Set ι))) := fun y hy => by
      simp [hagree V (Finset.mem_insert_self V S) W (Finset.mem_insert_of_mem hW) hy,
        hHS W hW hy.2]
    simp [hevan W hW' hx, hHS W hW hx]

end SymplecticGeometry

end
