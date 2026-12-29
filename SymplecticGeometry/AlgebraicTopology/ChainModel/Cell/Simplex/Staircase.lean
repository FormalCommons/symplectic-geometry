/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Singular
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# The staircase simplices of the prism over a standard simplex

The prism `PLCell.simplex k × unitInterval` over the standard `k`-simplex is the union of `k + 1`
affine `(k + 1)`-simplices, the *staircase simplices*. For `j : Fin (k + 1)`, the `j`-th one has
the vertices `(m, 0)` for `m ≤ j` and `(m, 1)` for `m ≥ j`; in increasing order, its vertex `m`
is `(Fin.predAbove j m, 0)` for `m ≤ j` and `(Fin.predAbove j m, 1)` for `m > j`. This file
defines it as a continuous map `SymplecticGeometry.PLCell.staircaseSimplex k j` from the standard
`(k + 1)`-simplex, affine in the barycentric coordinates: its first component pushes the weights
forward along the degeneracy `Fin.predAbove j`, and its second component is the total weight of
the vertices above `j`.

Both components are push-forwards of weights, so the map is a case of
`SymplecticGeometry.PLCell.simplexProdIntervalMap g`, the affine map that sends the vertex `m` to
the vertex `(g m).1` of the base at the end `(g m).2` of the interval. Its faces are again such
maps (`SymplecticGeometry.PLCell.singularFace_simplexProdIntervalMap_simplexFacet`), and the face
identities of the staircase simplices come from the simplicial identities between
`Fin.predAbove` and `Fin.succAbove`. The codimension-one faces are read through
`SymplecticGeometry.MFSet.singularFace`, that is through `PLCell.simplexFaceIso`, and the
inclusion of the face of the base opposite to `i` is `MFSet.singularFace (ContinuousMap.id _)` at
`PLCell.simplexFacet i`.

The faces opposite to the vertices `j` and `j + 1` of the `j`-th staircase simplex are the
*faces between the staircase simplices* `SymplecticGeometry.PLCell.staircaseFace k a`, for
`a = j` and `a = j + 1`: the graph of the affine function on the base that is `0` at the
vertices below `a` and `1` at the others. The `0`-th one is the top of the prism and the last one
its bottom, and the faces of each are faces between the staircase simplices of the prism over a
face of the base.

The same staircase decomposition is Tau Ceti's `TauCeti.staircaseSimplex` (for the constant
heights `0` and `1`), stated there as a family of points of `E × ℝ`, and the library's
`AbstractSimplicialComplex.RealizationCell.staircaseCell` in the ordered product of simplicial
complexes, and Tau Ceti's `SSet.prodStdSimplex₁.ι` is its simplicial form, with the same order
of vertices; Mathlib's `SSet.prodStdSimplex₁.codimOneSimplex` is the simplicial form of
the faces between the staircase simplices. Here the simplices are maps from the standard
simplex of the chain model, as singular simplices of the prism need them. The vertices of the
`j`-th staircase simplex are `(0, 0), …, (j, 0), (j, 1), …, (k, 1)`, listed in
the lexicographic order of `Fin (k + 1) ×ₗ Fin 2`, the order of the staircase flags of
`SymplecticGeometry.staircaseProd`; it is the simplex `[v₀, …, v_j, w_j, …, w_k]` of the prism
operator of singular homology [Hatcher2002, §2.1].

## Main definitions

* `SymplecticGeometry.PLCell.simplexProdIntervalMap g`: the affine map from a standard simplex to
  the prism over another one that sends the vertex `m` to `g m`.
* `SymplecticGeometry.PLCell.staircaseSimplex k j`: the `j`-th staircase simplex of the prism
  over the standard `k`-simplex.
* `SymplecticGeometry.PLCell.staircaseFace k a`: the `a`-th face between the staircase
  simplices of the prism over the standard `k`-simplex.

## Main results

* `SymplecticGeometry.PLCell.staircaseSimplex_single`: the staircase simplex on the vertices.
* `SymplecticGeometry.PLCell.singularFace_staircaseSimplex_simplexFacet_castSucc_of_lt`,
  `PLCell.singularFace_staircaseSimplex_castSucc_simplexFacet_succ_of_castSucc_lt`:
  the faces opposite to a vertex below `j`, and above `j + 1`, are staircase simplices over a
  face of the base.
* `SymplecticGeometry.PLCell.singularFace_staircaseSimplex_simplexFacet_castSucc_self`,
  `SymplecticGeometry.PLCell.singularFace_staircaseSimplex_simplexFacet_succ_self`: the faces
  opposite to the vertices `j` and `j + 1` are faces between the staircase simplices.
* `SymplecticGeometry.PLCell.singularFace_staircaseFace_simplexFacet`: the faces of a face
  between the staircase simplices lie over the faces of the base.
* `SymplecticGeometry.PLCell.singularFace_staircaseSimplex_succ_simplexFacet`: the interior
  faces, shared by consecutive staircase simplices.
* `SymplecticGeometry.PLCell.singularFace_staircaseSimplex_last_simplexFacet_last`,
  `SymplecticGeometry.PLCell.singularFace_staircaseSimplex_zero_simplexFacet_zero`: the bottom
  and the top of the prism.

## References

* [A. Hatcher, *Algebraic topology*][Hatcher2002], §2.1, proof of Theorem 2.10
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace PLCell

universe u

/-! ### Affine maps to the prism over a standard simplex -/

/-- The **affine map from the standard `n`-simplex to the prism over the standard `k`-simplex**
that sends the vertex `m` to the vertex `(g m).1` of the base at the end `(g m).2` of the unit
interval, `false` standing for `0` and `true` for `1`: its first component pushes the weights
forward along the first component of `g`, and its second is the total weight of the vertices `m`
with `(g m).2 = true`. -/
def simplexProdIntervalMap {n k : ℕ}
    (g : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (k + 1)) × Bool) :
    C(simplex.{u} n, simplex.{u} k × unitInterval) where
  toFun x := (Convexity.StdSimplex.map (fun m => (g m).1) x,
    Convexity.StdSimplex.weightI true (Convexity.StdSimplex.map (R := ℝ) (fun m => (g m).2) x))
  continuous_toFun :=
    (Convexity.StdSimplex.continuous_map ℝ _).prodMk
      ((Convexity.StdSimplex.weightI true).continuous.comp
        (Convexity.StdSimplex.continuous_map ℝ _))

/-- The first component of `simplexProdIntervalMap g` pushes the weights forward along the first
component of `g`. -/
@[simp]
theorem fst_simplexProdIntervalMap_apply {n k : ℕ}
    (g : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (k + 1)) × Bool) (x : simplex.{u} n) :
    (simplexProdIntervalMap g x).1 = Convexity.StdSimplex.map (fun m => (g m).1) x :=
  (rfl)

/-- The second component of `simplexProdIntervalMap g` is the weight at `true` of the
push-forward of the weights along the second component of `g`. -/
@[simp]
theorem coe_snd_simplexProdIntervalMap_apply {n k : ℕ}
    (g : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (k + 1)) × Bool) (x : simplex.{u} n) :
    ((simplexProdIntervalMap g x).2 : ℝ) =
      (Convexity.StdSimplex.map (R := ℝ) (fun m => (g m).2) x).weights true :=
  Convexity.StdSimplex.coe_weightI_apply _ _

/-- The affine map `simplexProdIntervalMap g` after a push-forward of the weights along `f` is
the affine map of `g ∘ f`. -/
@[simp]
theorem simplexProdIntervalMap_map {n n' k : ℕ}
    (g : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (k + 1)) × Bool)
    (f : ULift.{u} (Fin (n' + 1)) → ULift.{u} (Fin (n + 1))) (x : simplex.{u} n') :
    simplexProdIntervalMap g (Convexity.StdSimplex.map f x : simplex.{u} n) =
      simplexProdIntervalMap (g ∘ f) x := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · exact Convexity.StdSimplex.map_map _ _ _
  · rw [coe_snd_simplexProdIntervalMap_apply, coe_snd_simplexProdIntervalMap_apply]
    exact congrArg (fun w => Convexity.StdSimplex.weights w true)
      (Convexity.StdSimplex.map_map _ _ _)

/-- The affine map `simplexProdIntervalMap g` sends the vertex `m` to the vertex `(g m).1` of the
base, at the end of the interval that `(g m).2` names. -/
@[simp]
theorem simplexProdIntervalMap_single {n k : ℕ}
    (g : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (k + 1)) × Bool) (m : ULift.{u} (Fin (n + 1))) :
    simplexProdIntervalMap g (Convexity.StdSimplex.single m : simplex.{u} n) =
      (Convexity.StdSimplex.single (g m).1, if (g m).2 then 1 else 0) := by
  refine Prod.ext (Convexity.StdSimplex.map_single _ _) (Subtype.ext ?_)
  rw [coe_snd_simplexProdIntervalMap_apply, Convexity.StdSimplex.map_single]
  cases (g m).2 <;> simp [Convexity.StdSimplex.single]

/-- The affine map `simplexProdIntervalMap` of the vertex map `m ↦ (m, b)`, at the constant end
`b` of the interval, is the inclusion `x ↦ (x, b)` of the simplex at that end. -/
theorem simplexProdIntervalMap_const_apply {k : ℕ} (b : Bool) (x : simplex.{u} k) :
    simplexProdIntervalMap (fun m => (m, b)) x = (x, if b then 1 else 0) := by
  refine Prod.ext (Convexity.StdSimplex.map_id _) (Subtype.ext ?_)
  rw [coe_snd_simplexProdIntervalMap_apply, Convexity.StdSimplex.map_const]
  cases b <;> simp [Convexity.StdSimplex.single]

/-- The face opposite to `i` of the affine map `simplexProdIntervalMap g`, read on the standard
`n`-simplex through the cast along the number of vertices of the face, is the affine map of
`g ∘ Fin.succAbove i`. -/
theorem singularFace_simplexProdIntervalMap_simplexFacet {n k : ℕ}
    (g : ULift.{u} (Fin (n + 2)) → ULift.{u} (Fin (k + 1)) × Bool) (i : Fin (n + 2))
    (x : simplex.{u} n) :
    MFSet.singularFace (simplexProdIntervalMap g) (simplexFacet i)
        (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i).symm) x) =
      simplexProdIntervalMap (fun m => g ⟨i.succAbove m.down⟩) x := by
  rw [MFSet.singularFace_simplexFacet_eqToHom_apply, simplexProdIntervalMap_map]
  -- `g ∘ f` is `fun m => g (f m)` by definition of `Function.comp`.
  rfl

/-! ### The staircase simplices -/

/-- The vertex map of the `j`-th staircase simplex of the prism over the standard `k`-simplex:
the vertex `m` of the standard `(k + 1)`-simplex goes to the vertex `Fin.predAbove j m` of the
base, at the end `0` of the interval for `m ≤ j` and at the end `1` for `m > j`. -/
def staircaseVertex {k : ℕ} (j : Fin (k + 1)) (m : ULift.{u} (Fin (k + 2))) :
    ULift.{u} (Fin (k + 1)) × Bool :=
  (⟨j.predAbove m.down⟩, decide (j.castSucc < m.down))

/-- The vertex map of the `j`-th staircase simplex, by its components. -/
theorem staircaseVertex_def {k : ℕ} (j : Fin (k + 1)) (m : ULift.{u} (Fin (k + 2))) :
    staircaseVertex j m = (⟨j.predAbove m.down⟩, decide (j.castSucc < m.down)) :=
  (rfl)

/-- The **`j`-th staircase simplex of the prism over the standard `k`-simplex**, for
`j : Fin (k + 1)`: the continuous map from the standard `(k + 1)`-simplex to
`simplex k × unitInterval`, affine in the barycentric coordinates, that sends the vertex `m` to
`(m, 0)` for `m ≤ j` and to `(m - 1, 1)` for `m > j`. Its first component pushes the weights
forward along the degeneracy `Fin.predAbove j`, and its second component is the total weight of
the vertices above `j`. -/
def staircaseSimplex (k : ℕ) (j : Fin (k + 1)) :
    C(simplex.{u} (k + 1), simplex.{u} k × unitInterval) :=
  simplexProdIntervalMap (staircaseVertex j)

/-- The staircase simplex is the affine map of its vertex map. -/
theorem staircaseSimplex_def (k : ℕ) (j : Fin (k + 1)) :
    staircaseSimplex.{u} k j = simplexProdIntervalMap (staircaseVertex j) :=
  (rfl)

/-- The `j`-th staircase simplex sends the vertex `m` to the vertex `Fin.predAbove j m` of the
base, at `0` for `m ≤ j` and at `1` for `m > j`. -/
@[simp]
theorem staircaseSimplex_single (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 2)) :
    staircaseSimplex.{u} k j (Convexity.StdSimplex.single ⟨m⟩ : simplex.{u} (k + 1)) =
      (Convexity.StdSimplex.single ⟨j.predAbove m⟩, if j.castSucc < m then 1 else 0) := by
  rw [staircaseSimplex_def, simplexProdIntervalMap_single, staircaseVertex_def]
  simp only [decide_eq_true_eq]

/-- The inclusion of the face of the standard `(k + 1)`-simplex opposite to `i` (read through
`MFSet.singularFace`) on the first factor, after the affine map `simplexProdIntervalMap g`, is
the affine map that composes the first component of `g` with `Fin.succAbove i`. -/
theorem prodMap_singularFace_id_simplexFacet_simplexProdIntervalMap {n k : ℕ}
    (g : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (k + 1)) × Bool) (i : Fin (k + 2))
    (x : simplex.{u} n) :
    Prod.map (fun y => MFSet.singularFace (ContinuousMap.id (simplex.{u} (k + 1)))
        (simplexFacet i) (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i).symm) y))
        id (simplexProdIntervalMap g x) =
      simplexProdIntervalMap (fun m => ((⟨i.succAbove (g m).1.down⟩ : ULift.{u} (Fin (k + 2))),
        (g m).2)) x := by
  refine Prod.ext ?_ rfl
  rw [Prod.map_fst, MFSet.singularFace_simplexFacet_eqToHom_apply, ContinuousMap.id_apply,
    fst_simplexProdIntervalMap_apply, fst_simplexProdIntervalMap_apply]
  exact Convexity.StdSimplex.map_map _ _ _

/-- The face of the `j`-th staircase simplex of the prism over the standard `(k + 1)`-simplex
opposite to a vertex `i < j` is the `(j - 1)`-th staircase simplex of the prism over the standard
`k`-simplex, followed by the inclusion of the face of the base opposite to `i` (read through
`MFSet.singularFace`) on the first factor. -/
theorem singularFace_staircaseSimplex_simplexFacet_castSucc_of_lt {k : ℕ} {i j : Fin (k + 2)}
    (h : i < j) (x : simplex.{u} (k + 1)) :
    MFSet.singularFace (staircaseSimplex (k + 1) j) (simplexFacet i.castSucc)
        (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i.castSucc).symm) x) =
      Prod.map (fun y => MFSet.singularFace (ContinuousMap.id (simplex.{u} (k + 1)))
          (simplexFacet i) (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i).symm) y))
        id (staircaseSimplex k (j.pred (Fin.ne_zero_of_lt h)) x) := by
  rw [staircaseSimplex_def, singularFace_simplexProdIntervalMap_simplexFacet,
    staircaseSimplex_def, prodMap_singularFace_id_simplexFacet_simplexProdIntervalMap]
  refine DFunLike.congr_fun (congrArg simplexProdIntervalMap (funext fun ⟨m⟩ => ?_)) x
  simp only [staircaseVertex_def, Prod.mk.injEq, ULift.up.injEq, decide_eq_decide,
    Fin.ext_iff, Fin.val_succAbove, Fin.val_predAbove, Fin.lt_def, Fin.val_castSucc,
    Fin.val_pred] at h ⊢
  split_ifs <;> omega

/-- The face of the `j`-th staircase simplex of the prism over the standard `(k + 1)`-simplex
opposite to a vertex `i + 1` with `j < i` is the `j`-th staircase simplex of the prism over the
standard `k`-simplex, followed by the inclusion of the face of the base opposite to `i` (read
through `MFSet.singularFace`) on the first factor. -/
theorem singularFace_staircaseSimplex_castSucc_simplexFacet_succ_of_castSucc_lt {k : ℕ}
    {j : Fin (k + 1)} {i : Fin (k + 2)} (h : j.castSucc < i) (x : simplex.{u} (k + 1)) :
    MFSet.singularFace (staircaseSimplex (k + 1) j.castSucc) (simplexFacet i.succ)
        (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i.succ).symm) x) =
      Prod.map (fun y => MFSet.singularFace (ContinuousMap.id (simplex.{u} (k + 1)))
          (simplexFacet i) (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i).symm) y))
        id (staircaseSimplex k j x) := by
  rw [staircaseSimplex_def, singularFace_simplexProdIntervalMap_simplexFacet,
    staircaseSimplex_def, prodMap_singularFace_id_simplexFacet_simplexProdIntervalMap]
  refine DFunLike.congr_fun (congrArg simplexProdIntervalMap (funext fun ⟨m⟩ => ?_)) x
  simp only [staircaseVertex_def, Prod.mk.injEq, ULift.up.injEq, decide_eq_decide,
    Fin.ext_iff, Fin.val_succAbove, Fin.val_predAbove, Fin.lt_def, Fin.val_castSucc,
    Fin.val_succ] at h ⊢
  split_ifs <;> omega

/-- The staircase simplices over standard simplices of equal dimensions `m = D`, at indices of
equal values, agree through the casts `eqToHom`. -/
theorem staircaseSimplex_eqToHom_apply {m D : ℕ} (h : m = D) (b : Fin (D + 1))
    (b' : Fin (m + 1)) (hb : (b : ℕ) = b') (y : simplex.{u} (m + 1)) :
    staircaseSimplex D b (eqToHom (congrArg (fun d => simplex.{u} (d + 1)) h) y) =
      Prod.map (eqToHom (congrArg simplex.{u} h)) id (staircaseSimplex m b' y) := by
  subst h
  obtain rfl := Fin.ext hb
  rw [eqToHom_refl, eqToHom_refl]
  exact Prod.ext (by simp) (by simp)


/-! ### The faces between the staircase simplices -/

/-- The vertex map of the `a`-th face between the staircase simplices of the prism over the
standard `k`-simplex: the vertex `m` goes to the vertex `m` of the base, at the end `0` of the
interval for `m < a` and at the end `1` for `m ≥ a`. -/
def staircaseFaceVertex {k : ℕ} (a : Fin (k + 2)) (m : ULift.{u} (Fin (k + 1))) :
    ULift.{u} (Fin (k + 1)) × Bool :=
  (m, decide (a ≤ m.down.castSucc))

/-- The vertex map of the `a`-th face between the staircase simplices, by its components. -/
theorem staircaseFaceVertex_def {k : ℕ} (a : Fin (k + 2)) (m : ULift.{u} (Fin (k + 1))) :
    staircaseFaceVertex a m = (m, decide (a ≤ m.down.castSucc)) :=
  (rfl)

/-- The **`a`-th face between the staircase simplices of the prism over the standard
`k`-simplex**, for `a : Fin (k + 2)`: the continuous map from the standard `k`-simplex to
`simplex k × unitInterval`, affine in the barycentric coordinates, that sends the vertex `m` to
`(m, 0)` for `m < a` and to `(m, 1)` for `m ≥ a`. It is the graph of the affine function on the
base with these values at the vertices. For `0 < a < k + 1` it is the face shared by the
`(a - 1)`-th and the `a`-th staircase simplices; for `a = 0` it is the top `x ↦ (x, 1)` of the
prism, and for `a = k + 1` its bottom `x ↦ (x, 0)`. -/
def staircaseFace (k : ℕ) (a : Fin (k + 2)) : C(simplex.{u} k, simplex.{u} k × unitInterval) :=
  simplexProdIntervalMap (staircaseFaceVertex a)

/-- The `a`-th face between the staircase simplices is the affine map of its vertex map. -/
theorem staircaseFace_def (k : ℕ) (a : Fin (k + 2)) :
    staircaseFace.{u} k a = simplexProdIntervalMap (staircaseFaceVertex a) :=
  (rfl)

/-- The `a`-th face between the staircase simplices is a graph over the base: its first
component is the identity. -/
@[simp]
theorem fst_staircaseFace_apply (k : ℕ) (a : Fin (k + 2)) (x : simplex.{u} k) :
    (staircaseFace k a x).1 = x :=
  Convexity.StdSimplex.map_id _

/-- The `a`-th face between the staircase simplices sends the vertex `m` to the vertex `m` of the
base, at `0` for `m < a` and at `1` for `m ≥ a`. -/
@[simp]
theorem staircaseFace_single (k : ℕ) (a : Fin (k + 2)) (m : Fin (k + 1)) :
    staircaseFace.{u} k a (Convexity.StdSimplex.single ⟨m⟩ : simplex.{u} k) =
      (Convexity.StdSimplex.single ⟨m⟩, if a ≤ m.castSucc then 1 else 0) := by
  rw [staircaseFace_def, simplexProdIntervalMap_single, staircaseFaceVertex_def]
  simp only [decide_eq_true_eq]

/-- **The top of the prism.** The `0`-th face between the staircase simplices of the prism over
the standard `k`-simplex is the inclusion `x ↦ (x, 1)`. -/
@[simp]
theorem staircaseFace_zero (k : ℕ) (x : simplex.{u} k) : staircaseFace k 0 x = (x, 1) := by
  have hg : (staircaseFaceVertex (0 : Fin (k + 2)) : ULift.{u} (Fin (k + 1)) → _) =
      fun m => (m, true) := by
    funext ⟨m⟩
    simp [staircaseFaceVertex_def]
  rw [staircaseFace_def, hg, simplexProdIntervalMap_const_apply]
  rfl

/-- **The bottom of the prism.** The last face between the staircase simplices of the prism over
the standard `k`-simplex is the inclusion `x ↦ (x, 0)`. -/
@[simp]
theorem staircaseFace_last (k : ℕ) (x : simplex.{u} k) :
    staircaseFace k (Fin.last (k + 1)) x = (x, 0) := by
  have hg : (staircaseFaceVertex (Fin.last (k + 1)) : ULift.{u} (Fin (k + 1)) → _) =
      fun m => (m, false) := by
    funext ⟨m⟩
    simp [staircaseFaceVertex_def]
  rw [staircaseFace_def, hg, simplexProdIntervalMap_const_apply]
  rfl

/-- Over standard simplices of equal dimensions `m = d`, the `b`-th and the `b'`-th faces between
the staircase simplices, for `b` and `b'` of equal values, have the same second component at
points that correspond under the cast `eqToHom`. -/
theorem snd_staircaseFace_eqToHom_apply {m d : ℕ} (h : m = d) (b : Fin (d + 2))
    (b' : Fin (m + 2)) (hb : (b : ℕ) = b') (x : simplex.{u} m) :
    (staircaseFace d b (eqToHom (congrArg simplex.{u} h) x)).2 = (staircaseFace m b' x).2 := by
  subst h
  obtain rfl := Fin.ext hb
  rw [eqToHom_refl, id_apply]

/-- The face of the `j`-th staircase simplex of the prism over the standard `k`-simplex opposite
to its vertex `j` is the `j`-th face between the staircase simplices. -/
theorem singularFace_staircaseSimplex_simplexFacet_castSucc_self {k : ℕ} (j : Fin (k + 1))
    (x : simplex.{u} k) :
    MFSet.singularFace (staircaseSimplex k j) (simplexFacet j.castSucc)
        (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one j.castSucc).symm) x) =
      staircaseFace k j.castSucc x := by
  rw [staircaseSimplex_def, singularFace_simplexProdIntervalMap_simplexFacet, staircaseFace_def]
  refine DFunLike.congr_fun (congrArg simplexProdIntervalMap (funext fun ⟨m⟩ => ?_)) x
  simp only [staircaseVertex_def, staircaseFaceVertex_def, Prod.mk.injEq, ULift.up.injEq,
    decide_eq_decide, Fin.ext_iff, Fin.val_succAbove, Fin.val_predAbove, Fin.lt_def, Fin.le_def,
    Fin.val_castSucc]
  split_ifs <;> omega

/-- The face of the `j`-th staircase simplex of the prism over the standard `k`-simplex opposite
to its vertex `j + 1` is the `(j + 1)`-th face between the staircase simplices. -/
theorem singularFace_staircaseSimplex_simplexFacet_succ_self {k : ℕ} (j : Fin (k + 1))
    (x : simplex.{u} k) :
    MFSet.singularFace (staircaseSimplex k j) (simplexFacet j.succ)
        (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one j.succ).symm) x) =
      staircaseFace k j.succ x := by
  rw [staircaseSimplex_def, singularFace_simplexProdIntervalMap_simplexFacet, staircaseFace_def]
  refine DFunLike.congr_fun (congrArg simplexProdIntervalMap (funext fun ⟨m⟩ => ?_)) x
  simp only [staircaseVertex_def, staircaseFaceVertex_def, Prod.mk.injEq, ULift.up.injEq,
    decide_eq_decide, Fin.ext_iff, Fin.val_succAbove, Fin.val_predAbove, Fin.lt_def, Fin.le_def,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- The face of the `a`-th face between the staircase simplices of the prism over the standard
`(k + 1)`-simplex opposite to the vertex `i` is the `Fin.predAbove i a`-th face between the
staircase simplices of the prism over the standard `k`-simplex (that is, the `(a - 1)`-th for
`i < a` and the `a`-th for `a ≤ i`), followed by the inclusion of the face of the base opposite
to `i` (read through `MFSet.singularFace`) on the first factor. -/
theorem singularFace_staircaseFace_simplexFacet {k : ℕ} (a : Fin (k + 3)) (i : Fin (k + 2))
    (x : simplex.{u} k) :
    MFSet.singularFace (staircaseFace (k + 1) a) (simplexFacet i)
        (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i).symm) x) =
      Prod.map (fun y => MFSet.singularFace (ContinuousMap.id (simplex.{u} (k + 1)))
          (simplexFacet i) (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i).symm) y))
        id (staircaseFace k (i.predAbove a) x) := by
  rw [staircaseFace_def, singularFace_simplexProdIntervalMap_simplexFacet, staircaseFace_def,
    prodMap_singularFace_id_simplexFacet_simplexProdIntervalMap]
  refine DFunLike.congr_fun (congrArg simplexProdIntervalMap (funext fun ⟨m⟩ => ?_)) x
  simp only [staircaseFaceVertex_def, Prod.mk.injEq, decide_eq_decide, Fin.le_def,
    Fin.val_succAbove, Fin.val_predAbove, Fin.val_castSucc, true_and]
  split_ifs <;> omega

/-- **The interior faces of the staircase simplices.** For `j : Fin k`, the faces of the
`(j + 1)`-th and of the `j`-th staircase simplices of the prism over the standard `k`-simplex
opposite to the vertex `j + 1` agree. -/
theorem singularFace_staircaseSimplex_succ_simplexFacet {k : ℕ} (j : Fin k) :
    MFSet.singularFace (staircaseSimplex.{u} k j.succ) (simplexFacet j.succ.castSucc) =
      MFSet.singularFace (staircaseSimplex k j.castSucc) (simplexFacet j.succ.castSucc) := by
  ext1 y
  obtain ⟨x, rfl⟩ : ∃ x : simplex.{u} k, eqToHom (congrArg simplex.{u}
      (card_simplexFacet_sub_one j.succ.castSucc).symm) x = y :=
    ⟨eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one j.succ.castSucc)) y,
      eqToHom_symm_eqToHom_apply (congrArg simplex.{u} (card_simplexFacet_sub_one _)) y⟩
  have h := singularFace_staircaseSimplex_simplexFacet_succ_self j.castSucc x
  rw [Fin.succ_castSucc] at h
  rw [singularFace_staircaseSimplex_simplexFacet_castSucc_self, h]

/-- **The bottom of the prism.** The face of the last staircase simplex of the prism over the
standard `k`-simplex opposite to its last vertex is the inclusion `x ↦ (x, 0)`. -/
theorem singularFace_staircaseSimplex_last_simplexFacet_last (k : ℕ) (x : simplex.{u} k) :
    MFSet.singularFace (staircaseSimplex k (Fin.last k)) (simplexFacet (Fin.last (k + 1)))
        (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one (Fin.last (k + 1))).symm) x) =
      (x, 0) := by
  have h := singularFace_staircaseSimplex_simplexFacet_succ_self (Fin.last k) x
  rw [Fin.succ_last, staircaseFace_last] at h
  exact h

/-- **The top of the prism.** The face of the `0`-th staircase simplex of the prism over the
standard `k`-simplex opposite to its first vertex is the inclusion `x ↦ (x, 1)`. -/
theorem singularFace_staircaseSimplex_zero_simplexFacet_zero (k : ℕ) (x : simplex.{u} k) :
    MFSet.singularFace (staircaseSimplex k 0) (simplexFacet 0)
        (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one 0).symm) x) =
      (x, 1) := by
  have h := singularFace_staircaseSimplex_simplexFacet_castSucc_self (0 : Fin (k + 1)) x
  rw [Fin.castSucc_zero, staircaseFace_zero] at h
  exact h

end PLCell

end SymplecticGeometry

end
