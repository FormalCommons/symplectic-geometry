/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.PL
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.SimplexLift

/-!
# Classes of lifts up to piecewise-linear shifts with given faces of codimension one

Let `E : Type` carry a jointly continuous action of `Circle` whose orbit projection is a
principal `Circle`-bundle, and let `f` be a continuous map from the standard `(n + 1)`-simplex to
`E ⧸ Circle`. Suppose that at the face opposite to each vertex `i` a class `c i` of
`SymplecticGeometry.CircleMFSet.plShiftSetoid E` is given, whose maps lie over the face
`SymplecticGeometry.MFSet.singularFace f` of `f` there, and that the faces of `c i` and `c j`
(`SymplecticGeometry.CircleMFSet.plShiftFace`) at the common face of codimension two of the two
faces are the same, as indices of `SymplecticGeometry.CircleMFSet.simplicialPL`. Then some
continuous lift `G` of `f` has the face `c i` opposite to each vertex `i`
(`SymplecticGeometry.CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq`). This is the form, on
classes, of `SymplecticGeometry.CircleMFSet.exists_lift_simplex_smul_of_faces`, the inductive
step in the proof of [Pardon2016, Lemma 8.7.10].

The faces of `c i` and `c j` then agree at every common face of the faces opposite to `i` and
`j`, since such a face lies in their common face of codimension two
(`SymplecticGeometry.CircleMFSet.sigma_mk_plShiftFace_eq_of_le`).

The lift is given by `SymplecticGeometry.CircleMFSet.exists_lift_simplex_smul_of_faces`, applied
to the representative of the class at a face of codimension one that contains each proper face;
two such representatives differ by a piecewise-linear shift on a common face, by
`SymplecticGeometry.CircleMFSet.exists_isPLMap_smul_out_of_plShiftFace_eq`.

## Main results

* `SymplecticGeometry.CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq`: a lift of `f` with
  given classes on the faces of codimension one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

namespace SymplecticGeometry.CircleMFSet

open CategoryTheory MulAction PLCell OrderedTriangulation

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]

/-- **A lift with given classes on the faces of codimension one.** Let the orbit projection of
`E` be a principal `Circle`-bundle, `f` a continuous map from the standard `(n + 1)`-simplex to
`E ⧸ Circle`, and `c i`, for each vertex `i`, a class of maps from the standard simplex of the
face opposite to `i` to `E` up to piecewise-linear shifts, whose chosen representative lies over
the face `MFSet.singularFace f` of `f` there. Suppose that for any two distinct vertices `i` and
`j`, the faces of `c i` and `c j` at the face `V` whose vertices are all but `i` and `j` are
the same, as pairs of a dimension and a class; this face is given as a face of both faces
opposite to `i` and `j` with `n` vertices, and for `n = 0` there is none, so that nothing is
asked. Then some continuous lift `G` of `f` has, opposite to each vertex `i`, the face `c i`
(`CircleMFSet.plShiftFace`). Since a class lies over a map exactly when its chosen representative
does (`CircleMFSet.mk_apply_eq_of_plShiftSetoid_mk_eq_mk`), the class of `G` is a class over `f`
whose faces of codimension one are the classes `c i`. -/
theorem exists_plShiftFace_stdSimplexFacet_eq (hE : HasPrincipalOrbitBundle Circle E) {n : ℕ}
    (f : C(simplex.{0} (n + 1), orbitRel.Quotient Circle E))
    (c : ∀ i : ULift.{0} (Fin (n + 2)),
      Quotient (plShiftSetoid E ((stdSimplexFacet i).val.card - 1)))
    (hcf : ∀ i y, (Quotient.mk _ ((c i).out y) : orbitRel.Quotient Circle E) =
      MFSet.singularFace f (stdSimplexFacet i) y)
    (hc : ∀ i j, i ≠ j → ∀ (V : (simplex.{0} (n + 1)).Idx) (hi : V ≤ stdSimplexFacet i)
      (hj : V ≤ stdSimplexFacet j), V.val.card = n →
      (⟨⟨_⟩, plShiftFace (c i) ((simplexFaceIso (n + 1) (stdSimplexFacet i)).idxIso ⟨V, hi⟩)⟩ :
          Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid E m.down)) =
        ⟨⟨_⟩, plShiftFace (c j) ((simplexFaceIso (n + 1) (stdSimplexFacet j)).idxIso ⟨V, hj⟩)⟩) :
    ∃ G : C(simplex.{0} (n + 1), E),
      (∀ x, (Quotient.mk _ (G x) : orbitRel.Quotient Circle E) = f x) ∧
        ∀ i, plShiftFace (Quotient.mk _ G) (stdSimplexFacet i) = c i := by
  classical
  -- The faces of `c i` and `c j` agree at every common face `W` of the faces opposite to `i`
  -- and `j`: for `i ≠ j`, `W` lies in the face `V` of the vertices other than `i` and `j`.
  have hcW (i j) (W : (simplex.{0} (n + 1)).Idx) (hi : W ≤ stdSimplexFacet i)
      (hj : W ≤ stdSimplexFacet j) :
      (⟨⟨_⟩, plShiftFace (c i) ((simplexFaceIso (n + 1) (stdSimplexFacet i)).idxIso ⟨W, hi⟩)⟩ :
          Σ m : ULift.{0} ℕ, Quotient (plShiftSetoid E m.down)) =
        ⟨⟨_⟩, plShiftFace (c j) ((simplexFaceIso (n + 1) (stdSimplexFacet j)).idxIso ⟨W, hj⟩)⟩ := by
    obtain rfl | hij := eq_or_ne i j
    · rfl
    have hWij : W.val ⊆ (Finset.univ.erase i).erase j :=
      Finset.subset_erase.2 ⟨Finset.subset_erase.2 ⟨Finset.subset_univ _,
        le_stdSimplexFacet_iff.1 hi⟩, le_stdSimplexFacet_iff.1 hj⟩
    let V : (simplex.{0} (n + 1)).Idx := ⟨_, W.property.mono hWij⟩
    have hVi : V ≤ stdSimplexFacet i := le_stdSimplexFacet_iff.2 fun h =>
      (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl
    have hVj : V ≤ stdSimplexFacet j := le_stdSimplexFacet_iff.2 fun h =>
      (Finset.mem_erase.1 h).1 rfl
    have hV : V.val.card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      simp
    exact sigma_mk_plShiftFace_eq_of_le hVi hVj
      (Subtype.coe_le_coe.1 hWij) (c i) (c j) (hc i j hij V hVi hVj hV)
  -- Each proper face `W` lies in the face opposite to a vertex `ι W hW`.
  choose ι hι using fun (W : (simplex.{0} (n + 1)).Idx) (hW : W ≠ ⊤) =>
    exists_le_stdSimplexFacet hW
  -- On a proper face `W`, the representative of `c (ι W hW)`, restricted to `W`; the value at
  -- `⊤` plays no part.
  let g (W : (simplex.{0} (n + 1)).Idx) : (simplex.{0} (n + 1)).face W → E :=
    if hW : W = ⊤ then fun x => (f x.val).out else fun x =>
      (c (ι W hW)).out (simplexFaceIso (n + 1) _ ⟨x.val, x.property.trans (hι W hW)⟩)
  have hg (W) (hW : W ≠ ⊤) (x) : g W x =
      (c (ι W hW)).out (simplexFaceIso (n + 1) _ ⟨x.val, x.property.trans (hι W hW)⟩) := by
    simp only [g, hW, ↓reduceDIte]
  obtain ⟨G, hGf, hG⟩ := exists_lift_simplex_smul_of_faces.{0} hE f g
    (fun W hW => by
      simp only [g, hW, ↓reduceDIte]
      exact (ContinuousMap.continuous _).comp
        ((ContinuousMap.ofClass (ConcreteCategory.hom (simplexFaceIso (n + 1) _))).continuous.comp
          (continuous_subtypeVal.subtype_mk _)))
    (fun W hW x => by
      rw [hg W hW, hcf, MFSet.singularFace_apply]
      exact congrArg f (congrArg Subtype.val
        (IsIso.hom_inv_id_apply (simplexFaceIso (n + 1) (stdSimplexFacet (ι W hW))) _)))
    (fun V W hWV hV => by
      have hW := ne_top_of_le_ne_top hV hWV
      obtain ⟨k, hk, hkg⟩ := exists_isPLMap_smul_out_of_plShiftFace_eq (hι W hW)
        (hWV.trans (hι V hV)) _ _ (hcW _ _ W _ _)
      exact ⟨k, hk, fun x => by
        rw [hg W hW]; exact (hkg x).trans (hg V hV ⟨x.val, x.property.trans hWV⟩).symm⟩)
  refine ⟨G, hGf, fun i => ?_⟩
  have hi := stdSimplexFacet_ne_top i
  obtain ⟨k, hk, hkG⟩ := hG _ hi
  obtain ⟨k', hk', hkc⟩ := exists_isPLMap_smul_out_of_plShiftFace_eq le_rfl (hι _ hi) (c i) _
    (hcW _ _ _ _ _)
  rw [plShiftFace_mk, ← Quotient.out_eq (c i), plShiftSetoid_mk_eq_mk_iff]
  refine ⟨fun y => -(k (inv (simplexFaceIso (n + 1) _) y) + k' (inv (simplexFaceIso (n + 1) _) y)),
    (hk.addCircle_add hk').addCircle_neg.comp (Iso.isPLMap _), fun y => ?_⟩
  rw [MFSet.singularFace_apply, ← hkG, hg _ hi, ← hkc, smul_smul, smul_smul,
    ← AddCircle.toCircle_add, ← AddCircle.toCircle_add]
  beta_reduce
  rw [add_assoc, neg_add_cancel, AddCircle.toCircle_zero, one_smul]
  -- The point of the face opposite to `i` read back through `simplexFaceIso` is `y`.
  exact congrArg _ (IsIso.inv_hom_id_apply _ y)

end SymplecticGeometry.CircleMFSet

end
