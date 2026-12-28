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
(`SymplecticGeometry.CircleMFSet.plShiftFace`) at every common face of the two faces are the
same. Then some continuous lift `G` of `f` has the face `c i` opposite to each vertex `i`
(`SymplecticGeometry.CircleMFSet.exists_plShiftFace_stdSimplexFacet_eq`). This is the form, on
classes, of `SymplecticGeometry.CircleMFSet.exists_lift_simplex_smul_of_faces`, the inductive
step in the proof of [Pardon2016, Lemma 8.7.10].

The faces of a class at a face of the face at `V` are read on the simplex itself through
`SymplecticGeometry.PLCell.simplexFaceIso_face_comp_simplexFaceIso`
(`SymplecticGeometry.CircleMFSet.exists_isPLMap_smul_out_plShiftFace_simplexFaceIso`), so that
two classes with the same face there have representatives that differ by a piecewise-linear
shift on that face of the simplex
(`SymplecticGeometry.CircleMFSet.exists_isPLMap_smul_out_of_plShiftFace_eq`). The lift is then
given by `SymplecticGeometry.CircleMFSet.exists_lift_simplex_smul_of_faces`, applied to the
representative of the class at a face of codimension one that contains each proper face.

## Main results

* `SymplecticGeometry.CircleMFSet.exists_isPLMap_smul_out_of_plShiftFace_eq`: classes on two
  faces with the same face at a common face have representatives that differ by a
  piecewise-linear shift there.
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

variable {E : Type} [TopologicalSpace E] [MulAction Circle E]

/-- Equal pairs of a dimension and a class up to piecewise-linear shifts have the same chosen
representatives, read through the cast `eqToHom` of standard simplices. -/
private theorem out_eqToHom_of_sigma_mk_eq {m m' : ℕ} {r : Quotient (plShiftSetoid E m)}
    {r' : Quotient (plShiftSetoid E m')}
    (h : (⟨m, r⟩ : Σ m : ℕ, Quotient (plShiftSetoid E m)) = ⟨m', r'⟩) (hm : m = m')
    (y : simplex.{0} m) : r'.out (eqToHom (congrArg simplex hm) y) = r.out y := by
  subst hm
  obtain rfl := eq_of_heq (Sigma.mk.inj h).2
  rw [eqToHom_refl, id_apply]

/-- Let `q` be a class of maps from the standard simplex of the face at `V` of the standard
`n`-simplex, and `W ≤ V`. On the face at `W` of the simplex, the chosen representative of `q`,
read through `PLCell.simplexFaceIso n V`, is a piecewise-linear shift of the chosen
representative of the face of `q` at the image of `W` under that identification, read through
`PLCell.simplexFaceIso n W` and the cast `eqToHom` of standard simplices of equal dimensions. -/
theorem exists_isPLMap_smul_out_plShiftFace_simplexFaceIso {n : ℕ} {V W : (simplex.{0} n).Idx}
    (hWV : W ≤ V) (q : Quotient (plShiftSetoid E (V.val.card - 1))) :
    ∃ k : (simplex.{0} n).face W → AddCircle (1 : ℝ),
      ((simplex.{0} n).face W).triangulation.IsPLMap addCircle k ∧
        ∀ x, (k x).toCircle • (plShiftFace q ((simplexFaceIso n V).idxIso ⟨W, hWV⟩)).out
            (eqToHom (congrArg simplex
              (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V ⟨W, hWV⟩))).symm
              (simplexFaceIso n W x)) =
          q.out (simplexFaceIso n V ⟨x.val, x.property.trans hWV⟩) := by
  let t : ((simplex.{0} n).face V).Idx := ⟨W, hWV⟩
  obtain ⟨c, hc, hcq⟩ := exists_isPLMap_smul_out_plShiftFace q ((simplexFaceIso n V).idxIso t)
  let ψ := inv ((simplex.{0} n).faceFaceIso V t) ≫ Iso.face (simplexFaceIso n V) t
  refine ⟨fun x => c (ψ x), hc.comp (Iso.isPLMap ψ), fun x => ?_⟩
  have hF := ConcreteCategory.congr_hom (simplexFaceIso_face_comp_simplexFaceIso V t)
    (inv ((simplex.{0} n).faceFaceIso V t) x)
  simp only [ConcreteCategory.comp_apply, IsIso.inv_hom_id_apply] at hF
  have hx : simplexFaceIso _ ((simplexFaceIso n V).idxIso t) (ψ x) =
      eqToHom (congrArg simplex
        (congrArg (· - 1) (card_coe_simplexFaceIso_idxIso_apply V t))).symm
        (simplexFaceIso n W x) := by
    rw [← hF, ← ConcreteCategory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
      id_apply]
    exact congrArg _ (CategoryTheory.comp_apply _ _ x)
  -- The point of the face at `V` under `ψ x` is `x`.
  have hψ : (ψ x).val = simplexFaceIso n V ⟨x.val, x.property.trans hWV⟩ := by
    rw [CategoryTheory.comp_apply, Iso.face_apply_coe]
    congr 1
    exact Subtype.ext (by rw [← faceFaceIso_apply_coe, IsIso.inv_hom_id_apply])
  rw [← hx, hcq, hψ]

/-- Let `q` and `q'` be classes of maps from the standard simplices of the faces at `V` and `V'`
of the standard `n`-simplex, whose faces at a common face `W` of the two are the same, as pairs
of a dimension and a class. Then on the face at `W` of the simplex, the chosen representative of
`q'`, read through `PLCell.simplexFaceIso n V'`, is a piecewise-linear shift of that of `q`, read
through `PLCell.simplexFaceIso n V`. -/
theorem exists_isPLMap_smul_out_of_plShiftFace_eq {n : ℕ} {V V' W : (simplex.{0} n).Idx}
    (hV : W ≤ V) (hV' : W ≤ V') (q : Quotient (plShiftSetoid E (V.val.card - 1)))
    (q' : Quotient (plShiftSetoid E (V'.val.card - 1)))
    (h : (⟨_, plShiftFace q ((simplexFaceIso n V).idxIso ⟨W, hV⟩)⟩ :
        Σ m : ℕ, Quotient (plShiftSetoid E m)) =
      ⟨_, plShiftFace q' ((simplexFaceIso n V').idxIso ⟨W, hV'⟩)⟩) :
    ∃ k : (simplex.{0} n).face W → AddCircle (1 : ℝ),
      ((simplex.{0} n).face W).triangulation.IsPLMap addCircle k ∧
        ∀ x, (k x).toCircle • q.out (simplexFaceIso n V ⟨x.val, x.property.trans hV⟩) =
          q'.out (simplexFaceIso n V' ⟨x.val, x.property.trans hV'⟩) := by
  obtain ⟨k, hk, hkq⟩ := exists_isPLMap_smul_out_plShiftFace_simplexFaceIso hV q
  obtain ⟨k', hk', hkq'⟩ := exists_isPLMap_smul_out_plShiftFace_simplexFaceIso hV' q'
  refine ⟨fun x => k' x - k x, hk'.addCircle_sub hk, fun x => ?_⟩
  rw [← hkq x, ← hkq' x, smul_smul, ← AddCircle.toCircle_add, sub_add_cancel,
    ← out_eqToHom_of_sigma_mk_eq h (congrArg Sigma.fst h), ← ConcreteCategory.comp_apply,
    eqToHom_trans]

variable [ContinuousSMul Circle E]

/-- **A lift with given classes on the faces of codimension one.** Let the orbit projection of
`E` be a principal `Circle`-bundle, `f` a continuous map from the standard `(n + 1)`-simplex to
`E ⧸ Circle`, and `c i`, for each vertex `i`, a class of maps from the standard simplex of the
face opposite to `i` to `E` up to piecewise-linear shifts, whose chosen representative lies over
the face `MFSet.singularFace f` of `f` there. Suppose that for any two vertices `i` and `j`, the
faces of `c i` and `c j` at every common face `W` of the faces opposite to `i` and `j` are the
same, as pairs of a dimension and a class. Then some continuous lift `G` of `f` has, opposite to
each vertex `i`, the face `c i` (`CircleMFSet.plShiftFace`). Since a class lies over a map
exactly when its chosen representative does (`CircleMFSet.mk_apply_eq_of_plShiftSetoid_mk_eq_mk`),
the class of `G` is a class over `f` whose faces of codimension one are the classes `c i`. -/
theorem exists_plShiftFace_stdSimplexFacet_eq (hE : HasPrincipalOrbitBundle Circle E) {n : ℕ}
    (f : C(simplex.{0} (n + 1), orbitRel.Quotient Circle E))
    (c : ∀ i : ULift.{0} (Fin (n + 2)),
      Quotient (plShiftSetoid E ((stdSimplexFacet i).val.card - 1)))
    (hcf : ∀ i y, (Quotient.mk _ ((c i).out y) : orbitRel.Quotient Circle E) =
      MFSet.singularFace f (stdSimplexFacet i) y)
    (hc : ∀ i j (W : (simplex.{0} (n + 1)).Idx) (hi : W ≤ stdSimplexFacet i)
      (hj : W ≤ stdSimplexFacet j),
      (⟨_, plShiftFace (c i) ((simplexFaceIso (n + 1) (stdSimplexFacet i)).idxIso ⟨W, hi⟩)⟩ :
          Σ m : ℕ, Quotient (plShiftSetoid E m)) =
        ⟨_, plShiftFace (c j) ((simplexFaceIso (n + 1) (stdSimplexFacet j)).idxIso ⟨W, hj⟩)⟩) :
    ∃ G : C(simplex.{0} (n + 1), E),
      (∀ x, (Quotient.mk _ (G x) : orbitRel.Quotient Circle E) = f x) ∧
        ∀ i, plShiftFace (Quotient.mk _ G) (stdSimplexFacet i) = c i := by
  classical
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
        (hWV.trans (hι V hV)) _ _ (hc _ _ W _ _)
      exact ⟨k, hk, fun x => by
        rw [hg W hW]; exact (hkg x).trans (hg V hV ⟨x.val, x.property.trans hWV⟩).symm⟩)
  refine ⟨G, hGf, fun i => ?_⟩
  have hi := stdSimplexFacet_ne_top i
  obtain ⟨k, hk, hkG⟩ := hG _ hi
  obtain ⟨k', hk', hkc⟩ := exists_isPLMap_smul_out_of_plShiftFace_eq le_rfl (hι _ hi) (c i) _
    (hc _ _ _ _ _)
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
