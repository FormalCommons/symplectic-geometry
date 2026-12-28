/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Singular
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.SimplexLift
import SymplecticGeometry.Topology.FiberBundle.SerreFibration

/-!
# The standard simplicial circle MF-set

Let `E : Type` carry a jointly continuous action of `Circle` whose orbit projection is a
principal `Circle`-bundle, given by a proof `hE` of `SymplecticGeometry.HasPrincipalOrbitBundle`.
The **standard simplicial circle MF-set** `SymplecticGeometry.CircleMFSet.simplicial hE` has as
MF-set of bases the MF-set `SymplecticGeometry.MFSet.singular (E ⧸ Circle)` of singular
simplices of the orbit space, and as space `E`. Its map at a singular simplex `(n, f)` is a
continuous lift `SymplecticGeometry.CircleMFSet.simplicialLift hE n f` of `f` to `E`, chosen by
strong induction on `n` so that on each proper face it differs from the lift chosen at the face
of `f` by a piecewise-linear map to the circle. The inductive step is
`SymplecticGeometry.CircleMFSet.exists_lift_simplex_smul_of_faces`, applied to the lifts already
chosen at the faces of `f`; the face shifts at the greatest strata are `0`. Since the action is
free, the face shifts are the only ones that fit the maps
(`SymplecticGeometry.CircleMFSet.faceShift_eq_of_smul_map`).

So every singular simplex of `E ⧸ Circle` is an index of the standard simplicial circle MF-set,
exactly once. Its MF-set of bases is `MFSet.singular (E ⧸ Circle)` by definition
(`SymplecticGeometry.CircleMFSet.simplicial_base`), so the morphism
`SymplecticGeometry.MFSet.singularToSimplicial (E ⧸ Circle)`, which forgets the singular simplex,
compares it with the standard simplicial MF-set `SymplecticGeometry.MFSet.simplicial`. This is the
circle MF-set of the proof of [Pardon2016, Lemma 8.7.10]. Pardon approximates singular simplices
by piecewise-linear ones; here the maps to `E` are only continuous, as
`design/circle-implicit-atlases.md` (Decision 3) explains.

## Main definitions

* `SymplecticGeometry.CircleMFSet.simplicialLift`: the lifts of the singular simplices of
  `E ⧸ Circle`, chosen by induction on the dimension.
* `SymplecticGeometry.CircleMFSet.simplicial`: the standard simplicial circle MF-set.

## Main results

* `SymplecticGeometry.CircleMFSet.mk_simplicialLift_apply`,
  `SymplecticGeometry.CircleMFSet.mk_simplicial_map_apply`: the lift of a singular simplex `f`
  lies over `f`.
* `SymplecticGeometry.CircleMFSet.exists_isPLMap_smul_simplicialLift_simplexFaceIso`: on each
  proper face, the lift differs from the lift of the face by a piecewise-linear shift.
* `SymplecticGeometry.CircleMFSet.simplicial_base`,
  `SymplecticGeometry.CircleMFSet.simplicial_faceIdx`,
  `SymplecticGeometry.CircleMFSet.simplicial_map`: the indices and face indices are the singular
  simplices of `E ⧸ Circle` and their faces, and the maps are the lifts.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section


namespace SymplecticGeometry.CircleMFSet

open CategoryTheory MulAction PLCell OrderedTriangulation

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  (hE : HasPrincipalOrbitBundle Circle E)

/-- The **lift of a singular simplex** `f : simplex n → E ⧸ Circle` to `E` in the standard
simplicial circle MF-set, chosen by strong induction on `n`: a continuous lift of `f` that on the
face at each proper set `V` of vertices is a piecewise-linear shift of the lift chosen at the face
`MFSet.singularFace f V`, read through `PLCell.simplexFaceIso n V`. Such a lift exists
(`CircleMFSet.mk_simplicialLift_apply`,
`CircleMFSet.exists_isPLMap_smul_simplicialLift_simplexFaceIso`). It is chosen with
`Classical.epsilon`, which needs some continuous map to `E`: here a lift of `f`
(`TauCeti.MapFiber.Atlas.exists_lift_stdSimplex`). -/
def simplicialLift (n : ℕ) (f : C(simplex.{0} n, orbitRel.Quotient Circle E)) :
    C(simplex.{0} n, E) :=
  haveI : Nonempty C(simplex.{0} n, E) :=
    let ⟨A, _⟩ := hasPrincipalOrbitBundle_def.1 hE
    ⟨(A.exists_lift_stdSimplex Quotient.mk_surjective f).choose⟩
  Classical.epsilon fun G : C(simplex.{0} n, E) =>
    (∀ x, (Quotient.mk _ (G x) : orbitRel.Quotient Circle E) = f x) ∧
      ∀ V (_ : V ≠ ⊤), ∃ k : (simplex.{0} n).face V → AddCircle (1 : ℝ),
        ((simplex.{0} n).face V).triangulation.IsPLMap addCircle k ∧
          ∀ x, (k x).toCircle •
            simplicialLift (V.val.card - 1) (MFSet.singularFace f V) (simplexFaceIso n V x) =
              G x.val
termination_by n
decreasing_by exact simplex_card_sub_one_lt ‹_›

omit [ContinuousSMul Circle E] in
/-- The lifts `CircleMFSet.simplicialLift`, indexed by the singular simplices of `E ⧸ Circle`,
read through the cast of standard simplices along an equality of singular simplices. -/
theorem simplicialLift_eqToHom_apply {i j : (MFSet.singular (orbitRel.Quotient Circle E)).ι}
    (h : j = i) (x : (MFSet.singular (orbitRel.Quotient Circle E)).cell j) :
    simplicialLift hE i.1.down i.2
        (eqToHom (congrArg (MFSet.singular (orbitRel.Quotient Circle E)).cell h) x) =
      simplicialLift hE j.1.down j.2 x := by
  subst h
  rw [eqToHom_refl, CategoryTheory.id_apply]

/-- The lifts `CircleMFSet.simplicialLift` lift the singular simplices, and on each proper face
they are piecewise-linear shifts of the lifts of the faces. -/
private theorem simplicialLift_spec (n : ℕ) (f : C(simplex.{0} n, orbitRel.Quotient Circle E)) :
    (∀ x, (Quotient.mk _ (simplicialLift hE n f x) : orbitRel.Quotient Circle E) = f x) ∧
      ∀ V (_ : V ≠ ⊤), ∃ k : (simplex.{0} n).face V → AddCircle (1 : ℝ),
        ((simplex.{0} n).face V).triangulation.IsPLMap addCircle k ∧
          ∀ x, (k x).toCircle •
            simplicialLift hE (V.val.card - 1) (MFSet.singularFace f V) (simplexFaceIso n V x) =
              simplicialLift hE n f x.val := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [simplicialLift]
  refine Classical.epsilon_spec (p := fun G : C(simplex.{0} n, E) =>
    (∀ x, (Quotient.mk _ (G x) : orbitRel.Quotient Circle E) = f x) ∧ _) ?_
  -- The lifts already chosen at the proper faces; the value at `⊤` plays no part.
  let g (V : (simplex.{0} n).Idx) : (simplex.{0} n).face V → E :=
    if V = ⊤ then fun x => (f x.val).out else
      fun x => simplicialLift hE (V.val.card - 1) (MFSet.singularFace f V) (simplexFaceIso n V x)
  have hg (V) (hV : V ≠ ⊤) (x) : g V x =
      simplicialLift hE (V.val.card - 1) (MFSet.singularFace f V) (simplexFaceIso n V x) := by
    simp only [g, hV, ↓reduceIte]
  obtain ⟨G, hGf, hG⟩ := exists_lift_simplex_smul_of_faces.{0} hE f g
    (fun V hV => by
      simp only [g, hV, ↓reduceIte]
      exact (ContinuousMap.continuous _).comp
        (map_continuous (ConcreteCategory.hom (simplexFaceIso n V))))
    (fun V hV x => by
      rw [hg V hV, (ih _ (simplex_card_sub_one_lt hV) _).1, MFSet.singularFace_apply]
      exact congrArg f (congrArg Subtype.val (IsIso.hom_inv_id_apply _ x)))
    (fun V W hWV hV => by
      by_cases hWV' : W = V
      · subst hWV'
        -- The point `⟨x.val, _⟩` of the face at `W` is `x`, by eta for subtypes.
        exact ⟨0, isPLMap_const _ _ 0, fun x => by
          rw [Pi.zero_apply, AddCircle.toCircle_zero, one_smul]; rfl⟩
      · -- `W` is a proper face of the face at `V`: use the shift of the lift chosen at
        -- `singularFace f V`, at the image `u` of `W`, through the face of `simplexFaceIso n V`.
        let t : ((simplex.{0} n).face V).Idx := ⟨W, hWV⟩
        have hu : (simplexFaceIso n V).idxIso t ≠ ⊤ := fun h => hWV' (congrArg Subtype.val
          ((simplexFaceIso n V).idxIso.injective
            (h.trans (simplexFaceIso n V).idxIso.map_top.symm)))
        obtain ⟨k, hk, hkL⟩ :=
          (ih _ (simplex_card_sub_one_lt hV) (MFSet.singularFace f V)).2 _ hu
        let ψ := inv ((simplex.{0} n).faceFaceIso V t) ≫ Iso.face (simplexFaceIso n V) t
        refine ⟨fun x => k (ψ x), hk.comp (Iso.isPLMap ψ), fun x => ?_⟩
        set z := inv ((simplex.{0} n).faceFaceIso V t) x
        have hz : x.val = z.val.val :=
          (congrArg Subtype.val
            (IsIso.inv_hom_id_apply ((simplex.{0} n).faceFaceIso V t) x)).symm.trans
            (faceFaceIso_apply_coe _ _ _ z)
        have hy : (ψ x).val = simplexFaceIso n V z.val :=
          (congrArg Subtype.val (CategoryTheory.comp_apply _ _ x)).trans (Iso.face_apply_coe _ _ _)
        refine ((congrArg (_ • ·) (hg W (ne_top_of_le_ne_top hV hWV) x)).trans ?_).trans
          (hg V hV _).symm
        refine Eq.trans ?_ ((hkL (ψ x)).trans (congrArg _ (hy.trans
          (congrArg _ (Subtype.ext hz.symm)))))
        refine congrArg _ (Eq.trans ?_ (simplicialLift_eqToHom_apply hE
          ((MFSet.singular (orbitRel.Quotient Circle E)).faceIdx_faceIdx ⟨⟨n⟩, f⟩ V t) _))
        exact congrArg _ ((MFSet.singular (orbitRel.Quotient Circle E)).faceIso_faceIso_apply_of_eq
          (i := ⟨⟨n⟩, f⟩) (s := V) (t := t) z rfl rfl
          ((MFSet.singular (orbitRel.Quotient Circle E)).faceIdx_faceIdx ⟨⟨n⟩, f⟩ V t) (ψ x) hy x
          hz).symm)
  exact ⟨G, hGf, fun V hV => by simpa only [hg V hV] using hG V hV⟩

/-- The lift of a singular simplex `f` lies over `f`. -/
@[simp]
theorem mk_simplicialLift_apply (n : ℕ) (f : C(simplex.{0} n, orbitRel.Quotient Circle E))
    (x : simplex.{0} n) :
    (Quotient.mk _ (simplicialLift hE n f x) : orbitRel.Quotient Circle E) = f x :=
  (simplicialLift_spec hE n f).1 x

/-- On the face at a proper set `V` of vertices, the lift of a singular simplex `f` is a
piecewise-linear shift of the lift of the face `MFSet.singularFace f V`, read through
`PLCell.simplexFaceIso n V`. -/
theorem exists_isPLMap_smul_simplicialLift_simplexFaceIso (n : ℕ)
    (f : C(simplex.{0} n, orbitRel.Quotient Circle E)) {V : (simplex.{0} n).Idx} (hV : V ≠ ⊤) :
    ∃ k : (simplex.{0} n).face V → AddCircle (1 : ℝ),
      ((simplex.{0} n).face V).triangulation.IsPLMap addCircle k ∧
        ∀ x, (k x).toCircle •
          simplicialLift hE (V.val.card - 1) (MFSet.singularFace f V) (simplexFaceIso n V x) =
            simplicialLift hE n f x.val :=
  (simplicialLift_spec hE n f).2 V hV

/-- At every face of a singular simplex, including the greatest one, the face identification of
`MFSet.singular (E ⧸ Circle)` moves the lifts `CircleMFSet.simplicialLift` by a piecewise-linear
shift: `0` at the greatest face, and the shift of
`CircleMFSet.exists_isPLMap_smul_simplicialLift_simplexFaceIso` at the others. -/
theorem exists_isPLMap_smul_simplicialLift_faceIso
    (i : (MFSet.singular (orbitRel.Quotient Circle E)).ι)
    (s : ((MFSet.singular (orbitRel.Quotient Circle E)).cell i).Idx) :
    ∃ c : ((MFSet.singular (orbitRel.Quotient Circle E)).cell i).face s → AddCircle (1 : ℝ),
      (((MFSet.singular (orbitRel.Quotient Circle E)).cell i).face s).triangulation.IsPLMap
        addCircle c ∧
      ∀ x, (c x).toCircle •
          simplicialLift hE ((MFSet.singular (orbitRel.Quotient Circle E)).faceIdx i s).1.down
            ((MFSet.singular (orbitRel.Quotient Circle E)).faceIdx i s).2
            ((MFSet.singular (orbitRel.Quotient Circle E)).faceIso i s x) =
        simplicialLift hE i.1.down i.2 x.val := by
  by_cases hs : s = ⊤
  · subst hs
    refine ⟨0, isPLMap_const _ _ 0, fun x => ?_⟩
    rw [Pi.zero_apply, AddCircle.toCircle_zero, one_smul, MFSet.faceIso_top_apply,
      simplicialLift_eqToHom_apply]
    exact ((MFSet.singular (orbitRel.Quotient Circle E)).faceIdx_top i).symm
  · exact exists_isPLMap_smul_simplicialLift_simplexFaceIso hE i.1.down i.2 hs

/-- The **standard simplicial circle MF-set** of a space `E` with a jointly continuous action of
`Circle` whose orbit projection is a principal `Circle`-bundle: its MF-set of bases is the MF-set
`MFSet.singular (E ⧸ Circle)` of singular simplices of the orbit space, its space is `E`, its map
at a singular simplex `(n, f)` is the lift `CircleMFSet.simplicialLift hE n f` of `f`, and its
face shifts are the piecewise-linear shifts between these lifts
(`CircleMFSet.exists_isPLMap_smul_simplicialLift_faceIso`), which are unique since the action is
free (`CircleMFSet.faceShift_eq_of_smul_map`). -/
@[expose, implicit_reducible]
def simplicial : CircleMFSet.{0} where
  base := MFSet.singular (orbitRel.Quotient Circle E)
  space := E
  hasPrincipalOrbitBundle := hE
  map i := simplicialLift hE i.1.down i.2
  faceShift i s := (exists_isPLMap_smul_simplicialLift_faceIso hE i s).choose
  isPLMap_faceShift i s := (exists_isPLMap_smul_simplicialLift_faceIso hE i s).choose_spec.1
  smul_map_faceIso i s := (exists_isPLMap_smul_simplicialLift_faceIso hE i s).choose_spec.2

/-- The MF-set of bases of the standard simplicial circle MF-set is the MF-set of singular
simplices of the orbit space; so its indices are the singular simplices of `E ⧸ Circle`. -/
@[simp]
theorem simplicial_base : (simplicial hE).base = MFSet.singular (orbitRel.Quotient Circle E) :=
  (rfl)

/-- The space of the standard simplicial circle MF-set is `E`. -/
@[simp]
theorem simplicial_space : (simplicial hE).space = E :=
  (rfl)

/-- The face of a singular simplex `(n, f)` at a nonempty set `V` of vertices, in the standard
simplicial circle MF-set, has the index `(V.card - 1, MFSet.singularFace f V)`. -/
@[simp]
theorem simplicial_faceIdx (i : (simplicial hE).base.ι) (V : ((simplicial hE).base.cell i).Idx) :
    (simplicial hE).base.faceIdx i V = ⟨⟨V.val.card - 1⟩, MFSet.singularFace i.2 V⟩ :=
  (rfl)

/-- The map of the standard simplicial circle MF-set at a singular simplex `(n, f)` is the lift
`CircleMFSet.simplicialLift hE n f`. -/
theorem simplicial_map (i : (simplicial hE).base.ι) :
    (simplicial hE).map i = simplicialLift hE i.1.down i.2 :=
  (rfl)

/-- The map of the standard simplicial circle MF-set at a singular simplex `(n, f)` lies over
`f`. -/
@[simp]
theorem mk_simplicial_map_apply (i : (simplicial hE).base.ι) (x : (simplicial hE).base.cell i) :
    (Quotient.mk _ ((simplicial hE).map i x) : orbitRel.Quotient Circle E) = i.2 x :=
  mk_simplicialLift_apply hE i.1.down i.2 x

end SymplecticGeometry.CircleMFSet

end
