/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Iso
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.UniversalCurve
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import TauCeti.Analysis.Complex.RiemannSurface.Genus

/-!
# Stable trees of spheres as stable domain curves

A tree of spheres (`SymplecticGeometry.StableCurve.TreeCurve`) whose labels are split into
ordered and auxiliary ones is a marked nodal curve in Tau Ceti's presentation, with the Riemann
sphere as every component. This file names that conversion and shows that a tree of spheres is a
stable domain curve of genus `0` in the sense of `SymplecticGeometry.IsStableDomainCurve` exactly
when it is a stable tree. Both notions are the stability of the dual graph, so the proof compares
the two dual graphs and needs no automorphisms.

Conversely, every stable domain curve of genus `0` is isomorphic, by an isomorphism fixing every
mark, to the curve of a stable tree of spheres
(`SymplecticGeometry.StableCurve.TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve`). Its
Serre graph is a tree and its components have genus `0`, since the arithmetic genus is the sum of
the genera of the components and the first Betti number of the dual graph
(`SymplecticGeometry.IsPrestableDomain.isTree_serreGraph`,
`SymplecticGeometry.IsPrestableDomain.surfaceGenus_eq_zero`). Each component is then
biholomorphic to the Riemann sphere by Tau Ceti's
`TauCeti.RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint`, and the tree is
the curve carried along these biholomorphisms
(`TauCeti.NodalGluing.FlagPairData.mapComponents`, `TauCeti.NodalGluing.Iso.toMapComponents`).

An arrow between the curves of two trees `C` and `C'` may permute the auxiliary marks, by a
permutation `γ` of `R`. Relabelling the marks of `C` so that the mark of `l` is the old mark of
`(σ γ)⁻¹ l`, with `σ γ = Equiv.sumCongr (Equiv.refl N) γ`, makes such an arrow an isomorphism of
trees of spheres fixing every label, and conversely
(`SymplecticGeometry.StableCurve.TreeCurve.reindexIsoEquiv`). For stable trees this turns what is
known of isomorphisms of stable trees into statements about arrows: they exist exactly when the
points of `Moduli (N ⊕ R)` agree, there is at most one for each permutation, and they carry the
coordinates of the fibres of the universal curve.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.toAuxiliaryMarkedCurve`: a tree of spheres with
  labels in `N ⊕ R`, as a curve with ordered marks `N` and auxiliary marks `R`.
* `SymplecticGeometry.StableCurve.TreeCurve.reindexIsoEquiv`: the isomorphisms from a tree with
  its labels relabelled by a permutation `γ` of the auxiliary labels are the arrows of the
  curves with permutation `γ`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.isStableDomainCurve_toAuxiliaryMarkedCurve_iff`: a
  tree of spheres, with its labels split into ordered and auxiliary ones, is a stable curve of
  genus `0` exactly when it is a stable tree.
* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.isStableDomainCurve`: a stable tree of
  spheres, with its labels split into ordered and auxiliary ones, is a stable curve of genus `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve`: a
  stable curve of genus `0` is isomorphic, fixing every mark, to the curve of a stable tree.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_perm_eq_iff_toModuli_eq`: for stable trees,
  an arrow with permutation `γ` exists exactly when the relabelled tree and the target have the
  same point of `Moduli (N ⊕ R)`.
* `SymplecticGeometry.StableCurve.TreeCurve.subsingleton_perm_eq`,
  `SymplecticGeometry.StableCurve.TreeCurve.hom_ext_of_perm_eq`: an arrow from the curve of a
  stable tree is determined by its permutation.
* `SymplecticGeometry.StableCurve.TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph_toIso`: an
  arrow carries `fiberHomeomorph` of the relabelled tree to that of the target.
* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_apply_eq_of_det_eq_zero`: two points that an
  arrow to the curve of a tree carries to one component, with dependent homogeneous coordinates,
  are equal.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Remark 3.9, for the genus of a nodal curve.
-/

public section

noncomputable section

open TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace StableCurve.TreeCurve

/-- A tree of spheres whose labels are split into `N` and `R`, as a marked nodal curve with the
Riemann sphere as every component, the labels in `N` as ordered marks and those in `R` as
auxiliary marks. It is reducible, so that the instances of `OnePoint ℂ` and of the tree apply to
its components and nodes. -/
abbrev toAuxiliaryMarkedCurve {N R : Type*} (C : TreeCurve (N ⊕ R)) :
    AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R :=
  ⟨C.V, C.Flag, fun _ ↦ OnePoint ℂ, C.data, C.marking⟩

/-- **A tree of spheres is a stable domain curve exactly when it is a stable tree.** A tree of
spheres whose labels are split into `n` ordered and `r` auxiliary ones, seen as a marked nodal
curve with these labels, is a stable domain curve of arithmetic genus `0` exactly when it is
stable as a tree: both say that its dual graph, every component having genus `0`, is stable. -/
theorem isStableDomainCurve_toAuxiliaryMarkedCurve_iff {n r : ℕ}
    {C : TreeCurve (Fin n ⊕ Fin r)} :
    IsStableDomainCurve 0 C.toAuxiliaryMarkedCurve ↔ C.IsStable :=
  ⟨fun h ↦ C.isStable_def.mpr
      (by simpa only [RiemannSurface.surfaceGenus_onePoint_complex] using h.isStable_dualGraph),
    fun hC ↦ .mk
      (by
        simpa only [RiemannSurface.surfaceGenus_onePoint_complex] using C.arithmeticGenus_dualGraph)
      (by simpa only [RiemannSurface.surfaceGenus_onePoint_complex] using C.isStable_def.mp hC)⟩

/-- **A stable tree of spheres is a stable curve of genus `0`.** A stable tree of spheres whose
labels are split into `n` ordered and `r` auxiliary ones, seen as a marked nodal curve with these
labels, is a stable domain curve of arithmetic genus `0`. -/
theorem IsStable.isStableDomainCurve {n r : ℕ} {C : TreeCurve (Fin n ⊕ Fin r)}
    (hC : C.IsStable) : IsStableDomainCurve 0 C.toAuxiliaryMarkedCurve :=
  isStableDomainCurve_toAuxiliaryMarkedCurve_iff.mpr hC

/-- **A stable curve of genus `0` is a stable tree of spheres.** Every stable domain curve of
arithmetic genus `0` with `n` ordered and `r` auxiliary marks is isomorphic, by an isomorphism
that fixes every mark, to the curve `T.toAuxiliaryMarkedCurve` of a stable tree of spheres `T`.
This is the converse of
`SymplecticGeometry.StableCurve.TreeCurve.IsStable.isStableDomainCurve`. -/
theorem exists_treeCurve_iso_of_isStableDomainCurve {n r : ℕ}
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)} (hC : IsStableDomainCurve 0 C) :
    ∃ T : TreeCurve (Fin n ⊕ Fin r), T.IsStable ∧
      ∃ e : C ⟶ T.toAuxiliaryMarkedCurve, e.perm = 1 := by
  have hP := hC.isPrestableDomain
  obtain ⟨_, _, _, _, _, _, _, _, _, -⟩ := isPrestableDomain_iff.mp hP
  have e i : C.X i ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    (RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint.mp
      (hP.surfaceGenus_eq_zero i)).some
  let f := Iso.toMapComponents (d := C.data) e
  let T : TreeCurve (Fin n ⊕ Fin r) :=
    { V := C.ι
      Flag := C.Flag
      data := C.data.mapComponents fun i ↦ (e i).toEquiv
      marking := C.marking.map f
      isTree := (FlagPairData.serreGraph_mapComponents _ _).symm ▸ hP.isTree_serreGraph }
  refine ⟨T, ?_, AuxiliaryIso.ofMap f C.marking,
    (AuxiliaryIso.perm_ofMap f C.marking).trans Equiv.Perm.one_def.symm⟩
  -- The instance of `TreeCurve` is not found through the `let`.
  have : ConnectedSpace (GluedCurve T.data) :=
    connectedSpace_gluedCurve_of_connected T.isTree.connected
  -- The stability of the dual graph is carried along `f`, every genus being `0` on both sides.
  exact T.isStable_def.mpr <| ((f.toDualGraphIso (m := C.marking) (m' := T.marking)
    (g' := fun _ ↦ 0) (fun i ↦ (hP.surfaceGenus_eq_zero i).symm)
    fun l ↦ (C.marking.point_map f l).symm).isStable_iff).mp hC.isStable_dualGraph

/-! ### Arrows as isomorphisms of relabelled trees -/

section Relabel

variable {N R : Type*} {C C' : TreeCurve (N ⊕ R)} {γ : Equiv.Perm R}

/-- **Arrows with a given permutation are isomorphisms of a relabelled tree.** For trees of
spheres `C` and `C'` with labels in `N ⊕ R` and a permutation `γ` of `R`, the isomorphisms of
trees of spheres to `C'` from `C` with its marks relabelled so that the mark of `l` is the mark
of `(σ γ)⁻¹ l` of `C`, where `σ γ = Equiv.sumCongr (Equiv.refl N) γ`, are the arrows
`C.toAuxiliaryMarkedCurve ⟶ C'.toAuxiliaryMarkedCurve` whose permutation is `γ`. Both have the
same isomorphism of nodal curves (`toIso_coe_reindexIsoEquiv_apply`,
`toIso_reindexIsoEquiv_symm_apply`). -/
def reindexIsoEquiv (C C' : TreeCurve (N ⊕ R)) (γ : Equiv.Perm R) :
    (C.reindex (Equiv.sumCongr (Equiv.refl N) γ⁻¹).toEmbedding).Iso C' ≃
      {e : C.toAuxiliaryMarkedCurve ⟶ C'.toAuxiliaryMarkedCurve // e.perm = γ} where
  toFun f := ⟨⟨f.toIso, γ, fun a ↦ by
      -- `exact` sees through `data_reindex`, which holds by definition.
      have h := f.apply_point (.inl a)
      simp only [marking_point_reindex, Equiv.coe_toEmbedding, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.refl_apply, ← AuxiliaryIso.coe_toIso] at h
      exact h, fun j ↦ by
      have h := f.apply_point (.inr (γ j))
      simp only [marking_point_reindex, Equiv.coe_toEmbedding, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.Perm.inv_def, Equiv.symm_apply_apply, ← AuxiliaryIso.coe_toIso] at h
      exact h⟩, rfl⟩
  invFun e := Iso.mk' e.val.toIso fun l ↦ by
    -- `exact` sees through `data_reindex` and `AuxiliaryIso.coe_toIso`, which hold by definition:
    -- the gluing data of the relabelled tree is not syntactically that of `C`.
    rcases l with a | j
    · simp only [marking_point_reindex, Equiv.coe_toEmbedding, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.refl_apply]
      exact e.val.apply_inl a
    · have h := e.val.apply_inr (γ⁻¹ j)
      rw [e.property, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
      simp only [marking_point_reindex, Equiv.coe_toEmbedding, Equiv.sumCongr_apply,
        Sum.map_inr]
      exact h
  left_inv f := AuxiliaryIso.toIso_injective (Iso.toIso_mk' ..)
  right_inv e := Subtype.ext (AuxiliaryIso.toIso_injective (Iso.toIso_mk' ..))

/-- The arrow of an isomorphism of the relabelled tree has the same isomorphism of nodal
curves. -/
@[simp]
theorem toIso_coe_reindexIsoEquiv_apply
    (f : (C.reindex (Equiv.sumCongr (Equiv.refl N) γ⁻¹).toEmbedding).Iso C') :
    (reindexIsoEquiv C C' γ f).val.toIso = f.toIso :=
  (rfl)

/-- The isomorphism of the relabelled tree of an arrow has the same isomorphism of nodal
curves. -/
@[simp]
theorem toIso_reindexIsoEquiv_symm_apply
    (e : {e : C.toAuxiliaryMarkedCurve ⟶ C'.toAuxiliaryMarkedCurve // e.perm = γ}) :
    ((reindexIsoEquiv C C' γ).symm e).toIso = e.val.toIso :=
  Iso.toIso_mk' ..

variable [Fintype N] [Fintype R]

/-- **An arrow carries the fibre coordinates of the relabelled tree.** For an arrow `e` between
the curves of stable trees of spheres `C` and `C'`, `fiberHomeomorph` of `C'` at the image under
`e` of a point `x` of the glued curve of `C` is `fiberHomeomorph` at `x` of `C` with its marks
relabelled by the permutation of `e`, as in `reindexIsoEquiv`. -/
theorem coe_fiberHomeomorph_gluedCurveHomeomorph_toIso [DecidableEq N] [DecidableEq R]
    (e : C.toAuxiliaryMarkedCurve ⟶ C'.toAuxiliaryMarkedCurve) (hC : C.IsStable)
    (hC' : C'.IsStable) (x : GluedCurve C.data) :
    (fiberHomeomorph hC' (e.toIso.gluedCurveHomeomorph x) : Moduli (Option (N ⊕ R))) =
      fiberHomeomorph ((isStable_reindex_equiv_iff C
        (Equiv.sumCongr (Equiv.refl N) e.perm⁻¹)).2 hC) x := by
  have h := coe_fiberHomeomorph_gluedCurveHomeomorph
    ((reindexIsoEquiv C C' e.perm).symm ⟨e, rfl⟩)
    ((isStable_reindex_equiv_iff C (Equiv.sumCongr (Equiv.refl N) e.perm⁻¹)).2 hC) hC' x
  rwa [toIso_reindexIsoEquiv_symm_apply] at h

/-- **Arrows with a given permutation exist exactly when the points agree.** For stable trees of
spheres `C` and `C'`, there is an arrow `C.toAuxiliaryMarkedCurve ⟶ C'.toAuxiliaryMarkedCurve`
with permutation `γ` exactly when `C`, with its marks relabelled as in `reindexIsoEquiv`, and
`C'` have the same point of `Moduli (N ⊕ R)`. -/
theorem exists_perm_eq_iff_toModuli_eq (hC : C.IsStable) (hC' : C'.IsStable) :
    (∃ e : C.toAuxiliaryMarkedCurve ⟶ C'.toAuxiliaryMarkedCurve, e.perm = γ) ↔
      (C.reindex (Equiv.sumCongr (Equiv.refl N) γ⁻¹).toEmbedding).toModuli
        ((isStable_reindex_equiv_iff C _).2 hC) = C'.toModuli hC' := by
  rw [← nonempty_iso_iff_toModuli_eq, (reindexIsoEquiv C C' γ).nonempty_congr, nonempty_subtype]

/-- **There is at most one arrow with a given permutation** from the curve of a stable tree of
spheres to the curve of a tree of spheres. -/
theorem subsingleton_perm_eq (hC : C.IsStable) :
    Subsingleton {e : C.toAuxiliaryMarkedCurve ⟶ C'.toAuxiliaryMarkedCurve // e.perm = γ} :=
  have := Iso.subsingleton_of_isStable (C' := C')
    ((isStable_reindex_equiv_iff C (Equiv.sumCongr (Equiv.refl N) γ⁻¹)).2 hC)
  (reindexIsoEquiv C C' γ).symm.subsingleton

/-- **An arrow from the curve of a stable tree of spheres is determined by its permutation.** -/
theorem hom_ext_of_perm_eq (hC : C.IsStable)
    {e e' : C.toAuxiliaryMarkedCurve ⟶ C'.toAuxiliaryMarkedCurve} (h : e.perm = e'.perm) :
    e = e' :=
  have := subsingleton_perm_eq (C' := C') (γ := e'.perm) hC
  congrArg Subtype.val (Subsingleton.elim (⟨e, h⟩ : {e // e.perm = e'.perm}) ⟨e', rfl⟩)

end Relabel

/-- **Points with dependent images under an arrow to a tree are equal.** If an arrow `φ` from a
marked nodal curve to the curve of a tree of spheres `T` carries `P` and `Q` to points of one
component `a` of `T` with nonzero homogeneous coordinates `v` and `w`, and `v` and `w` are
dependent, then `P = Q`. -/
theorem eq_of_apply_eq_of_det_eq_zero {N R : Type*}
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R} {T : TreeCurve (N ⊕ R)}
    (φ : C ⟶ T.toAuxiliaryMarkedCurve) {P Q : Σ i, C.X i} {a : T.V} {v w : Fin 2 → ℂ}
    (hv : v ≠ 0) (hw : w ≠ 0) (hP : φ.toIso P = ⟨a, OnePoint.ofHomogeneous v⟩)
    (hQ : φ.toIso Q = ⟨a, OnePoint.ofHomogeneous w⟩) (h : (Matrix.of ![v, w]).det = 0) :
    P = Q :=
  EquivLike.injective φ.toIso <| by
    rw [hP, hQ, (OnePoint.ofHomogeneous_eq_ofHomogeneous_iff hv hw).2 h]

end StableCurve.TreeCurve

end SymplecticGeometry

end

end
