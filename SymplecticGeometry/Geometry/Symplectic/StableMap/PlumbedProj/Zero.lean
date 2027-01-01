/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Zero
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.MoveMoebius

/-!
# The plumbed curve at zero node positions and gluing parameters

Let `ζ : c.BranchCoordinates b₀` be Möbius coordinates at the branches of the nodes of the curve
over `b₀` of a chart `c` of genus `0`, and `x` a position of the auxiliary marks such that
`(0, 0, x)` is a parameter of the plumbed curve
(`CurveChart.BranchCoordinates.plumbingParameters`). With no node moved and no node glued, the
plumbed curve `ζ.plumbedCurve (0, 0, x) hp` is the curve over `b₀` with its auxiliary marks
replaced by the points `x j` (`AuxiliaryMarkedCurve.withAuxiliary`). This file gives the arrow
`ζ.plumbedCurveZeroIso hx hp` between them, and shows that its map of glued curves is the map
induced by `ζ.plumbedProj (0, 0, x) hp`.

The arrow is the composite of three isomorphisms of nodal curves:

* the arrow `c.fibreTreeIso b₀` from the curve over `b₀` to its tree of spheres
  `c.fibreTree b₀`;
* the identity of the normalization of `c.fibreTree b₀`, as an isomorphism onto the same tree
  with its special points moved to the points of the vectors `ζ.reglueVector`
  (`TreeCurve.moveSpecialPoints`). It is one since, with node positions `0`, the vector at the
  flag point of each branch is the vector `ζ.specialVector` of that flag point
  (`CurveChart.BranchCoordinates.reglueVector_zero_inl`), so the flag points do not move;
* the inverse of `TreeCurve.smoothingZeroIso`, from that tree to the smoothing of
  `c.fibreTree b₀` at gluing parameters `0`, which is the plumbed tree.

Its map of glued curves is computed by `TreeCurve.gluedCurveHomeomorph_smoothingIncl_zero`: the
map `TreeCurve.smoothingIncl` at gluing parameters `0`, which defines `ζ.plumbedProj`, is the
quotient map followed by the map of glued curves of the inverse of `TreeCurve.smoothingZeroIso`.

The arrow keeps every label: the marks of the curve with the auxiliary marks at `x` are carried
to the marks of the plumbed curve, as `ζ.plumbedProj` carries them
(`CurveChart.BranchCoordinates.plumbedProj_point_inl`,
`CurveChart.BranchCoordinates.plumbedProj_auxiliary`). Here it is shown on the normalizations,
where the marks of the tree with moved special points are the points of the vectors
`ζ.reglueVector` (`TreeCurve.marking_point_moveSpecialPoints`).

The route differs from moving the marks of the glued curve by `TreeCurve.moveMarks`: the vectors
`ζ.reglueVector` already put the auxiliary marks of the plumbed tree at the images of the points
`x j`, so no separate step moves them.

## Main definitions

* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedCurveZeroIso`: the arrow from the curve
  over `b₀` with its auxiliary marks at `x` to the plumbed curve at `(0, 0, x)`.
* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedCurveIsoOfEqZero`: the same arrow, onto
  the plumbed curve at a parameter `p` equal to `(0, 0, x)`.

## Main results

* `SymplecticGeometry.CurveChart.BranchCoordinates.gluedCurveHomeomorph_plumbedCurveZeroIso_mk`:
  its map of glued curves is the map induced by `ζ.plumbedProj (0, 0, x) hp`.
* `SymplecticGeometry.CurveChart.BranchCoordinates.gluedCurveHomeomorph_plumbedCurveIsoOfEqZero_mk`:
  the same at a parameter `p` equal to `(0, 0, x)`, where on the normalizations the arrow is
  `TreeCurve.smoothingNormalizationMap` after `c.fibreTreeIso b₀`
  (`SymplecticGeometry.CurveChart.BranchCoordinates.toIso_plumbedCurveIsoOfEqZero_apply`).
* `SymplecticGeometry.CurveChart.BranchCoordinates.perm_plumbedCurveZeroIso`: it permutes no
  auxiliary mark.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing
open OnePoint (ofHomogeneous ofHomogeneous_toHomogeneous)
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CurveChart

namespace BranchCoordinates

variable {n r : ℕ} {c : CurveChart 0 n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)
  {x : Fin r → Σ i, (c.fibre b₀).X i}

/-- The flag points of `c.fibreTree b₀` are the points of the vectors `ζ.reglueVector` at node
positions `0`. -/
private theorem flagPoint_eq_reglueVector_zero (e : (c.fibreTree b₀).Flag × Bool) :
    ofHomogeneous (ζ.reglueVector (c.fibreTreeIso b₀) 0 x (.inl e)) =
      (flagPoint (c.fibreTree b₀).data e).2 := by
  rw [ζ.reglueVector_zero_inl, ζ.ofHomogeneous_specialVector, Marking.specialPoint_inl]

/-- The isomorphism of nodal curves from the curve over `b₀` to the plumbed tree at `(0, 0, x)`:
the arrow `c.fibreTreeIso b₀`, the identity onto the tree `c.fibreTree b₀` with its special
points at the points of the vectors `ζ.reglueVector`, whose flag points have not moved
(`TreeCurve.moveSpecialPointsDataIso`), and the inverse of `TreeCurve.smoothingZeroIso`. -/
private def zeroIso (hp : ((0, 0, x) : ReglueParam c b₀) ∈ ζ.plumbingParameters) :
    NodalGluing.Iso 𝓘(ℂ) ∞ (c.fibre b₀).data (ζ.plumbedTree (0, 0, x) hp).data :=
  ((c.fibreTreeIso b₀).toIso.trans
    (StableCurve.TreeCurve.moveSpecialPointsDataIso _ ζ.flagPoint_eq_reglueVector_zero)).trans
    (StableCurve.TreeCurve.smoothingZeroIso (C := c.fibreTree b₀)
      ⟨_, neckDiscs_of_mem_plumbingParameters hp⟩
      (eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp)).toIso.symm

/-- The isomorphism `zeroIso` is the arrow `c.fibreTreeIso b₀` followed by the inverse of
`TreeCurve.smoothingZeroIso`. -/
private theorem zeroIso_apply (hp : ((0, 0, x) : ReglueParam c b₀) ∈ ζ.plumbingParameters)
    (z : Σ i, (c.fibre b₀).X i) :
    ζ.zeroIso hp z = (StableCurve.TreeCurve.smoothingZeroIso (C := c.fibreTree b₀)
      ⟨_, neckDiscs_of_mem_plumbingParameters hp⟩
      (eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp)).toIso.symm
        ((c.fibreTreeIso b₀).toIso z) :=
  -- Composed as terms: the plumbed tree is the smoothing at gluing parameters `0` only up to
  -- unfolding, so `rw` cannot use `NodalGluing.Iso.trans_apply` for the outer composite.
  (NodalGluing.Iso.trans_apply _ _ _).trans (congrArg _ ((NodalGluing.Iso.trans_apply _ _ _).trans
    (StableCurve.TreeCurve.moveSpecialPointsDataIso_apply _ _ _)))

/-- The isomorphism `zeroIso` carries each mark of the curve over `b₀` with its auxiliary marks at
`x` to the mark of the same label of the plumbed tree. -/
private theorem zeroIso_point (hx : x ∈ (c.fibre b₀).marking.auxiliaryPositions)
    (hp : ((0, 0, x) : ReglueParam c b₀) ∈ ζ.plumbingParameters) (l : Fin n ⊕ Fin r) :
    ζ.zeroIso hp (((c.fibre b₀).marking.withAuxiliary x hx).point l) =
      (ζ.plumbedTree (0, 0, x) hp).marking.point l := by
  set e := StableCurve.TreeCurve.smoothingZeroIso (C := c.fibreTree b₀)
    ⟨_, neckDiscs_of_mem_plumbingParameters hp⟩
    (eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp)
  rw [zeroIso_apply]
  refine (NodalGluing.Iso.symm_apply_eq _).2 ((?_ : _ = _).trans
    ((AuxiliaryIso.coe_toIso e ▸ StableCurve.TreeCurve.Iso.apply_point e l).trans
      (StableCurve.TreeCurve.marking_point_moveSpecialPoints _ l)).symm)
  rcases l with a | j
  · rw [Marking.point_withAuxiliary_inl, AuxiliaryIso.coe_toIso, fibreTreeIso_point]
    refine Sigma.ext rfl (heq_of_eq ?_)
    rw [reglueVector_inr_inl, ofHomogeneous_specialVector, Marking.specialPoint_inr]
  · rw [Marking.point_withAuxiliary_inr]
    refine Sigma.ext (c.fst_fibreTreeIso_apply b₀ ((ζ.mem_plumbingParameters_iff.1 hp).2 j))
      (heq_of_eq ?_)
    rw [reglueVector_inr_inr, ofHomogeneous_toHomogeneous]

/-- **The plumbed curve at zero node positions and gluing parameters.** For a position `x` of the
auxiliary marks of the curve over `b₀` such that `(0, 0, x)` is a parameter of the plumbed curve,
the arrow from the curve over `b₀` with its auxiliary marks at the points `x j` to the plumbed
curve `ζ.plumbedCurve (0, 0, x) hp`. It permutes no auxiliary mark
(`perm_plumbedCurveZeroIso`), and its map of glued curves is the map induced by
`ζ.plumbedProj (0, 0, x) hp` (`gluedCurveHomeomorph_plumbedCurveZeroIso_mk`). -/
def plumbedCurveZeroIso (hx : x ∈ (c.fibre b₀).marking.auxiliaryPositions)
    (hp : ((0, 0, x) : ReglueParam c b₀) ∈ ζ.plumbingParameters) :
    (c.fibre b₀).withAuxiliary x hx ⟶ ζ.plumbedCurve (0, 0, x) hp :=
  AuxiliaryIso.ofApplyEq (ζ.zeroIso hp) (ζ.zeroIso_point hx hp)

variable (hx : x ∈ (c.fibre b₀).marking.auxiliaryPositions)
  (hp : ((0, 0, x) : ReglueParam c b₀) ∈ ζ.plumbingParameters)

/-- The arrow `ζ.plumbedCurveZeroIso hx hp` permutes no auxiliary mark: it carries the auxiliary
mark `j` at `x j` to the auxiliary mark `j` of the plumbed curve. -/
@[simp]
theorem perm_plumbedCurveZeroIso :
    AuxiliaryIso.perm (m := ((c.fibre b₀).withAuxiliary x hx).marking)
      (m' := (ζ.plumbedCurve (0, 0, x) hp).marking) (ζ.plumbedCurveZeroIso hx hp) = 1 :=
  AuxiliaryIso.perm_ofApplyEq ..

/-- The arrow `ζ.plumbedCurveZeroIso hx hp` acts on the normalizations as the arrow
`c.fibreTreeIso b₀` followed by the inverse of `TreeCurve.smoothingZeroIso`. -/
theorem toIso_plumbedCurveZeroIso_apply (z : Σ i, (c.fibre b₀).X i) :
    AuxiliaryIso.toIso (m := ((c.fibre b₀).withAuxiliary x hx).marking)
        (m' := (ζ.plumbedCurve (0, 0, x) hp).marking) (ζ.plumbedCurveZeroIso hx hp) z =
      (StableCurve.TreeCurve.smoothingZeroIso (C := c.fibreTree b₀)
        ⟨_, neckDiscs_of_mem_plumbingParameters hp⟩
        (eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp)).toIso.symm
          ((c.fibreTreeIso b₀).toIso z) :=
  -- `AuxiliaryIso.toIso_ofApplyEq`, with the markings of the curve over `b₀` and of the plumbed
  -- tree, whose instances are found on these curves and not on the curves with marks.
  (congrArg (fun f : NodalGluing.Iso 𝓘(ℂ) ∞ (c.fibre b₀).data (ζ.plumbedTree (0, 0, x) hp).data ↦
      f z) (AuxiliaryIso.toIso_ofApplyEq (m := (c.fibre b₀).marking.withAuxiliary x hx)
        (m' := (ζ.plumbedTree (0, 0, x) hp).marking) (ζ.zeroIso hp) (ζ.zeroIso_point hx hp))).trans
    (ζ.zeroIso_apply hp z)

/-- **The map of glued curves of the arrow at zero parameters is induced by the map onto the
plumbed curve.** The map of glued curves of `ζ.plumbedCurveZeroIso hx hp` sends the class of each
point `z` of the normalization of the curve over `b₀` to `ζ.plumbedProj (0, 0, x) hp z`. -/
theorem gluedCurveHomeomorph_plumbedCurveZeroIso_mk (z : Σ i, (c.fibre b₀).X i) :
    (AuxiliaryIso.toIso (m := ((c.fibre b₀).withAuxiliary x hx).marking)
        (m' := (ζ.plumbedCurve (0, 0, x) hp).marking)
        (ζ.plumbedCurveZeroIso hx hp)).gluedCurveHomeomorph (Quotient.mk _ z) =
      ζ.plumbedProj (0, 0, x) hp z := by
  set e := StableCurve.TreeCurve.smoothingZeroIso (C := c.fibreTree b₀)
    ⟨_, neckDiscs_of_mem_plumbingParameters hp⟩
    (eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp)
  -- Read through `e`, both sides are the class of the image of `z` in the tree of spheres. The
  -- steps are composed as terms: the glued curves of the plumbed curve, of the plumbed tree and
  -- of the smoothing at gluing parameters `0` agree only up to unfolding, so `rw` cannot use them.
  have he : e.toIso.gluedCurveHomeomorph
      (Quotient.mk _ (e.toIso.symm ((c.fibreTreeIso b₀).toIso z))) =
        e.toIso.gluedCurveHomeomorph (ζ.plumbedProj (0, 0, x) hp z) :=
    ((NodalGluing.Iso.gluedCurveHomeomorph_mk _ _).trans
      (congrArg (Quotient.mk _) (NodalGluing.Iso.apply_symm_apply _ _))).trans
      ((StableCurve.TreeCurve.gluedCurveHomeomorph_smoothingIncl_zero _ _ _).symm.trans
        (congrArg _ (ζ.plumbedProj_def _ hp z).symm))
  exact (NodalGluing.Iso.gluedCurveHomeomorph_mk _ z).trans
    ((congrArg (Quotient.mk _) (ζ.toIso_plumbedCurveZeroIso_apply hx hp z)).trans
      (e.toIso.gluedCurveHomeomorph.injective he))

/-! ### A parameter equal to `(0, 0, x)` -/

section OfEq

variable {p : ReglueParam c b₀} (hp' : p ∈ ζ.plumbingParameters) (hpx : p = (0, 0, x))

include hpx in
/-- **The plumbed curve at a parameter equal to `(0, 0, x)`.** The arrow
`ζ.plumbedCurveZeroIso hx`, carried along the equality `p = (0, 0, x)`, from the curve over `b₀`
with its auxiliary marks at the points `x j` to the plumbed curve `ζ.plumbedCurve p hp'`. -/
def plumbedCurveIsoOfEqZero : (c.fibre b₀).withAuxiliary x hx ⟶ ζ.plumbedCurve p hp' := by
  subst hpx
  exact ζ.plumbedCurveZeroIso hx hp'

/-- Along a trivial equality, `ζ.plumbedCurveIsoOfEqZero` is `ζ.plumbedCurveZeroIso`. -/
@[simp]
theorem plumbedCurveIsoOfEqZero_rfl :
    ζ.plumbedCurveIsoOfEqZero hx hp rfl = ζ.plumbedCurveZeroIso hx hp :=
  (rfl)

/-- The arrow `ζ.plumbedCurveIsoOfEqZero hx hp' hpx` permutes no auxiliary mark. -/
@[simp]
theorem perm_plumbedCurveIsoOfEqZero :
    AuxiliaryIso.perm (m := ((c.fibre b₀).withAuxiliary x hx).marking)
      (m' := (ζ.plumbedCurve p hp').marking) (ζ.plumbedCurveIsoOfEqZero hx hp' hpx) = 1 := by
  subst hpx
  exact ζ.perm_plumbedCurveZeroIso hx hp'

/-- **The arrow at a parameter equal to `(0, 0, x)` on the normalizations.** The arrow
`ζ.plumbedCurveIsoOfEqZero hx hp' hpx` sends each point `z` of the normalization of the curve
over `b₀` to the image under `TreeCurve.smoothingNormalizationMap` of `c.fibreTree b₀`, at the
data of the plumbed tree at `p`, of the image of `z` under `c.fibreTreeIso b₀`: with every gluing
parameter zero, that map is the inverse of `TreeCurve.smoothingZeroIso`. -/
theorem toIso_plumbedCurveIsoOfEqZero_apply (z : Σ i, (c.fibre b₀).X i) :
    AuxiliaryIso.toIso (m := ((c.fibre b₀).withAuxiliary x hx).marking)
        (m' := (ζ.plumbedCurve p hp').marking) (ζ.plumbedCurveIsoOfEqZero hx hp' hpx) z =
      (c.fibreTree b₀).smoothingNormalizationMap
        (Z := fun e ↦ (ζ.mobiusMatrix (c.fibreTreeIso b₀) e : Matrix (Fin 2) (Fin 2) ℂ) *
          !![1, p.1 ((c.fibreTreeIso b₀).toIso.branchEquiv.symm e); 0, 1])
        (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm)
        ⟨_, neckDiscs_of_mem_plumbingParameters hp'⟩
        (eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp')
        ((c.fibreTreeIso b₀).toIso z) := by
  subst hpx
  -- Composed as terms: the plumbed tree at `(0, 0, x)` is the smoothing at gluing parameters `0`
  -- only up to unfolding, so `rw` cannot use `NodalGluing.Iso.symm_apply_eq` here.
  refine (ζ.toIso_plumbedCurveZeroIso_apply hx hp' z).trans
    ((NodalGluing.Iso.symm_apply_eq _).2 ?_)
  generalize (c.fibreTreeIso b₀).toIso z = q
  obtain ⟨u, w⟩ := q
  rw [StableCurve.TreeCurve.smoothingNormalizationMap_def]
  have h1 : (c.fibreTree b₀).smoothingMoebius
      (fun e ↦ (ζ.mobiusMatrix (c.fibreTreeIso b₀) e : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, ((0, 0, x) : ReglueParam c b₀).1 ((c.fibreTreeIso b₀).toIso.branchEquiv.symm e);
          0, 1])
      (((0, 0, x) : ReglueParam c b₀).2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm) u = 1 :=
    -- The gluing parameters `(0, 0, x).2.1 ∘ _` are `0` by unfolding `Prod.snd` and `Pi.zero`.
    StableCurve.TreeCurve.smoothingMoebius_zero _ u
  rw [h1, one_smul]
  -- `rw` cannot use `TreeCurve.smoothingZeroComponentEquiv_symm_apply`: the gluing parameters
  -- are `0` only up to unfolding.
  erw [← StableCurve.TreeCurve.smoothingZeroComponentEquiv_symm_apply, AuxiliaryIso.coe_toIso,
    StableCurve.TreeCurve.smoothingZeroIso_mk]

/-- **The map of glued curves of the arrow at a parameter equal to `(0, 0, x)` is induced by the
map onto the plumbed curve.** The map of glued curves of `ζ.plumbedCurveIsoOfEqZero hx hp' hpx`
sends the class of each point `z` of the normalization of the curve over `b₀` to
`ζ.plumbedProj p hp' z`. -/
theorem gluedCurveHomeomorph_plumbedCurveIsoOfEqZero_mk (z : Σ i, (c.fibre b₀).X i) :
    (AuxiliaryIso.toIso (m := ((c.fibre b₀).withAuxiliary x hx).marking)
        (m' := (ζ.plumbedCurve p hp').marking)
        (ζ.plumbedCurveIsoOfEqZero hx hp' hpx)).gluedCurveHomeomorph (Quotient.mk _ z) =
      ζ.plumbedProj p hp' z := by
  subst hpx
  exact ζ.gluedCurveHomeomorph_plumbedCurveZeroIso_mk hx hp' z

end OfEq

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
