/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.BranchCoordinateTree
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Basic

/-!
# The plumbed curve of a regluing parameter of a genus-zero chart

Let `ζ : c.BranchCoordinates b₀` be Möbius coordinates at the branches of the nodes of the curve
over `b₀` of a chart `c`, and let `φ` be an arrow from that curve to the curve of a tree of
spheres `T`, such as `c.fibreTreeIso b₀ : c.fibre b₀ ⟶ c.fibreTree b₀` for a chart of genus `0`.
`StableMap/BranchCoordinateTree.lean` reads the coordinates of `ζ` through `φ` as matrices
`Z = ζ.mobiusMatrix φ`. This file carries a regluing parameter `(σ, τ, x)` of `ζ`
(`CurveChart.BranchCoordinates.parameters`) to `T` and shows that it meets the hypotheses of
`TreeCurve.smoothing` there, as the plumbed curve of the parameter needs:

* the node positions `σ` and the gluing parameters `τ` are carried to `T` by the bijections
  `φ.toIso.branchEquiv` of branches and `φ.toIso.edgeEquiv` of flags;
* the special points of `T` get the vectors `ζ.reglueVector φ σ x`: at the flag point of a
  branch `e`, the vector `Z e *ᵥ ![σ e, 1]` of the moved node; at a distinguished mark, its
  vector `ζ.specialVector φ`; at the auxiliary mark `j`, homogeneous coordinates of the image
  `φ (x j)` of the point `x j` (`TreeCurve.reglueMarks`);
* for `‖σ e‖ < 1`, `‖τ f‖ < 1` and points `x j` off the discs of radius `2` of `ζ`, the closed
  discs of radius `1` in the moved coordinates `Z e * !![1, σ e; 0, 1]` fit the necks
  (`CurveChart.BranchCoordinates.neckDiscs_reglueVector`), by
  `TreeCurve.RadiusTwoDiscs.neckDiscs_reglue`;
* if moreover `x` is a position of the auxiliary marks, two special points of one component of
  `T` with dependent vectors are equal
  (`CurveChart.BranchCoordinates.eq_of_det_reglueVector_eq_zero`).

Both need each point `φ (x j)` to lie on the component of the mark `inr j` of `T`: the vector of
the mark `inr j` is read in the coordinate of that component. For `φ = c.fibreTreeIso b₀` this
holds when `x j` lies on the component of the mark `inr j` of the curve over `b₀`
(`CurveChart.fst_fibreTreeIso_apply`); `CurveChart.BranchCoordinates.neckDiscs_fibreTree` and
`CurveChart.BranchCoordinates.eq_of_det_reglueVector_fibreTree_eq_zero` state the two results
for a parameter of `ζ.parameters` with that restriction, which holds at `(0, 0, x₀)`.

Both results come from one fact: through `φ`, the vector of each special point of `T` gives the
image of a point of the curve over `b₀` (the moved node, the mark or the point `x j`), and these
points are pairwise distinct and lie off the discs of `ζ` at the other branches. The step from
the discs of radius `2` to the discs of radius `1` is
`StableCurve.TreeCurve.RadiusTwoDiscs.neckDiscs_reglue`, the step that
`StableCurve.TreeCurve.eventually_neckDiscs_reglue` takes at each nearby parameter.

On these parameters, `ζ.plumbingParameters`, the tree `c.fibreTree b₀` is smoothed by
`TreeCurve.smoothing` at the gluing parameters `τ`, with the coordinates
`Z e * !![1, σ e; 0, 1]` and the vectors `ζ.reglueVector`. This is the plumbed tree
`ζ.plumbedTree p hp`; the hypotheses of the smoothing at such a parameter are
`CurveChart.BranchCoordinates.neckDiscs_of_mem_plumbingParameters` and
`CurveChart.BranchCoordinates.eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters`. Since the vector of the auxiliary mark `j` already gives the image of the
point `x j`, the marks of the smoothed tree are at the moved positions, and no separate step that
moves them (`TreeCurve.moveMarks`) is needed. The smoothing of a stable tree is stable
(`TreeCurve.isStable_smoothing`), so the plumbed tree is stable, and its curve
`ζ.plumbedCurve p hp` is a stable curve of genus `0` of the same type as the curves `c.fibre b`
of the chart, so that it can be the source of an arrow to one of them.

## Main definitions

* `SymplecticGeometry.CurveChart.BranchCoordinates.reglueVector`: the vectors of the special
  points of `T` at a regluing parameter.
* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbingParameters`: the parameters of
  `ζ.parameters` whose points `x j` lie on the components of the marks `inr j`.
* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedTree`,
  `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedCurve`: the plumbed tree of a
  regluing parameter, and its curve.

## Main results

* `SymplecticGeometry.CurveChart.BranchCoordinates.neckDiscs_reglueVector`: the discs of
  radius `1` fit the necks (`TreeCurve.NeckDiscs`).
* `SymplecticGeometry.CurveChart.BranchCoordinates.eq_of_det_reglueVector_eq_zero`: the
  hypothesis `hy` of `TreeCurve.smoothing` for these vectors.
* `SymplecticGeometry.CurveChart.BranchCoordinates.isOpen_plumbingParameters`,
  `SymplecticGeometry.CurveChart.BranchCoordinates.zero_zero_mem_plumbingParameters`: the
  parameters of the plumbed curve form an open set that contains `(0, 0, x₀)`.
* `SymplecticGeometry.CurveChart.BranchCoordinates.isStableDomainCurve_plumbedCurve`: the
  plumbed curve is a stable curve of genus `0`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous toHomogeneous toHomogeneous_ne_zero ofHomogeneous_toHomogeneous)
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CurveChart

variable {g n r : ℕ}

namespace BranchCoordinates

variable {c : CurveChart g n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)
  {T : StableCurve.TreeCurve (Fin n ⊕ Fin r)} (φ : c.fibre b₀ ⟶ T.toAuxiliaryMarkedCurve)

/-- **The vectors of the special points at a regluing parameter.** For positions `σ` of the
nodes at the branches of the curve over `b₀` and points `x` of the auxiliary marks, the
homogeneous coordinates of the special points of the tree `T`, read through the arrow `φ`: at the
flag point of a branch `e` of `T`, the vector `Z e *ᵥ ![σ e', 1]` of the point with coordinate
`σ e'` at the corresponding branch `e'` of the curve over `b₀`, where `Z = ζ.mobiusMatrix φ`; at a
distinguished mark, its vector `ζ.specialVector φ`; at the auxiliary mark `j`, the standard
homogeneous coordinates of the point `φ (x j)` (`TreeCurve.reglueMarks`). -/
def reglueVector (σ : (c.fibre b₀).Flag × Bool → ℂ) (x : Fin r → Σ i, (c.fibre b₀).X i) :
    T.Flag × Bool ⊕ (Fin n ⊕ Fin r) → Fin 2 → ℂ :=
  Sum.elim (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
      ![σ (φ.toIso.branchEquiv.symm e), 1])
    (T.reglueMarks (ζ.specialVector φ) fun j ↦ toHomogeneous (φ.toIso (x j)).2)

variable (σ : (c.fibre b₀).Flag × Bool → ℂ) (x : Fin r → Σ i, (c.fibre b₀).X i)

theorem reglueVector_def :
    ζ.reglueVector φ σ x =
      Sum.elim (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          ![σ (φ.toIso.branchEquiv.symm e), 1])
        (T.reglueMarks (ζ.specialVector φ) fun j ↦ toHomogeneous (φ.toIso (x j)).2) :=
  (rfl)

@[simp]
theorem reglueVector_inl (e : T.Flag × Bool) :
    ζ.reglueVector φ σ x (.inl e) =
      (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![σ (φ.toIso.branchEquiv.symm e), 1] :=
  (rfl)

@[simp]
theorem reglueVector_inr_inl (a : Fin n) :
    ζ.reglueVector φ σ x (.inr (.inl a)) = ζ.specialVector φ (.inr (.inl a)) := by
  rw [reglueVector_def, Sum.elim_inr, StableCurve.TreeCurve.reglueMarks_inl]

@[simp]
theorem reglueVector_inr_inr (j : Fin r) :
    ζ.reglueVector φ σ x (.inr (.inr j)) = toHomogeneous (φ.toIso (x j)).2 := by
  rw [reglueVector_def, Sum.elim_inr, StableCurve.TreeCurve.reglueMarks_inr]

/-- The vectors of the special points at a regluing parameter are nonzero. -/
theorem reglueVector_ne_zero (p : T.Flag × Bool ⊕ (Fin n ⊕ Fin r)) :
    ζ.reglueVector φ σ x p ≠ 0 := by
  rcases p with e | a | j
  · exact ζ.mobiusMatrix_mulVec_ne_zero φ e _
  · rw [reglueVector_inr_inl]
    exact ζ.specialVector_ne_zero φ _
  · rw [reglueVector_inr_inr]
    exact toHomogeneous_ne_zero _

/-- The point of the curve over `b₀` that the special point `p` of `T` stands for at the
parameter `(σ, x)`: the point with coordinate `σ e` at the branch `e` for a flag point, the mark
itself for a distinguished mark, and `x j` for the auxiliary mark `j`. -/
private def movedPoint : T.Flag × Bool ⊕ (Fin n ⊕ Fin r) → Σ i, (c.fibre b₀).X i :=
  Sum.elim (fun e ↦ ζ.pt (φ.toIso.branchEquiv.symm e) (σ (φ.toIso.branchEquiv.symm e)))
    (Sum.elim (fun a ↦ (c.fibre b₀).marking.point (.inl a)) x)

/-- Through `φ`, the vector `ζ.reglueVector φ σ x p` gives the image of `movedPoint p`, on the
component of the special point `p`. -/
private theorem apply_movedPoint
    (hx : ∀ j, (φ.toIso (x j)).1 = (T.marking.point (.inr j)).1)
    (p : T.Flag × Bool ⊕ (Fin n ⊕ Fin r)) :
    φ.toIso (movedPoint ζ φ σ x p) =
      ⟨(T.marking.specialPoint p).1, ofHomogeneous (ζ.reglueVector φ σ x p)⟩ := by
  rcases p with e | a | j
  · have h := ζ.apply_pt φ (φ.toIso.branchEquiv.symm e) (σ (φ.toIso.branchEquiv.symm e))
    rw [Equiv.apply_symm_apply] at h
    rw [reglueVector_inl, Marking.specialPoint_inl]
    exact h
  · have h : φ.toIso ((c.fibre b₀).marking.point (.inl a)) = T.marking.point (.inl a) := by
      rw [AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_point, Sum.map_inl, id_eq]
    simp only [movedPoint, Sum.elim_inr, Sum.elim_inl, h, reglueVector_inr_inl,
      specialVector_inr, ofHomogeneous_toHomogeneous, Marking.specialPoint_inr]
  · simp only [movedPoint, Sum.elim_inr, reglueVector_inr_inr, ofHomogeneous_toHomogeneous,
      Marking.specialPoint_inr]
    exact Sigma.ext (hx j) HEq.rfl

variable {ζ σ x}

/-- The point `movedPoint k` of a mark lies in no disc of `ζ`. -/
private theorem movedPoint_inr_notMem_disc (hxd : ∀ j e, x j ∉ ζ.disc e)
    (k : Fin n ⊕ Fin r) (e : (c.fibre b₀).Flag × Bool) :
    movedPoint ζ φ σ x (.inr k) ∉ ζ.disc e := by
  rcases k with a | j
  · exact ζ.point_notMem_disc (.inl a) e
  · exact hxd j e

/-- The points `movedPoint p` are pairwise distinct. -/
private theorem movedPoint_injective (hσ : ∀ e, ‖σ e‖ ≤ 2)
    (hxa : x ∈ (c.fibre b₀).marking.auxiliaryPositions) (hxd : ∀ j e, x j ∉ ζ.disc e) :
    Function.Injective (movedPoint ζ φ σ x) := by
  have hmem (e) : movedPoint ζ φ σ x (.inl e) ∈ ζ.disc (φ.toIso.branchEquiv.symm e) :=
    ζ.pt_mem_disc (hσ _)
  have hinl (e k) : movedPoint ζ φ σ x (.inl e) ≠ movedPoint ζ φ σ x (.inr k) := fun h ↦
    movedPoint_inr_notMem_disc φ hxd k _ (h ▸ hmem e)
  rcases (Marking.mem_auxiliaryPositions_iff).1 hxa with ⟨hinj, hx⟩
  rintro (e | a | j) (e' | a' | j') h
  · by_contra hne
    refine Set.disjoint_left.1 (ζ.disjoint_disc ?_) (hmem e) (h ▸ hmem e')
    exact fun h' ↦ hne (congrArg Sum.inl (φ.toIso.branchEquiv.symm.injective h'))
  · exact absurd h (hinl e _)
  · exact absurd h (hinl e _)
  · exact absurd h.symm (hinl e' _)
  · exact congrArg Sum.inr ((c.fibre b₀).marking.point_injective h)
  · exact absurd h.symm ((hx j').2 a)
  · exact absurd h.symm (hinl e' _)
  · exact absurd h ((hx j).2 a')
  · exact congrArg (Sum.inr ∘ Sum.inr) (hinj h)

/-- **The discs of radius `1` at a regluing parameter fit the necks.** For positions `σ` of the
nodes with `‖σ e‖ < 1`, gluing parameters `τ` with `‖τ f‖ < 1`, and points `x j` that lie off the
discs of radius `2` of `ζ` and whose images `φ (x j)` lie on the components of the marks `inr j`
of `T`: the closed discs of radius `1` in the moved coordinates `Z e * !![1, σ e; 0, 1]`, where
`Z = ζ.mobiusMatrix φ`, fit the necks of `T` with the vectors `ζ.reglueVector φ σ x` and the
gluing parameters `τ`, both carried to `T` by `φ` (`TreeCurve.NeckDiscs`). -/
theorem neckDiscs_reglueVector (hσ : ∀ e, ‖σ e‖ < 1) {τ : (c.fibre b₀).Flag → ℂ}
    (hτ : ∀ f, ‖τ f‖ < 1) (hxd : ∀ j e, x j ∉ ζ.disc e)
    (hx : ∀ j, (φ.toIso (x j)).1 = (T.marking.point (.inr j)).1) :
    T.NeckDiscs (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, σ (φ.toIso.branchEquiv.symm e); 0, 1])
      (ζ.reglueVector φ σ x) (τ ∘ φ.toIso.edgeEquiv.symm) fun _ ↦ 1 := by
  rw [reglueVector_def]
  refine (ζ.radiusTwoDiscs_mobiusMatrix φ).neckDiscs_reglue
    (fun e ↦ (ζ.mobiusMatrix φ e).det_ne_zero) (fun _ ↦ hσ _) (fun _ ↦ hτ _)
    fun e j hj u hu h ↦ ?_
  obtain ⟨e, rfl⟩ := φ.toIso.branchEquiv.surjective e
  refine movedPoint_inr_notMem_disc φ (σ := σ) hxd (.inr j) e ?_
  rw [← StableCurve.TreeCurve.eq_of_apply_eq_of_det_eq_zero φ
    (ζ.mobiusMatrix_mulVec_ne_zero φ _ u)
    (ζ.reglueVector_ne_zero φ σ x (.inr (.inr j))) (ζ.apply_pt φ e u)
    ((apply_movedPoint ζ φ σ x hx (.inr (.inr j))).trans (by rw [hj, Marking.specialPoint_inl]))
    (by rwa [reglueVector_inr_inr])]
  exact ζ.pt_mem_disc hu

/-- **Special points with dependent vectors at a regluing parameter are equal**: the hypothesis
`hy` of `TreeCurve.smoothing` for the vectors `ζ.reglueVector φ σ x`. For positions `σ` of the
nodes with `‖σ e‖ ≤ 2`, and a position `x` of the auxiliary marks whose points lie off the discs
of radius `2` of `ζ` and whose images `φ (x j)` lie on the components of the marks `inr j` of `T`:
two special points of one component of `T` whose vectors are dependent are equal. -/
theorem eq_of_det_reglueVector_eq_zero (hσ : ∀ e, ‖σ e‖ ≤ 2)
    (hxa : x ∈ (c.fibre b₀).marking.auxiliaryPositions) (hxd : ∀ j e, x j ∉ ζ.disc e)
    (hx : ∀ j, (φ.toIso (x j)).1 = (T.marking.point (.inr j)).1)
    (p q : T.Flag × Bool ⊕ (Fin n ⊕ Fin r))
    (hpq : (T.marking.specialPoint p).1 = (T.marking.specialPoint q).1)
    (h : (of ![ζ.reglueVector φ σ x p, ζ.reglueVector φ σ x q]).det = 0) :
    p = q :=
  movedPoint_injective φ hσ hxa hxd <|
    StableCurve.TreeCurve.eq_of_apply_eq_of_det_eq_zero φ (ζ.reglueVector_ne_zero φ σ x p)
      (ζ.reglueVector_ne_zero φ σ x q) (apply_movedPoint ζ φ σ x hx p)
      ((apply_movedPoint ζ φ σ x hx q).trans (by rw [hpq])) h

/-! ### The tree `c.fibreTree b₀` of a chart of genus `0` -/

/-- **The discs of radius `1` at a regluing parameter fit the necks of `c.fibreTree b₀`**, for a
parameter `(σ, τ, x)` of `ζ.parameters` whose points `x j` lie on the components of the marks
`inr j` of the curve over `b₀`. -/
theorem neckDiscs_fibreTree {c : CurveChart 0 n r} {b₀ : c.B} {ζ : c.BranchCoordinates b₀}
    {p : ReglueParam c b₀} (hp : p ∈ ζ.parameters)
    (hx : ∀ j, (p.2.2 j).1 = ((c.fibre b₀).marking.point (.inr j)).1) :
    (c.fibreTree b₀).NeckDiscs
      (fun e ↦ (ζ.mobiusMatrix (c.fibreTreeIso b₀) e : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, p.1 ((c.fibreTreeIso b₀).toIso.branchEquiv.symm e); 0, 1])
      (ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2)
      (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm) fun _ ↦ 1 := by
  obtain ⟨hσ, hτ, -, hxd⟩ := ζ.mem_parameters_iff.1 hp
  exact ζ.neckDiscs_reglueVector _ hσ hτ hxd fun j ↦ c.fst_fibreTreeIso_apply b₀ (hx j)

/-- **Special points of `c.fibreTree b₀` with dependent vectors at a regluing parameter are
equal**, for a parameter `(σ, τ, x)` of `ζ.parameters` whose points `x j` lie on the components
of the marks `inr j` of the curve over `b₀`: the hypothesis `hy` of `TreeCurve.smoothing`. -/
theorem eq_of_det_reglueVector_fibreTree_eq_zero {c : CurveChart 0 n r} {b₀ : c.B}
    {ζ : c.BranchCoordinates b₀} {p : ReglueParam c b₀} (hp : p ∈ ζ.parameters)
    (hx : ∀ j, (p.2.2 j).1 = ((c.fibre b₀).marking.point (.inr j)).1)
    (q q' : (c.fibreTree b₀).Flag × Bool ⊕ (Fin n ⊕ Fin r))
    (hqq' : ((c.fibreTree b₀).marking.specialPoint q).1 =
      ((c.fibreTree b₀).marking.specialPoint q').1)
    (h : (of ![ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2 q,
      ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2 q']).det = 0) :
    q = q' := by
  obtain ⟨hσ, -, hxa, hxd⟩ := ζ.mem_parameters_iff.1 hp
  exact ζ.eq_of_det_reglueVector_eq_zero _ (fun e ↦ (hσ e).le.trans one_le_two) hxa hxd
    (fun j ↦ c.fst_fibreTreeIso_apply b₀ (hx j)) q q' hqq' h

/-! ### The plumbed curve -/

variable {c : CurveChart 0 n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)

/-- **The parameters of the plumbed curve**: the regluing parameters `(σ, τ, x)` of
`ζ.parameters` whose point `x j` lies, for each auxiliary mark `j`, on the component of the mark
`inr j` of the curve over `b₀`. They form an open set (`isOpen_plumbingParameters`) that contains
`(0, 0, x₀)` (`zero_zero_mem_plumbingParameters`). -/
def plumbingParameters : Set (ReglueParam c b₀) :=
  {p | p ∈ ζ.parameters ∧ ∀ j, (p.2.2 j).1 = ((c.fibre b₀).marking.point (.inr j)).1}

theorem mem_plumbingParameters_iff {p : ReglueParam c b₀} :
    p ∈ ζ.plumbingParameters ↔
      p ∈ ζ.parameters ∧ ∀ j, (p.2.2 j).1 = ((c.fibre b₀).marking.point (.inr j)).1 :=
  Iff.rfl

theorem plumbingParameters_subset_parameters : ζ.plumbingParameters ⊆ ζ.parameters :=
  fun _ hp ↦ (ζ.mem_plumbingParameters_iff.1 hp).1

variable {ζ} in
/-- **The discs of radius `1` fit the necks of `c.fibreTree b₀` at a parameter of the plumbed
curve**: `neckDiscs_fibreTree` for a parameter `p = (σ, τ, x)` of `ζ.plumbingParameters`. -/
theorem neckDiscs_of_mem_plumbingParameters {p : ReglueParam c b₀}
    (hp : p ∈ ζ.plumbingParameters) :
    (c.fibreTree b₀).NeckDiscs
      (fun e ↦ (ζ.mobiusMatrix (c.fibreTreeIso b₀) e : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, p.1 ((c.fibreTreeIso b₀).toIso.branchEquiv.symm e); 0, 1])
      (ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2)
      (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm) fun _ ↦ 1 :=
  neckDiscs_fibreTree (ζ.mem_plumbingParameters_iff.1 hp).1 (ζ.mem_plumbingParameters_iff.1 hp).2

variable {ζ} in
/-- **Special points of `c.fibreTree b₀` with dependent vectors at a parameter of the plumbed
curve are equal**: `eq_of_det_reglueVector_fibreTree_eq_zero` for a parameter `p = (σ, τ, x)`
of `ζ.plumbingParameters`, the hypothesis `hy` of `TreeCurve.smoothing`. -/
theorem eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters {p : ReglueParam c b₀}
    (hp : p ∈ ζ.plumbingParameters) (q q' : (c.fibreTree b₀).Flag × Bool ⊕ (Fin n ⊕ Fin r))
    (hqq' : ((c.fibreTree b₀).marking.specialPoint q).1 =
      ((c.fibreTree b₀).marking.specialPoint q').1)
    (h : (of ![ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2 q,
      ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2 q']).det = 0) :
    q = q' :=
  eq_of_det_reglueVector_fibreTree_eq_zero (ζ.mem_plumbingParameters_iff.1 hp).1
    (ζ.mem_plumbingParameters_iff.1 hp).2 q q' hqq' h

/-- The parameters of the plumbed curve contain `(0, 0, x₀)`, where `x₀` are the auxiliary marks
of the curve over `b₀`. -/
theorem zero_zero_mem_plumbingParameters :
    ((0, 0, (c.fibre b₀).marking.point ∘ Sum.inr) : ReglueParam c b₀) ∈
      ζ.plumbingParameters :=
  ζ.mem_plumbingParameters_iff.2 ⟨ζ.zero_zero_mem_parameters, fun _ ↦ rfl⟩

/-- **The parameters of the plumbed curve form an open set**, since `ζ.parameters` is open and
each component of the normalization is open in it. -/
theorem isOpen_plumbingParameters : IsOpen ζ.plumbingParameters := by
  have h : ζ.plumbingParameters = ζ.parameters ∩
      ⋂ j, (fun p : ReglueParam c b₀ ↦ p.2.2 j) ⁻¹'
        (Sigma.fst ⁻¹' {((c.fibre b₀).marking.point (.inr j)).1}) := by
    ext p
    simp only [mem_plumbingParameters_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [h]
  exact ζ.isOpen_parameters.inter <| isOpen_iInter_of_finite fun j ↦
    (isOpen_sigma_fst_preimage _).preimage ((continuous_apply j).comp continuous_snd.snd)

/-- **The plumbed tree of a regluing parameter.** For a parameter `p = (σ, τ, x)` of
`ζ.plumbingParameters`, the tree of spheres `c.fibreTree b₀` smoothed by `TreeCurve.smoothing`
at the gluing parameters `τ`, with the coordinates `Z e * !![1, σ e; 0, 1]` at the branches,
where `Z = ζ.mobiusMatrix (c.fibreTreeIso b₀)`, and the vectors `ζ.reglueVector` of the special
points: the flag points moved by `σ`, the marks `inl a` where they are, and the auxiliary mark
`j` at the image of the point `x j`. Here `σ` and `τ` are carried to the tree by
`c.fibreTreeIso b₀`. Its body is exposed, so that a map into the glued curve of the
smoothing is a map into the glued curve of the plumbed tree
(`CurveChart.BranchCoordinates.plumbedProj`). -/
@[expose] def plumbedTree (p : ReglueParam c b₀) (hp : p ∈ ζ.plumbingParameters) :
    StableCurve.TreeCurve (Fin n ⊕ Fin r) :=
  (c.fibreTree b₀).smoothing (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm)
    ⟨_, neckDiscs_of_mem_plumbingParameters hp⟩
    (eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp)

theorem plumbedTree_def (p : ReglueParam c b₀) (hp : p ∈ ζ.plumbingParameters) :
    ζ.plumbedTree p hp =
      (c.fibreTree b₀).smoothing (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm)
        ⟨_, neckDiscs_of_mem_plumbingParameters hp⟩
        (eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp) :=
  (rfl)

/-- **The plumbed tree of a regluing parameter is stable**, since `c.fibreTree b₀` is
(`TreeCurve.isStable_smoothing`). -/
theorem isStable_plumbedTree (p : ReglueParam c b₀) (hp : p ∈ ζ.plumbingParameters) :
    (ζ.plumbedTree p hp).IsStable := by
  rw [plumbedTree_def]
  exact StableCurve.TreeCurve.isStable_smoothing _ _ _ _ (c.isStable_fibreTree b₀)

/-- **The plumbed curve of a regluing parameter**: the plumbed tree `ζ.plumbedTree p hp` as a
marked nodal curve with `n` ordered and `r` auxiliary marks, of the same type as the curves
`c.fibre b` of the chart. -/
def plumbedCurve (p : ReglueParam c b₀) (hp : p ∈ ζ.plumbingParameters) :
    AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r) :=
  (ζ.plumbedTree p hp).toAuxiliaryMarkedCurve

theorem plumbedCurve_def (p : ReglueParam c b₀) (hp : p ∈ ζ.plumbingParameters) :
    ζ.plumbedCurve p hp = (ζ.plumbedTree p hp).toAuxiliaryMarkedCurve :=
  (rfl)

/-- **The plumbed curve of a regluing parameter is a stable curve of genus `0`.** -/
theorem isStableDomainCurve_plumbedCurve (p : ReglueParam c b₀)
    (hp : p ∈ ζ.plumbingParameters) : IsStableDomainCurve 0 (ζ.plumbedCurve p hp) := by
  rw [plumbedCurve_def]
  exact (ζ.isStable_plumbedTree p hp).isStableDomainCurve

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
