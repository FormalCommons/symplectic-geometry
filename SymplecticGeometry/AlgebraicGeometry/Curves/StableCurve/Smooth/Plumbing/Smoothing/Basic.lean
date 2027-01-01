/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Iso
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Iso
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.SpecialPoints
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# The tree of spheres smoothed at the nodes with nonzero gluing parameter

Let `C : TreeCurve L` be a tree of spheres, `Z e` invertible coordinate matrices at its branches,
`y p ∈ ℂ²` homogeneous coordinates of its special points, each in the coordinate of its component,
with two special points of one component dependent only if they are equal, and `τ f ∈ ℂ` gluing
parameters, one for each node. The special points may lie at `∞`. A flag point is meant to sit
at `Z e • 0`, with vector `y (.inl e) = Z e *ᵥ ![0, 1]`, though nothing here needs this. Plumbing
`C` at the nodes with `τ f ≠ 0` along the branch matrices `C.branchMatrix Z τ` of
`Smooth/Plumbing/Matrix.lean`, as in McDuff–Salamon's Appendix D and Pardon's §C.1, merges the
components that these nodes join into the classes `C.data.ContractClass {f | τ f ≠ 0}` of
`Smoothing/Classes.lean`, and keeps the nodes with `τ f = 0`.

On a class `c`, use the coordinate of its base component `b = C.data.contractBase _ c`. A
component `u` in `c` is carried there by the transition matrix of the branch matrices from `u`
to `b`, which is invertible: this is the Möbius transformation `TreeCurve.smoothingMoebius C Z τ u`
in `GL (Fin 2) ℂ`, which sends `z` to the point with homogeneous coordinates
`C.transitionMatrix (C.branchMatrix Z τ) b u *ᵥ OnePoint.toHomogeneous z`
(`TreeCurve.smoothingMoebius_smul`). Across a branch `e` with `τ e.1 ≠ 0` the transition matrix
between its two ends is its branch matrix, so the Möbius transformation of the target of `e` is
that of its source after the branch matrix of `e` (`TreeCurve.smoothingMoebius_tgt_smul`).
A special point `p` of `u` sits at `TreeCurve.smoothingPoint C Z y τ p`, the point of the
transition matrix times `y p`, which may be `∞`. When radii fit the necks (`TreeCurve.NeckDiscs`),
the special points of one class that survive the smoothing, the marks and the flag points of the
nodes with `τ f = 0`, go to pairwise distinct points (`TreeCurve.smoothingPoint_ne`); this is
`TreeCurve.NeckDiscs.ofHomogeneous_transitionMatrix_mulVec_ne` of `Smoothing/Neck.lean`.

The affine smoothing, with special points at finite positions `x p`, is the case of the affine
coordinates `Z e = !![1, x (.inl e); 0, 1]` at the flag points, for which the branch matrices are
the plumbing matrices (`TreeCurve.branchMatrix_eq_plumbingMatrix`), and of the vectors
`![x p, 1]`. In these coordinates a disc of radius `r f` at a flag point is the closed disc of
radius `r f` around its position (`Matrix.adjugate_affine_mulVec`).

They make up the smoothed tree `TreeCurve.smoothing C τ h hy : TreeCurve L`. Its components are
the classes (`TreeCurve.smoothingComponentEquiv`), its nodes are the nodes with `τ f = 0`
(`TreeCurve.smoothingNodeEquiv`), joining the classes of their ends, and its marks are those of
`C`, each at its point above. Its Serre graph is that of `C.data.contractNodes {f | τ f ≠ 0}`,
the collapse of that of `C` along the nodes with `τ f ≠ 0` (`TreeCurve.serreGraph_smoothing`,
since a Serre graph depends only on the ends of the nodes,
`TauCeti.NodalGluing.FlagPairData.serreGraph_congr`), a tree by
`TauCeti.NodalGluing.isTree_serreGraph_contractNodes`. If `C` is stable, so is the smoothed tree
(`TreeCurve.isStable_smoothing`): each class keeps at least three special points of `C`
(`TauCeti.NodalGluing.Marking.two_lt_encard_contractClass`), at distinct
positions.

The positions of the special points see the coordinate matrices and the gluing parameters only
through the branch matrices and the set of nodes with nonzero gluing parameter
(`TreeCurve.smoothingPoint_congr`). With invertible coordinate matrices, the branch matrices
determine that set (`TreeCurve.setOf_ne_zero_eq_of_branchMatrix_eq`), so two smoothings of `C`
with the same branch matrices are isomorphic by the identity on each class
(`TreeCurve.smoothingIsoOfEq`). This transports a smoothing along an equation of data that holds
only propositionally, and it covers coordinates `Z e * !![c, 0; 0, 1]` rescaled by a dilation,
with gluing parameters divided by `c ^ 2` (`TreeCurve.smoothingIsoOfDilation`, by
`TreeCurve.branchMatrix_mul_dilation`).

The choice of the base component matters only up to a Möbius transformation. If `u` and `v` lie
in one class, the transition matrix from `u` to `v` times that from `v` to any component `w` is
a nonzero multiple of that from `u` to `w`
(`TreeCurve.exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq`), as
`TreeCurve.exists_transitionMatrix_mul_transitionMatrix` says on the whole tree when every gluing
parameter is nonzero; so the projective images agree
(`TreeCurve.ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq`). The path between
two components of a class crosses only nodes with nonzero gluing parameter, where the branch
matrices of a branch and of its reverse multiply to a nonzero multiple of `1`
(`TreeCurve.branchMatrix_mul_branchMatrix_rev`), so this is
`TreeCurve.exists_transitionMatrix_mul_transitionMatrix_of_crosses` of `Plumbing/Matrix.lean`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingMoebius`: the Möbius transformation that
  carries a component to the coordinate of its class.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingPoint`: the position of a special point on
  its class.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothing`: the smoothed tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingComponentEquiv`,
  `SymplecticGeometry.StableCurve.TreeCurve.smoothingNodeEquiv`: its components are the classes,
  and its nodes are the nodes with vanishing gluing parameter.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingNormalizationMap`: the map from the
  normalization of `C` to that of the smoothed tree.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIsoOfEq`: the isomorphism between smoothings
  of `C` with equal branch matrices.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIsoOfDilation`: the isomorphism between
  smoothings of `C` at coordinates that differ by a dilation.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingMoebius_tgt_smul`: across a smoothed node,
  the Möbius transformations of its two ends differ by its branch matrix.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingPoint_ne`: the surviving special points of
  one class have distinct positions.
* `SymplecticGeometry.StableCurve.TreeCurve.specialPoint_smoothing`,
  `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_smoothing`: the special points of the
  smoothed tree, and those of each of its components.
* `SymplecticGeometry.StableCurve.TreeCurve.serreGraph_smoothing`: the Serre graph of the
  smoothed tree is that of the contraction of `C` at the nodes with nonzero gluing parameter.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_smoothing`: smoothing a stable tree gives
  a stable tree.
* `SymplecticGeometry.StableCurve.TreeCurve.continuous_smoothingNormalizationMap`: the map
  between the normalizations is continuous.
* `TreeCurve.exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq`,
  `TreeCurve.ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq`: within a class,
  the transition matrices of the branch matrices compose up to a nonzero scalar.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L)

/-! ### Transition matrices within a class -/

section Class

variable {C} {K : Type*} [Field K] {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K}
  {τ : C.Flag → K} {S : Set C.Flag}

/-- **The transition matrices within a class compose up to a nonzero scalar.** If the coordinate
matrices are invertible, the gluing parameters of the nodes of `S` do not vanish and the
components `u` and `v` lie in one class of the curve smoothed at `S`, then for every component
`w` the transition matrix of the branch matrices from `u` to `v` times that from `v` to `w` is a
nonzero multiple of that from `u` to `w`. -/
theorem exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq
    (hZ : ∀ e, (Z e).det ≠ 0) (hτ : ∀ f ∈ S, τ f ≠ 0) {u v : C.V}
    (huv : C.data.contractClass S u = C.data.contractClass S v) (w : C.V) :
    ∃ a : K, a ≠ 0 ∧ C.transitionMatrix (C.branchMatrix Z τ) u v *
      C.transitionMatrix (C.branchMatrix Z τ) v w =
        a • C.transitionMatrix (C.branchMatrix Z τ) u w :=
  C.exists_transitionMatrix_mul_transitionMatrix_of_crosses (M := C.branchMatrix Z τ)
    (fun e he ↦
      ⟨_, mul_ne_zero (hτ _ ((FlagPairData.contractClass_eq_iff C.isTree).1 huv e he))
          (mul_ne_zero (hZ _) (hZ _)),
        C.branchMatrix_mul_branchMatrix_rev Z τ e⟩) w

open scoped Matrix in
/-- **Changing the coordinate within a class.** If the coordinate matrices are invertible, the
gluing parameters of the nodes of `S` do not vanish and `u` and `v` lie in one class of the curve
smoothed at `S`, then carrying a point of the projective line of a component `w` to `u` by the
transition matrix of the branch matrices is carrying it to `v` and then from `v` to `u`. -/
theorem ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq
    (hZ : ∀ e, (Z e).det ≠ 0) (hτ : ∀ f ∈ S, τ f ≠ 0) {u v : C.V}
    (huv : C.data.contractClass S u = C.data.contractClass S v) (w : C.V) (z : Fin 2 → K) :
    OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ) u v *ᵥ
      (C.transitionMatrix (C.branchMatrix Z τ) v w *ᵥ z)) =
        OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ) u w *ᵥ z) := by
  obtain ⟨a, ha, h⟩ := exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq
    hZ hτ huv w
  rw [Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, OnePoint.ofHomogeneous_smul_of_ne_zero ha]

end Class

/-! ### The positions of the special points on their classes -/

section Point

variable (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
  (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ) (τ : C.Flag → ℂ)

open scoped Matrix

/-- **The Möbius transformation of a component onto its class.** For a component `u` of `C`, the
transition matrix of the branch matrices `C.branchMatrix Z τ` from `u` to the base component of
the class of `u` in the curve smoothed at the nodes with `τ f ≠ 0`, as an element of
`GL (Fin 2) ℂ`. It acts on the projective line `OnePoint ℂ` of `u`, carrying it to that of the
base component. The transition matrix is invertible when the coordinate matrices `Z e` are
(`TreeCurve.coe_smoothingMoebius`), since the path between the two components crosses only nodes
with `τ f ≠ 0`; otherwise this is the identity. -/
noncomputable def smoothingMoebius (u : C.V) : GL (Fin 2) ℂ :=
  if hd : (C.transitionMatrix (C.branchMatrix Z τ)
      (C.data.contractBase {f | τ f ≠ 0} (C.data.contractClass {f | τ f ≠ 0} u)) u).det ≠ 0 then
    Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd
  else 1

theorem smoothingMoebius_def (u : C.V) :
    C.smoothingMoebius Z τ u =
      if hd : (C.transitionMatrix (C.branchMatrix Z τ)
          (C.data.contractBase {f | τ f ≠ 0} (C.data.contractClass {f | τ f ≠ 0} u)) u).det ≠ 0
      then Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd
      else 1 :=
  (rfl)

/-- When the transition matrix of the branch matrices from `u` to the base component of its
class is invertible, it is the matrix of `C.smoothingMoebius Z τ u`. -/
theorem coe_smoothingMoebius_of_det_ne_zero {u : C.V}
    (hd : (C.transitionMatrix (C.branchMatrix Z τ)
      (C.data.contractBase {f | τ f ≠ 0} (C.data.contractClass {f | τ f ≠ 0} u)) u).det ≠ 0) :
    (C.smoothingMoebius Z τ u : Matrix (Fin 2) (Fin 2) ℂ) =
      C.transitionMatrix (C.branchMatrix Z τ)
        (C.data.contractBase {f | τ f ≠ 0} (C.data.contractClass {f | τ f ≠ 0} u)) u := by
  rw [smoothingMoebius_def, dite_eq_left hd,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero]

variable {Z} in
/-- For invertible coordinate matrices, the matrix of `C.smoothingMoebius Z τ u` is the
transition matrix of the branch matrices from `u` to the base component of its class. -/
theorem coe_smoothingMoebius (hZ : ∀ e, (Z e).det ≠ 0) (u : C.V) :
    (C.smoothingMoebius Z τ u : Matrix (Fin 2) (Fin 2) ℂ) =
      C.transitionMatrix (C.branchMatrix Z τ)
        (C.data.contractBase {f | τ f ≠ 0} (C.data.contractClass {f | τ f ≠ 0} u)) u :=
  C.coe_smoothingMoebius_of_det_ne_zero Z τ
    (det_transitionMatrix_branchMatrix_ne_zero_of_contractClass_eq hZ (fun _ hf ↦ hf)
      (C.data.contractClass_contractBase _ _))

variable {Z} in
/-- The Möbius transformation of a component in homogeneous coordinates: for invertible
coordinate matrices, it sends `z` to the point whose homogeneous coordinates are the transition
matrix times `OnePoint.toHomogeneous z`. -/
theorem smoothingMoebius_smul (hZ : ∀ e, (Z e).det ≠ 0) (u : C.V) (z : OnePoint ℂ) :
    C.smoothingMoebius Z τ u • z =
      OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ)
        (C.data.contractBase {f | τ f ≠ 0} (C.data.contractClass {f | τ f ≠ 0} u)) u *ᵥ
          OnePoint.toHomogeneous z) := by
  rw [← OnePoint.ofHomogeneous_mulVec_toHomogeneous, C.coe_smoothingMoebius τ hZ]

variable {Z} in
/-- The Möbius transformation of a component at a finite point `z`, for invertible coordinate
matrices: the transition matrix applied to `![z, 1]`. -/
theorem smoothingMoebius_smul_coe (hZ : ∀ e, (Z e).det ≠ 0) (u : C.V) (z : ℂ) :
    C.smoothingMoebius Z τ u • (z : OnePoint ℂ) =
      OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ)
        (C.data.contractBase {f | τ f ≠ 0} (C.data.contractClass {f | τ f ≠ 0} u)) u *ᵥ
          ![z, 1]) := by
  rw [C.smoothingMoebius_smul τ hZ, OnePoint.toHomogeneous_coe]

variable {Z} in
/-- The Möbius transformation of a component at the point of a nonzero vector `v`, for
invertible coordinate matrices: the point of the transition matrix applied to `v`. -/
theorem smoothingMoebius_smul_ofHomogeneous (hZ : ∀ e, (Z e).det ≠ 0) (u : C.V)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    C.smoothingMoebius Z τ u • OnePoint.ofHomogeneous v =
      OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ)
        (C.data.contractBase {f | τ f ≠ 0} (C.data.contractClass {f | τ f ≠ 0} u)) u *ᵥ v) := by
  rw [← OnePoint.ofHomogeneous_gl_smul _ hv, Units.smul_def, Matrix.smul_eq_mulVec,
    C.coe_smoothingMoebius τ hZ]

variable {C Z τ} in
/-- **The Möbius transformations across a smoothed node.** For invertible coordinate matrices and
a branch `e` with `τ e.1 ≠ 0`, the Möbius transformation of the target of `e` onto its class sends
`z` where that of the source of `e` sends the point of the branch matrix of `e` applied to the
homogeneous coordinates of `z`. -/
theorem smoothingMoebius_tgt_smul (hZ : ∀ e, (Z e).det ≠ 0) {e : (serreGraph C.data).E}
    (he : τ e.1 ≠ 0) (z : OnePoint ℂ) :
    C.smoothingMoebius Z τ ((serreGraph C.data).tgt e) • z =
      C.smoothingMoebius Z τ ((serreGraph C.data).src e) •
        OnePoint.ofHomogeneous (C.branchMatrix Z τ e *ᵥ OnePoint.toHomogeneous z) := by
  have hc : C.data.contractClass {f | τ f ≠ 0} ((serreGraph C.data).src e) =
      C.data.contractClass {f | τ f ≠ 0} ((serreGraph C.data).tgt e) :=
    FlagPairData.contractClass_src_eq_tgt he
  have hv : C.branchMatrix Z τ e *ᵥ OnePoint.toHomogeneous z ≠ 0 := fun h0 ↦
    OnePoint.toHomogeneous_ne_zero z
      (Matrix.eq_zero_of_mulVec_eq_zero (C.det_branchMatrix_ne_zero he (hZ _) (hZ _)) h0)
  rw [C.smoothingMoebius_smul_ofHomogeneous τ hZ _ hv, C.smoothingMoebius_smul τ hZ, ← hc,
    ← C.transitionMatrix_src_tgt (C.branchMatrix Z τ) e]
  exact (ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq hZ (fun _ hf ↦ hf)
    (FlagPairData.contractClass_contractBase _ _ _) _ _).symm

/-- **The position of a special point on its class.** For the special point `p` of the component
`u` of `C`, with homogeneous coordinates `y p` in the coordinate of `u`: the point of the
projective line of the base component of the class of `u`, in the curve smoothed at the nodes
with `τ f ≠ 0`, whose homogeneous coordinates are the transition matrix of the branch matrices
from `u` to that base component times `y p`. It may be `∞`. -/
noncomputable def smoothingPoint (p : C.Flag × Bool ⊕ L) : OnePoint ℂ :=
  OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ)
    (C.data.contractBase {f | τ f ≠ 0}
      (C.data.contractClass {f | τ f ≠ 0} (C.marking.specialPoint p).1))
    (C.marking.specialPoint p).1 *ᵥ y p)

theorem smoothingPoint_def (p : C.Flag × Bool ⊕ L) :
    C.smoothingPoint Z y τ p =
      OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z τ)
        (C.data.contractBase {f | τ f ≠ 0}
          (C.data.contractClass {f | τ f ≠ 0} (C.marking.specialPoint p).1))
        (C.marking.specialPoint p).1 *ᵥ y p) :=
  (rfl)

variable {Z y} in
/-- For invertible coordinate matrices and a nonzero vector `y p`, the position of the special
point `p` on its class is the image of its point under the Möbius transformation of its
component. -/
theorem smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint (hZ : ∀ e, (Z e).det ≠ 0)
    {p : C.Flag × Bool ⊕ L} (hp : y p ≠ 0) :
    C.smoothingMoebius Z τ (C.marking.specialPoint p).1 • OnePoint.ofHomogeneous (y p) =
      C.smoothingPoint Z y τ p := by
  rw [C.smoothingMoebius_smul_ofHomogeneous τ hZ _ hp, smoothingPoint_def]

variable {C Z y τ}

/-- **The surviving special points of a class have distinct positions.** If radii fit the
coordinate matrices `Z`, the vectors `y` of the special points, two special points of one
component with dependent vectors being equal, and the gluing parameters `τ`, then two different
special points of components in one class, each a mark or a flag point of a node with `τ f = 0`,
have different positions on the class. -/
theorem smoothingPoint_ne (h : ∃ r, C.NeckDiscs Z y τ r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    {p q : C.Flag × Bool ⊕ L}
    (hpq : C.data.contractClass {f | τ f ≠ 0} (C.marking.specialPoint p).1 =
      C.data.contractClass {f | τ f ≠ 0} (C.marking.specialPoint q).1)
    (hp : ∀ e, p = .inl e → τ e.1 = 0) (hq : ∀ e, q = .inl e → τ e.1 = 0) (hne : p ≠ q) :
    C.smoothingPoint Z y τ p ≠ C.smoothingPoint Z y τ q := by
  obtain ⟨r, hr⟩ := h
  rw [smoothingPoint_def, smoothingPoint_def, ← hpq]
  exact hr.ofHomogeneous_transitionMatrix_mulVec_ne hy (fun _ hf ↦ hf)
    (FlagPairData.contractClass_contractBase _ _ _)
    ((FlagPairData.contractClass_contractBase _ _ _).trans hpq) rfl rfl
    (fun e he h' ↦ h' (hp e he)) (fun e he h' ↦ h' (hq e he)) hne

end Point

/-! ### The smoothed tree -/

section Smoothing

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} (τ : C.Flag → ℂ) (h : ∃ r, C.NeckDiscs Z y τ r)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)

/-- **The tree of spheres smoothed at the nodes with nonzero gluing parameter.** For invertible
coordinate matrices `Z` at the branches, vectors `y` of homogeneous coordinates of the special
points of `C`, of which two on one component are dependent only if they are equal, and gluing
parameters `τ` that radii fit (`TreeCurve.NeckDiscs`): the tree of spheres whose components
are the classes of components of `C` joined by nodes with `τ f ≠ 0`, whose nodes are the nodes of
`C` with `τ f = 0`, joining the classes of their ends, and whose marks are those of `C`. Each
mark and each flag point of a remaining node sits on its class at its position
`C.smoothingPoint Z y τ`. -/
noncomputable def smoothing : TreeCurve L where
  V := C.data.ContractClass {f | τ f ≠ 0}
  Flag := {f // f ∉ {f | τ f ≠ 0}}
  fintypeFlag := Fintype.ofFinite _
  data :=
    { fst f := C.data.contractClass _ (C.data.fst f.val)
      snd f := C.data.contractClass _ (C.data.snd f.val)
      fstPt f := C.smoothingPoint Z y τ (.inl (f.val, false))
      sndPt f := C.smoothingPoint Z y τ (.inl (f.val, true))
      flagPointOf_injective' := by
        have key (e : {f // f ∉ {f | τ f ≠ 0}} × Bool) :
            flagPointOf (fun f ↦ C.data.contractClass {f | τ f ≠ 0} (C.data.fst f.val))
              (fun f ↦ C.data.contractClass _ (C.data.snd f.val))
              (fun f ↦ C.smoothingPoint Z y τ (.inl (f.val, false)))
              (fun f ↦ C.smoothingPoint Z y τ (.inl (f.val, true))) e =
            (⟨C.data.contractClass _ (C.marking.specialPoint (.inl (e.1.val, e.2))).1,
              C.smoothingPoint Z y τ (.inl (e.1.val, e.2))⟩ :
                Σ _ : C.data.ContractClass {f | τ f ≠ 0}, OnePoint ℂ) := by
          obtain ⟨f, _ | _⟩ := e <;> simp
        intro e e' he
        rw [key, key] at he
        by_contra hne
        refine smoothingPoint_ne h hy (Sigma.ext_iff.1 he).1 ?_ ?_ ?_
          (eq_of_heq (Sigma.ext_iff.1 he).2)
        · rintro _ ⟨⟩
          exact not_not.1 e.1.property
        · rintro _ ⟨⟩
          exact not_not.1 e'.1.property
        · intro h'
          obtain ⟨hf, hb⟩ := Prod.ext_iff.1 (Sum.inl_injective h')
          exact hne (Prod.ext (Subtype.ext hf) hb) }
  marking :=
    { point l := ⟨C.data.contractClass _ (C.marking.point l).1, C.smoothingPoint Z y τ (.inr l)⟩
      point_injective l l' hl := by
        by_contra hne
        refine smoothingPoint_ne (p := .inr l) (q := .inr l') h hy
          (by simpa only [Marking.specialPoint_inr] using (Sigma.ext_iff.1 hl).1)
          (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) (fun h' ↦ hne (Sum.inr_injective h'))
          (eq_of_heq (Sigma.ext_iff.1 hl).2)
      point_notMem_flagPointSet l hl := by
        rw [flagPointSet_eq_range] at hl
        obtain ⟨⟨f, b⟩, hf⟩ := hl
        have hf' : (⟨C.data.contractClass _ (C.marking.specialPoint (.inl (f.val, b))).1,
            C.smoothingPoint Z y τ (.inl (f.val, b))⟩ :
              Σ _ : C.data.ContractClass {f | τ f ≠ 0}, OnePoint ℂ) =
            ⟨C.data.contractClass _ (C.marking.specialPoint (.inr l)).1,
              C.smoothingPoint Z y τ (.inr l)⟩ := by
          rw [Marking.specialPoint_inr, ← hf]
          cases b <;> simp [fstPoint_def, sndPoint_def]
        exact smoothingPoint_ne h hy (Sigma.ext_iff.1 hf').1
          (by rintro _ ⟨⟩; exact not_not.1 f.property) (by rintro _ ⟨⟩) Sum.inl_ne_inr
          (eq_of_heq (Sigma.ext_iff.1 hf').2) }
  isTree := by
    convert isTree_serreGraph_contractNodes (S := {f | τ f ≠ 0}) C.isTree using 1
    exact FlagPairData.serreGraph_congr (fun f ↦ (FlagPairData.fst_contractNodes _ _ f).symm)
      (fun f ↦ (FlagPairData.snd_contractNodes _ _ f).symm)

/-- **The Serre graph of the smoothed tree is the contraction** of that of `C` at the nodes with
nonzero gluing parameter: the Serre graph of `C.data.contractNodes {f | τ f ≠ 0}`, which is the
collapse of that of `C` along these nodes (`TauCeti.NodalGluing.serreGraphContractNodesIso`). -/
theorem serreGraph_smoothing :
    serreGraph (C.smoothing τ h hy).data = serreGraph (C.data.contractNodes {f | τ f ≠ 0}) :=
  FlagPairData.serreGraph_congr (fun f ↦ (FlagPairData.fst_contractNodes _ _ f).symm)
    (fun f ↦ (FlagPairData.snd_contractNodes _ _ f).symm)

/-- **The components of the smoothed tree are the classes** of components of `C` joined by
nodes with nonzero gluing parameter. -/
noncomputable def smoothingComponentEquiv :
    (C.smoothing τ h hy).V ≃ C.data.ContractClass {f | τ f ≠ 0} :=
  Equiv.refl _

/-- **The nodes of the smoothed tree are the nodes of `C` with vanishing gluing parameter.** -/
noncomputable def smoothingNodeEquiv : (C.smoothing τ h hy).Flag ≃ {f // τ f = 0} :=
  Equiv.subtypeEquivRight fun _ ↦ not_not

/-- The first end of a node of the smoothed tree is the class of its first end in `C`. -/
@[simp]
theorem smoothingComponentEquiv_fst (f : (C.smoothing τ h hy).Flag) :
    C.smoothingComponentEquiv τ h hy ((C.smoothing τ h hy).data.fst f) =
      C.data.contractClass _ (C.data.fst (C.smoothingNodeEquiv τ h hy f)) :=
  (rfl)

/-- The second end of a node of the smoothed tree is the class of its second end in `C`. -/
@[simp]
theorem smoothingComponentEquiv_snd (f : (C.smoothing τ h hy).Flag) :
    C.smoothingComponentEquiv τ h hy ((C.smoothing τ h hy).data.snd f) =
      C.data.contractClass _ (C.data.snd (C.smoothingNodeEquiv τ h hy f)) :=
  (rfl)

/-- The first flag point of a node of the smoothed tree sits at the position of its first flag
point in `C` on the class. -/
@[simp]
theorem fstPt_smoothing (f : (C.smoothing τ h hy).Flag) :
    (C.smoothing τ h hy).data.fstPt f =
      C.smoothingPoint Z y τ (.inl ((C.smoothingNodeEquiv τ h hy f : C.Flag), false)) :=
  (rfl)

/-- The second flag point of a node of the smoothed tree sits at the position of its second flag
point in `C` on the class. -/
@[simp]
theorem sndPt_smoothing (f : (C.smoothing τ h hy).Flag) :
    (C.smoothing τ h hy).data.sndPt f =
      C.smoothingPoint Z y τ (.inl ((C.smoothingNodeEquiv τ h hy f : C.Flag), true)) :=
  (rfl)

/-- The mark of a label on the smoothed tree lies on the class of its component in `C`. -/
@[simp]
theorem smoothingComponentEquiv_fst_marking_point_smoothing (l : L) :
    C.smoothingComponentEquiv τ h hy ((C.smoothing τ h hy).marking.point l).1 =
      C.data.contractClass _ (C.marking.point l).1 :=
  (rfl)

/-- The component of the mark of a label on the smoothed tree is the class of its component in
`C`, as a component of the smoothed tree. -/
theorem fst_marking_point_smoothing (l : L) :
    ((C.smoothing τ h hy).marking.point l).1 =
      (C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ (C.marking.point l).1) :=
  (Equiv.eq_symm_apply _).2 (C.smoothingComponentEquiv_fst_marking_point_smoothing τ h hy l)

/-- The mark of a label on the smoothed tree sits at its position on the class. -/
@[simp]
theorem snd_marking_point_smoothing (l : L) :
    ((C.smoothing τ h hy).marking.point l).2 = C.smoothingPoint Z y τ (.inr l) :=
  (rfl)

/-- The special point of `C` that a branch or a label of the smoothed tree names: the same branch
of the corresponding node of `C`, or the same label. -/
noncomputable def smoothingSpecialPointIndex :
    (C.smoothing τ h hy).Flag × Bool ⊕ L → C.Flag × Bool ⊕ L :=
  Sum.map (fun e ↦ ((C.smoothingNodeEquiv τ h hy e.1 : C.Flag), e.2)) id

@[simp]
theorem smoothingSpecialPointIndex_inl (e : (C.smoothing τ h hy).Flag × Bool) :
    C.smoothingSpecialPointIndex τ h hy (.inl e) =
      .inl ((C.smoothingNodeEquiv τ h hy e.1 : C.Flag), e.2) :=
  (rfl)

@[simp]
theorem smoothingSpecialPointIndex_inr (l : L) :
    C.smoothingSpecialPointIndex τ h hy (.inr l) = .inr l :=
  (rfl)

/-- **The special points of `C` that the smoothed tree keeps.** A special point of `C` is named
by a branch or a label of the smoothed tree exactly when it is a mark or a flag point of a node
with `τ f = 0`. -/
theorem mem_range_smoothingSpecialPointIndex_iff {q : C.Flag × Bool ⊕ L} :
    q ∈ Set.range (C.smoothingSpecialPointIndex τ h hy) ↔ ∀ e, q = .inl e → τ e.1 = 0 := by
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨e | l, rfl⟩ e' he'
    · cases he'
      exact (C.smoothingNodeEquiv τ h hy e.1).property
    · cases he'
  · obtain e | l := q
    · exact ⟨.inl ((C.smoothingNodeEquiv τ h hy).symm ⟨e.1, hq e rfl⟩, e.2), by simp⟩
    · exact ⟨.inr l, smoothingSpecialPointIndex_inr _ _ _ _ l⟩

/-- **The special points of the smoothed tree.** The special point of a branch or a label of the
smoothed tree lies on the class of the component of the corresponding special point of `C`, at
the position of that special point on the class. -/
theorem specialPoint_smoothing (p : (C.smoothing τ h hy).Flag × Bool ⊕ L) :
    (C.smoothing τ h hy).marking.specialPoint p =
      ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _
          (C.marking.specialPoint (C.smoothingSpecialPointIndex τ h hy p)).1),
        C.smoothingPoint Z y τ (C.smoothingSpecialPointIndex τ h hy p)⟩ := by
  obtain ⟨⟨f, _ | _⟩⟩ | l := p
  · simp [fstPoint_def, Equiv.eq_symm_apply]
  · simp [sndPoint_def, Equiv.eq_symm_apply]
  · rw [Marking.specialPoint_inr]
    exact Sigma.ext (by simp [Equiv.eq_symm_apply])
      (heq_of_eq (C.snd_marking_point_smoothing τ h hy l))

/-- **The special points of a class of the smoothed tree** are the positions of the special points
of `C` on components of the class, other than the flag points of the nodes with nonzero gluing
parameter. -/
theorem specialPoints_smoothing (c : (C.smoothing τ h hy).V) :
    (C.smoothing τ h hy).marking.specialPoints c = C.smoothingPoint Z y τ ''
      {p | C.data.contractClass _ (C.marking.specialPoint p).1 =
        C.smoothingComponentEquiv τ h hy c ∧ ∀ e, p = .inl e → τ e.1 = 0} := by
  ext z
  simp only [Marking.mem_specialPoints_iff_exists_specialPoint, specialPoint_smoothing,
    Set.mem_image, Set.mem_ofPred_eq, Equiv.symm_apply_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨hp, (C.mem_range_smoothingSpecialPointIndex_iff τ h hy).1 ⟨p, rfl⟩⟩, rfl⟩
  · rintro ⟨p, ⟨hc, hp⟩, rfl⟩
    obtain ⟨q, rfl⟩ := (C.mem_range_smoothingSpecialPointIndex_iff τ h hy).2 hp
    exact ⟨q, hc, rfl⟩

/-- **Smoothing a stable tree gives a stable tree.** If the tree of spheres `C` is stable, so is
the tree `C.smoothing τ h hy` smoothed at the nodes with nonzero gluing parameter: each class
keeps at least three special points of `C`, marks or flag points of nodes with `τ f = 0`
(`TauCeti.NodalGluing.Marking.two_lt_encard_contractClass`), and these have distinct positions
on it (`TreeCurve.smoothingPoint_ne`). -/
theorem isStable_smoothing [Fintype L] (hC : C.IsStable) : (C.smoothing τ h hy).IsStable := by
  refine (isStable_iff_forall_two_lt_encard _).2 fun c ↦ ?_
  have hinj : Set.InjOn (C.smoothingPoint Z y τ)
      {p | C.data.contractClass _ (C.marking.specialPoint p).1 =
        C.smoothingComponentEquiv τ h hy c ∧ ∀ e, p = .inl e → τ e.1 = 0} :=
    fun p hp q hq hpq ↦
      not_not.1 fun hne ↦ smoothingPoint_ne h hy (hp.1.trans hq.1.symm) hp.2 hq.2 hne hpq
  rw [specialPoints_smoothing, hinj.encard_image]
  simpa only [Set.mem_ofPred_eq, not_not] using
    C.marking.two_lt_encard_contractClass C.isTree (c := C.smoothingComponentEquiv τ h hy c)
      fun i _ ↦ C.isStable_iff_forall_two_lt_encard.1 hC i

/-- **The map between the normalizations.** It sends a point `⟨u, z⟩` of the normalization of
`C` to the point of the normalization of the smoothed tree `C.smoothing τ h hy` on the class of
`u`, at the image of `z` under the Möbius transformation `C.smoothingMoebius Z τ u`. -/
noncomputable def smoothingNormalizationMap (p : Σ _ : C.V, OnePoint ℂ) :
    Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ :=
  ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ p.1),
    C.smoothingMoebius Z τ p.1 • p.2⟩

theorem smoothingNormalizationMap_def (p : Σ _ : C.V, OnePoint ℂ) :
    C.smoothingNormalizationMap τ h hy p =
      ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ p.1),
        C.smoothingMoebius Z τ p.1 • p.2⟩ :=
  (rfl)

/-- The image of a point `⟨u, z⟩` under `TreeCurve.smoothingNormalizationMap` lies on the class
of `u`. -/
@[simp]
theorem fst_smoothingNormalizationMap (p : Σ _ : C.V, OnePoint ℂ) :
    (C.smoothingNormalizationMap τ h hy p).1 =
      (C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ p.1) :=
  (rfl)

/-- The image of a point `⟨u, z⟩` under `TreeCurve.smoothingNormalizationMap` sits at
`C.smoothingMoebius Z τ u • z`. -/
@[simp]
theorem snd_smoothingNormalizationMap (p : Σ _ : C.V, OnePoint ℂ) :
    (C.smoothingNormalizationMap τ h hy p).2 = C.smoothingMoebius Z τ p.1 • p.2 :=
  (rfl)

/-- **The map between the normalizations is continuous.** On each component it is a Möbius
transformation into one component of the normalization of the smoothed tree. -/
theorem continuous_smoothingNormalizationMap :
    Continuous (C.smoothingNormalizationMap τ h hy) := by
  refine continuous_sigma fun u ↦ ?_
  simp_rw [smoothingNormalizationMap_def]
  exact continuous_sigmaMk.comp (continuous_const_smul _)

end Smoothing

/-! ### Smoothings at equal branch matrices -/

section OfEq

open scoped Manifold ContDiff

variable {C} {Z Z' : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ τ' : C.Flag → ℂ}

/-- The positions of the special points on their classes depend on the coordinate matrices and
the gluing parameters only through the branch matrices and the set of nodes with nonzero gluing
parameter. -/
theorem smoothingPoint_congr (hB : C.branchMatrix Z τ = C.branchMatrix Z' τ')
    (hS : {f | τ f ≠ 0} = {f | τ' f ≠ 0}) :
    C.smoothingPoint Z y τ = C.smoothingPoint Z' y τ' := by
  funext p
  rw [smoothingPoint_def, smoothingPoint_def, hB, hS]

/-- The Möbius transformations of the components onto their classes depend on the coordinate
matrices and the gluing parameters only through the branch matrices and the set of nodes with
nonzero gluing parameter. -/
theorem smoothingMoebius_congr (hB : C.branchMatrix Z τ = C.branchMatrix Z' τ')
    (hS : {f | τ f ≠ 0} = {f | τ' f ≠ 0}) :
    C.smoothingMoebius Z τ = C.smoothingMoebius Z' τ' := by
  funext u
  rw [smoothingMoebius_def, smoothingMoebius_def, hB, hS]

/-- **The special points of smoothings at equal branch matrices correspond.** Let `(Z, τ)` and
`(Z', τ')` have the same branch matrices and the same nodes with nonzero gluing parameter. Map
the components of the smoothing of `C` at `τ` in the coordinates `Z` to those of the smoothing
at `τ'` in the coordinates `Z'` through the classes of the components of `C`, and its nodes
through the nodes of `C` with vanishing gluing parameter. Then the special point of each label
of the first smoothing, kept at its position on the image of its component, is the special point
of the second smoothing of the image label. This is the hypothesis of
`TreeCurve.Iso.ofComponentEquiv` in `TreeCurve.smoothingIsoOfEq`. -/
theorem specialPoint_smoothing_congr (hB : C.branchMatrix Z τ = C.branchMatrix Z' τ')
    (hS : {f | τ f ≠ 0} = {f | τ' f ≠ 0})
    (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) (p : (C.smoothing τ h hy).Flag × Bool ⊕ L) :
    (⟨((C.smoothingComponentEquiv τ h hy).trans
          (((SerreGraph.Iso.refl (serreGraph C.data)).contractClassEquiv
              (SerreGraph.Iso.fst_refl_equivE_mem_iff hS)).trans
            (C.smoothingComponentEquiv τ' h' hy).symm))
          ((C.smoothing τ h hy).marking.specialPoint p).1,
        ((C.smoothing τ h hy).marking.specialPoint p).2⟩ :
        Σ _ : (C.smoothing τ' h' hy).V, OnePoint ℂ) =
      (C.smoothing τ' h' hy).marking.specialPoint
        (Sum.map (((C.smoothingNodeEquiv τ h hy).trans
          ((Equiv.subtypeEquivRight fun f ↦ not_iff_not.1 (Set.ext_iff.1 hS f)).trans
            (C.smoothingNodeEquiv τ' h' hy).symm)).prodCongr (Equiv.refl Bool)) id p) := by
  rw [specialPoint_smoothing, specialPoint_smoothing, smoothingPoint_congr hB hS]
  obtain ⟨f, b⟩ | l := p <;> simp

/-- **Smoothings at equal branch matrices are isomorphic.** If the coordinate matrices and gluing
parameters `(Z, τ)` and `(Z', τ')` have the same branch matrices, the smoothings of `C` at `τ` in
the coordinates `Z` and at `τ'` in the coordinates `Z'` are isomorphic, by the identity on each
class (`TreeCurve.smoothingIsoOfEq_mk`). The coordinate matrices are invertible by the neck-disc
hypotheses, so the two data also have the same nodes with nonzero gluing parameter
(`TreeCurve.setOf_ne_zero_eq_of_branchMatrix_eq`). This holds in particular at equal data, and at
data that differ by a dilation of the coordinates (`TreeCurve.smoothingIsoOfDilation`). -/
noncomputable def smoothingIsoOfEq (hB : C.branchMatrix Z τ = C.branchMatrix Z' τ')
    (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) :
    (C.smoothing τ h hy).Iso (C.smoothing τ' h' hy) :=
  have hS : {f | τ f ≠ 0} = {f | τ' f ≠ 0} := C.setOf_ne_zero_eq_of_branchMatrix_eq hB
    h.choose_spec.det_ne_zero h'.choose_spec.det_ne_zero
  Iso.ofComponentEquiv
    ((C.smoothingComponentEquiv τ h hy).trans
      (((SerreGraph.Iso.refl (serreGraph C.data)).contractClassEquiv
          (SerreGraph.Iso.fst_refl_equivE_mem_iff hS)).trans
        (C.smoothingComponentEquiv τ' h' hy).symm))
    ((C.smoothingNodeEquiv τ h hy).trans
      ((Equiv.subtypeEquivRight fun f ↦ not_iff_not.1 (Set.ext_iff.1 hS f)).trans
        (C.smoothingNodeEquiv τ' h' hy).symm))
    (specialPoint_smoothing_congr hB hS h h' hy)

/-- `TreeCurve.smoothingIsoOfEq` is the isomorphism of `TreeCurve.Iso.ofComponentEquiv` whose
equivalence of components passes through the classes of the components of `C` (the same for the
two data), and whose equivalence of nodes passes through the nodes of `C` with vanishing gluing
parameter. -/
theorem smoothingIsoOfEq_def (hB : C.branchMatrix Z τ = C.branchMatrix Z' τ')
    (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) :
    smoothingIsoOfEq hB h h' hy =
      have hS : {f | τ f ≠ 0} = {f | τ' f ≠ 0} := C.setOf_ne_zero_eq_of_branchMatrix_eq hB
        h.choose_spec.det_ne_zero h'.choose_spec.det_ne_zero
      Iso.ofComponentEquiv
        ((C.smoothingComponentEquiv τ h hy).trans
          (((SerreGraph.Iso.refl (serreGraph C.data)).contractClassEquiv
              (SerreGraph.Iso.fst_refl_equivE_mem_iff hS)).trans
            (C.smoothingComponentEquiv τ' h' hy).symm))
        ((C.smoothingNodeEquiv τ h hy).trans
          ((Equiv.subtypeEquivRight fun f ↦ not_iff_not.1 (Set.ext_iff.1 hS f)).trans
            (C.smoothingNodeEquiv τ' h' hy).symm))
        (specialPoint_smoothing_congr hB hS h h' hy) :=
  (rfl)

/-- `TreeCurve.smoothingIsoOfEq` sends the point `z` of the class of a component `v` to the point
`z` of the class of `v`. -/
theorem smoothingIsoOfEq_mk (hB : C.branchMatrix Z τ = C.branchMatrix Z' τ')
    (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) (v : C.V) (z : OnePoint ℂ) :
    smoothingIsoOfEq hB h h' hy
        ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v), z⟩ =
      ⟨(C.smoothingComponentEquiv τ' h' hy).symm (C.data.contractClass _ v), z⟩ := by
  rw [smoothingIsoOfEq_def, Iso.ofComponentEquiv_apply]
  simp

/-- `TreeCurve.smoothingIsoOfEq` commutes with the maps `TreeCurve.smoothingNormalizationMap` from
the normalization of `C` to those of the two smoothings. -/
@[simp]
theorem smoothingIsoOfEq_smoothingNormalizationMap
    (hB : C.branchMatrix Z τ = C.branchMatrix Z' τ')
    (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) (p : Σ _ : C.V, OnePoint ℂ) :
    smoothingIsoOfEq hB h h' hy (C.smoothingNormalizationMap τ h hy p) =
      C.smoothingNormalizationMap τ' h' hy p := by
  rw [smoothingNormalizationMap_def, smoothingNormalizationMap_def, smoothingIsoOfEq_mk,
    smoothingMoebius_congr hB (C.setOf_ne_zero_eq_of_branchMatrix_eq hB
      h.choose_spec.det_ne_zero h'.choose_spec.det_ne_zero)]

/-- **Smoothings at coordinates rescaled by a dilation are isomorphic.** If `c ≠ 0`, the
coordinate matrices `Z'` are `Z e * !![c, 0; 0, 1]`, which give the point of coordinate `c * u` in
`Z e` the coordinate `u`, and the gluing parameters `τ'` are `τ / c ^ 2`, then the smoothings of
`C` at `τ` in the coordinates `Z` and at `τ'` in the coordinates `Z'` are isomorphic, by the
identity on each class (`TreeCurve.smoothingIsoOfDilation_mk`): the two data have the same branch
matrices (`TreeCurve.branchMatrix_mul_dilation`). -/
noncomputable def smoothingIsoOfDilation {c : ℂ} (hc : c ≠ 0)
    (hZ : ∀ e, Z' e = Z e * !![c, 0; 0, 1]) (hτ : τ' = (c ^ 2)⁻¹ • τ)
    (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) :
    (C.smoothing τ h hy).Iso (C.smoothing τ' h' hy) :=
  smoothingIsoOfEq
    (by rw [funext hZ, hτ, C.branchMatrix_mul_dilation Z τ hc]) h h' hy

/-- `TreeCurve.smoothingIsoOfDilation` is `TreeCurve.smoothingIsoOfEq`, at the equation of branch
matrices given by `TreeCurve.branchMatrix_mul_dilation`. -/
theorem smoothingIsoOfDilation_def {c : ℂ} (hc : c ≠ 0)
    (hZ : ∀ e, Z' e = Z e * !![c, 0; 0, 1]) (hτ : τ' = (c ^ 2)⁻¹ • τ)
    (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) :
    smoothingIsoOfDilation hc hZ hτ h h' hy =
      smoothingIsoOfEq (by rw [funext hZ, hτ, C.branchMatrix_mul_dilation Z τ hc]) h h' hy :=
  (rfl)

/-- `TreeCurve.smoothingIsoOfDilation` sends the point `z` of the class of a component `v` to the
point `z` of the class of `v`. -/
theorem smoothingIsoOfDilation_mk {c : ℂ} (hc : c ≠ 0)
    (hZ : ∀ e, Z' e = Z e * !![c, 0; 0, 1]) (hτ : τ' = (c ^ 2)⁻¹ • τ)
    (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) (v : C.V) (z : OnePoint ℂ) :
    smoothingIsoOfDilation hc hZ hτ h h' hy
        ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v), z⟩ =
      ⟨(C.smoothingComponentEquiv τ' h' hy).symm (C.data.contractClass _ v), z⟩ := by
  rw [smoothingIsoOfDilation_def, smoothingIsoOfEq_mk]

/-- `TreeCurve.smoothingIsoOfDilation` commutes with the maps
`TreeCurve.smoothingNormalizationMap` from the normalization of `C` to those of the two
smoothings. -/
@[simp]
theorem smoothingIsoOfDilation_smoothingNormalizationMap {c : ℂ} (hc : c ≠ 0)
    (hZ : ∀ e, Z' e = Z e * !![c, 0; 0, 1]) (hτ : τ' = (c ^ 2)⁻¹ • τ)
    (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) (p : Σ _ : C.V, OnePoint ℂ) :
    smoothingIsoOfDilation hc hZ hτ h h' hy (C.smoothingNormalizationMap τ h hy p) =
      C.smoothingNormalizationMap τ' h' hy p := by
  rw [smoothingIsoOfDilation_def, smoothingIsoOfEq_smoothingNormalizationMap]

end OfEq

end TreeCurve

end SymplecticGeometry.StableCurve

end
