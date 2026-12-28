/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Neck
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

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
(`TreeCurve.smoothingMoebius_smul`). A special point `p` of `u` sits at
`TreeCurve.smoothingPoint C Z y τ p`, the point of the transition matrix times `y p`, which may be
`∞`. When radii fit the necks (`TreeCurve.NeckDiscs`), the special points of one class that
survive the smoothing, the marks and the flag points of the nodes with `τ f = 0`, go to pairwise
distinct points (`TreeCurve.smoothingPoint_ne`); this is
`TreeCurve.NeckDiscs.ofHomogeneous_transitionMatrix_mulVec_ne` of `Smoothing/Neck.lean`.

The affine smoothing, with special points at finite positions `x p`, is the case of the affine
coordinates `Z e = !![1, x (.inl e); 0, 1]` at the flag points, for which the branch matrices are
the plumbing matrices (`TreeCurve.branchMatrix_eq_plumbingMatrix`), and of the vectors
`![x p, 1]`. `Smoothing/Incl.lean` and `Smoothing/Zero.lean` use this case. In these coordinates
a disc of radius `r f` at a flag point is the closed disc of radius `r f` around its position
(`Matrix.adjugate_affine_mulVec`), which gives the distances between the positions
(`TreeCurve.NeckDiscs.lt_norm_sub`, `TreeCurve.NeckDiscs.lt_norm_sub_of_norm_sub_le`) and the
necks along a path for the plumbing matrices
(`TreeCurve.NeckDiscs.exists_transitionMatrix_mulVec_toHomogeneous_eq_smul`).

They make up the smoothed tree `TreeCurve.smoothing C τ h hy : TreeCurve L`. Its components are
the classes (`TreeCurve.smoothingComponentEquiv`), its nodes are the nodes with `τ f = 0`
(`TreeCurve.smoothingNodeEquiv`), joining the classes of their ends, and its marks are those of
`C`, each at its point above. Its Serre graph is that of `C.data.contractNodes {f | τ f ≠ 0}`,
the collapse of that of `C` along the nodes with `τ f ≠ 0` (`TreeCurve.serreGraph_smoothing`,
since a Serre graph depends only on the ends of the nodes,
`TauCeti.NodalGluing.FlagPairData.serreGraph_congr`), a tree by
`TauCeti.NodalGluing.isTree_serreGraph_contractNodes`.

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

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingPoint_ne`: the surviving special points of
  one class have distinct positions.
* `SymplecticGeometry.StableCurve.TreeCurve.specialPoint_smoothing`,
  `SymplecticGeometry.StableCurve.TreeCurve.specialPoints_smoothing`: the special points of the
  smoothed tree, and those of each of its components.
* `SymplecticGeometry.StableCurve.TreeCurve.serreGraph_smoothing`: the Serre graph of the
  smoothed tree is that of the contraction of `C` at the nodes with nonzero gluing parameter.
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

/-! ### The neck discs in affine coordinates -/

section Affine

open scoped Matrix

namespace NeckDiscs

variable {C} {x : C.Flag × Bool ⊕ L → ℂ} {t : C.Flag → ℂ} {r : C.Flag → ℝ}

/-- For affine coordinates at the flag points, another special point of the component of a flag
point of `f` lies farther than `r f` from it. -/
theorem lt_norm_sub
    (h : C.NeckDiscs (fun e ↦ !![1, x (.inl e); 0, 1]) (fun p ↦ ![x p, 1]) t r)
    {e : (serreGraph C.data).E} {q : C.Flag × Bool ⊕ L}
    (hq : (C.marking.specialPoint q).1 = (C.marking.specialPoint (.inl e)).1)
    (hne : q ≠ .inl e) : r e.1 < ‖x q - x (.inl e)‖ := by
  have := h.lt_norm e q hq hne
  simp only [Matrix.adjugate_affine_mulVec] at this
  simpa using this

/-- For affine coordinates at the flag points, a point of the closed disc around a flag point of
a node lies farther than the radius of another node from a flag point of that node on the same
component. -/
theorem lt_norm_sub_of_norm_sub_le
    (h : C.NeckDiscs (fun e ↦ !![1, x (.inl e); 0, 1]) (fun p ↦ ![x p, 1]) t r)
    {e e' : (serreGraph C.data).E} (hne : e.1 ≠ e'.1)
    (hsrc : (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e')).1)
    {y : ℂ} (hy : ‖y - x (.inl e)‖ ≤ r e.1) : r e'.1 < ‖y - x (.inl e')‖ := by
  have := h.lt_norm_of_norm_le e e' hne hsrc ![y, 1] (fun h0 ↦ by simpa using congrFun h0 1)
    (by simp only [Matrix.adjugate_affine_mulVec]; simpa using hy)
  simp only [Matrix.adjugate_affine_mulVec] at this
  simpa using this

/-- **A point seen from another component, in affine coordinates.** The case of affine
coordinates `!![1, x (.inl e); 0, 1]` of
`TreeCurve.NeckDiscs.eq_or_norm_lt_transitionMatrix_mulVec`, for the plumbing matrices: let `z`
be a point of the projective line of `u` that, if it is finite, lies outside the closed disc of
radius `‖t e'.1‖ / r e'.1` around the position of the flag point of the reverse of the last branch
`e'` of the path in the tree from `m` to `u`. The transition matrix of the plumbing matrices from
`m` to `u` sends the homogeneous coordinates of `z` to a nonzero multiple of a vector `V`: either
`u = m` and `V` gives `z`, or `V = ![y, 1]` with `y` in the open disc of radius `r e.1` around the
position of the flag point of the first branch `e` of the path, and in the closed disc of radius
`‖t e.1‖ / r e.1` around it if `u` is not the target of `e`. -/
theorem exists_transitionMatrix_mulVec_toHomogeneous_eq_smul
    (h : C.NeckDiscs (fun e ↦ !![1, x (.inl e); 0, 1]) (fun p ↦ ![x p, 1]) t r)
    {m u : C.V} {z : OnePoint ℂ}
    (hz : ∀ e', (serreGraph C.data).Crosses m u e' → (serreGraph C.data).tgt e' = u →
      ∀ w : ℂ, z = w → ‖t e'.1‖ / r e'.1 < ‖w - x (.inl ((serreGraph C.data).rev e'))‖) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ V : Fin 2 → ℂ,
      C.transitionMatrix (C.plumbingMatrix x t) m u *ᵥ OnePoint.toHomogeneous z = c • V ∧
        (u = m ∧ V = OnePoint.toHomogeneous z ∨ ∃ e y, (serreGraph C.data).src e = m ∧
          (serreGraph C.data).Crosses m u e ∧ V = ![y, 1] ∧ ‖y - x (.inl e)‖ < r e.1 ∧
            (u ≠ (serreGraph C.data).tgt e → ‖y - x (.inl e)‖ ≤ ‖t e.1‖ / r e.1)) := by
  -- The point `z` lies outside the core at the last neck of the path.
  have hP : ∀ e', (serreGraph C.data).Crosses m u e' → (serreGraph C.data).tgt e' = u →
      ‖t e'.1‖ * ‖((!![1, x (.inl ((serreGraph C.data).rev e')); 0, 1]).adjugate *ᵥ
        OnePoint.toHomogeneous z) 1‖ < r e'.1 *
          ‖((!![1, x (.inl ((serreGraph C.data).rev e')); 0, 1]).adjugate *ᵥ
            OnePoint.toHomogeneous z) 0‖ := by
    intro e' he' heu
    induction z using OnePoint.rec with
    | infty =>
      simp [h.pos e'.1]
    | coe w =>
      have := hz e' he' heu w rfl
      rw [div_lt_iff₀ (h.pos e'.1)] at this
      rw [OnePoint.toHomogeneous_coe, Matrix.adjugate_affine_mulVec]
      simpa [mul_comm] using this
  rcases h.eq_or_norm_lt_transitionMatrix_mulVec hP with hum | ⟨e, hse, he, hlt, hle⟩
  · subst hum
    exact ⟨1, one_ne_zero, _, by rw [C.transitionMatrix_self, Matrix.one_mulVec, one_smul],
      .inl ⟨rfl, rfl⟩⟩
  · rw [C.branchMatrix_affine_eq_plumbingMatrix] at hlt hle
    set V := C.transitionMatrix (C.plumbingMatrix x t) m u *ᵥ OnePoint.toHomogeneous z
    have hV : V = ![V 0, V 1] := by
      ext k
      fin_cases k <;> rfl
    simp only [Matrix.adjugate_affine_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] at hlt hle
    have hV1 : V 1 ≠ 0 := by
      intro h1
      simp only [h1, norm_zero, mul_zero] at hlt
      exact (norm_nonneg _).not_gt hlt
    have hpos := norm_pos_iff.2 hV1
    have hy : V 0 / V 1 - x (.inl e) = (V 0 - x (.inl e) * V 1) / V 1 := by
      field_simp
    refine ⟨V 1, hV1, _, ?_, .inr ⟨e, V 0 / V 1, hse, he, rfl, ?_, fun hne ↦ ?_⟩⟩
    · conv_lhs => rw [hV]
      ext k
      fin_cases k <;> simp [mul_div_cancel₀ _ hV1]
    · rw [hy, norm_div, div_lt_iff₀ hpos]
      exact hlt
    · rw [hy, norm_div, div_le_div_iff₀ hpos (h.pos e.1), mul_comm (‖t e.1‖)]
      linarith [hle hne]

end NeckDiscs

end Affine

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
    refine ⟨_, ⟨hp, ?_⟩, rfl⟩
    obtain e | l := p
    · rintro _ ⟨⟩
      exact (C.smoothingNodeEquiv τ h hy e.1).property
    · rintro _ ⟨⟩
  · rintro ⟨p, ⟨hc, hp⟩, rfl⟩
    obtain ⟨f, b⟩ | l := p
    · exact ⟨.inl ((C.smoothingNodeEquiv τ h hy).symm ⟨f, hp _ rfl⟩, b), by simpa using hc,
        by simp⟩
    · exact ⟨.inr l, by simpa using hc, rfl⟩

end Smoothing

end TreeCurve

end SymplecticGeometry.StableCurve

end
