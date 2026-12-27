/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Matrix
public import TauCeti.Topology.Compactification.OnePoint.Division
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The plumbing of a stable tree of spheres

This file defines the plumbing of a stable tree of spheres `C : TreeCurve L`, as in
McDuff–Salamon's Appendix D, from the parameters along the stratum of
`Smooth/Plumbing/Stratum.lean` and the gluing parameters, through the vectors of the marks of
`Smooth/Plumbing/Matrix.lean`, and the point `TreeCurve.toModuli C hC` of the space of stable
curves of `C`.

For any branch matrices `M` and homogeneous coordinates `m` of the marks, a component `w` and a
quadruple `q` of labels, `TreeCurve.crossRatioNum C M m w q` and `TreeCurve.crossRatioDen C M m w q`
are the numerator and the denominator of the cross ratio of the vectors of the marks of `q` on
`w`, as below; they commute with ring homomorphisms (`TreeCurve.map_crossRatioNum`,
`TreeCurve.map_crossRatioDen`). The plumbing uses them for the plumbing matrices.

For a quadruple `q` of labels, `TreeCurve.plumbComponent C q` is a component onto which the
projections of the marks of `q 0`, `q 1`, `q 2` are distinct. With `v k` the vectors of the marks
of `q k` on it, over the polynomial ring of the parameters, and `[u, w]` the determinant of the
matrix with rows `u` and `w`, the cross ratio `TreeCurve.plumbCrossRatios C s t q` is the
quotient of `TreeCurve.plumbNum C q = [v₂, v₁] [v₀, v₃]` by `TreeCurve.plumbDen C q =
[v₀, v₁] [v₂, v₃]` at `(s, t)`, taken in `OnePoint ℂ` by Tau Ceti's `OnePoint.projDiv`. Where
the first three vectors span distinct lines, which holds near `(0, 0)`, this is the cross ratio
of the points `OnePoint.ofHomogeneous` of the four vectors (`OnePoint.crossRatio_eq_det`),
and no power of the `t f` has to be divided out. At `(0, 0)` it is `C.crossRatios`
(`TreeCurve.plumbCrossRatios_zero`), so where the cross ratio of the tree is finite the
denominator does not vanish near `(0, 0)` (`TreeCurve.eventually_eval_plumbDen_ne_zero`). Where
moreover no `t f` vanishes, the vectors of
the marks on any one component span pairwise distinct points, related to those on any other
component by an invertible matrix, so the cross ratios are those of a configuration. Since such
parameters are dense and the cross ratios are continuous near `(0, 0)`, they lie in the closed set
`moduliSet L` near `(0, 0)` (`TreeCurve.eventually_plumbCrossRatios_mem_moduliSet`). At `(0, 0)`
this says that the cross ratios of a stable tree lie in `moduliSet L`
(`TreeCurve.crossRatios_mem_moduliSet`), so a stable tree `C` defines a point
`TreeCurve.toModuli C hC` of `Moduli L`. It depends only on the isomorphism class of `C`
(`TreeCurve.toModuli_eq_of_iso`), and for the curve with one component it is the cross-ratio
vector of the configuration (`TreeCurve.toModuli_ofConfig`). The plumbing
`TreeCurve.plumb C hC s t` of a stable tree is the point with the cross ratios
`TreeCurve.plumbCrossRatios C s t`, so near `(0, 0)` its cross ratios are quotients of polynomials
in `(s, t)` that do not vanish together (`TreeCurve.crossRatios_plumb`), and at `(0, 0)` it is
`C.toModuli hC` (`TreeCurve.plumb_zero`). More generally, at gluing parameters `0` and any `s`
along the stratum, the vectors of the marks span the projections in the deformation along the
stratum, so the cross ratios of the plumbing are those of `TreeCurve.stratumDeform C s hs`
(`TreeCurve.plumbCrossRatios_eq_crossRatios_stratumDeform`) and the plumbing is the point of that
stable tree (`TreeCurve.plumb_eq_toModuli_stratumDeform`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioNum`,
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatioDen`: the numerator and the denominator of
  the cross ratio of four marks, for any branch matrices.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbCrossRatios`: the cross ratios of the plumbing,
  quotients of the polynomials `SymplecticGeometry.StableCurve.TreeCurve.plumbNum` and
  `SymplecticGeometry.StableCurve.TreeCurve.plumbDen`.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli`: the point of the space of stable curves of
  a stable tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.plumb`: the plumbing of a stable tree of spheres.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_plumbCrossRatios_mem_moduliSet`: near
  `(0, 0)` the cross ratios of the plumbing lie in the space of stable curves.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_mem_moduliSet`: the cross ratios of a
  stable tree of spheres lie in the space of stable curves.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_eq_of_iso`: isomorphic stable trees give the
  same point.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_plumb`: near `(0, 0)` the cross ratios of
  the plumbing are quotients of polynomials in the parameters.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousAt_plumb`: the plumbing is
  continuous near `(0, 0)`.
* `SymplecticGeometry.StableCurve.TreeCurve.plumb_zero`: the plumbing of a stable tree at
  parameters `(0, 0)` is its point.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbCrossRatios_eq_crossRatios_stratumDeform`,
  `SymplecticGeometry.StableCurve.TreeCurve.plumb_eq_toModuli_stratumDeform`: at gluing
  parameters `0` the plumbing is the point of the deformation along the stratum.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped MatrixGroups

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

/-! ### Cross ratios of the vectors of the marks -/

section CrossRatio

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **The numerator of the cross ratio of four marks on a component**, for any branch matrices
`M` and homogeneous coordinates `m` of the marks: `[v₂, v₁] [v₀, v₃]` for the vectors `v k` of
the marks of `q k` on `w`, writing `[u, u']` for the determinant of the matrix with rows `u`
and `u'`. -/
def crossRatioNum (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (m : L → Fin 2 → R)
    (w : C.V) (q : Fin 4 ↪ L) : R :=
  (of ![C.markVector M m w (q 2), C.markVector M m w (q 1)]).det *
    (of ![C.markVector M m w (q 0), C.markVector M m w (q 3)]).det

/-- The definition of the numerator of the cross ratio of four marks. -/
theorem crossRatioNum_def (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (w : C.V) (q : Fin 4 ↪ L) :
    C.crossRatioNum M m w q = (of ![C.markVector M m w (q 2), C.markVector M m w (q 1)]).det *
      (of ![C.markVector M m w (q 0), C.markVector M m w (q 3)]).det :=
  (rfl)

/-- **The denominator of the cross ratio of four marks on a component**, for any branch matrices
`M` and homogeneous coordinates `m` of the marks: `[v₀, v₁] [v₂, v₃]` for the vectors `v k` of
the marks of `q k` on `w`. -/
def crossRatioDen (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (m : L → Fin 2 → R)
    (w : C.V) (q : Fin 4 ↪ L) : R :=
  (of ![C.markVector M m w (q 0), C.markVector M m w (q 1)]).det *
    (of ![C.markVector M m w (q 2), C.markVector M m w (q 3)]).det

/-- The definition of the denominator of the cross ratio of four marks. -/
theorem crossRatioDen_def (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (w : C.V) (q : Fin 4 ↪ L) :
    C.crossRatioDen M m w q = (of ![C.markVector M m w (q 0), C.markVector M m w (q 1)]).det *
      (of ![C.markVector M m w (q 2), C.markVector M m w (q 3)]).det :=
  (rfl)

/-- A ring homomorphism carries the determinant of the vectors of two marks to that for the
images of the branch matrices and of the homogeneous coordinates of the marks. -/
theorem map_det_markVector (φ : R →+* S) (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (w : C.V) (i j : L) :
    φ (of ![C.markVector M m w i, C.markVector M m w j]).det =
      (of ![C.markVector (fun e ↦ φ.mapMatrix (M e)) (fun k ↦ φ ∘ m k) w i,
        C.markVector (fun e ↦ φ.mapMatrix (M e)) (fun k ↦ φ ∘ m k) w j]).det := by
  rw [← map_markVector, ← map_markVector]
  simp [det_fin_two]

/-- A ring homomorphism carries the numerator of the cross ratio of four marks to the numerator
for the images of the branch matrices and of the homogeneous coordinates of the marks. -/
theorem map_crossRatioNum (φ : R →+* S) (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (w : C.V) (q : Fin 4 ↪ L) :
    φ (C.crossRatioNum M m w q) =
      C.crossRatioNum (fun e ↦ φ.mapMatrix (M e)) (fun k ↦ φ ∘ m k) w q := by
  rw [crossRatioNum_def, crossRatioNum_def, map_mul, map_det_markVector, map_det_markVector]

/-- A ring homomorphism carries the denominator of the cross ratio of four marks to the
denominator for the images of the branch matrices and of the homogeneous coordinates of the
marks. -/
theorem map_crossRatioDen (φ : R →+* S) (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (w : C.V) (q : Fin 4 ↪ L) :
    φ (C.crossRatioDen M m w q) =
      C.crossRatioDen (fun e ↦ φ.mapMatrix (M e)) (fun k ↦ φ ∘ m k) w q := by
  rw [crossRatioDen_def, crossRatioDen_def, map_mul, map_det_markVector, map_det_markVector]

end CrossRatio

/-! ### The plumbing -/

section Plumb

variable [Fintype L]

open MvPolynomial Matrix

/-- **The component on which the cross ratio of a quadruple is computed**: a component onto
which the projections of the marks of `q 0`, `q 1`, `q 2` are pairwise distinct. -/
def plumbComponent (q : Fin 4 ↪ L) : C.V :=
  (C.exists_pairwise_ne_pointToward q).choose

omit [Fintype L] in
/-- The projections of the marks of `q 0`, `q 1`, `q 2` onto `plumbComponent C q` are pairwise
distinct. -/
theorem pairwise_ne_pointToward_plumbComponent (q : Fin 4 ↪ L) :
    C.pointToward (C.plumbComponent q) (q 0) ≠ C.pointToward (C.plumbComponent q) (q 1) ∧
      C.pointToward (C.plumbComponent q) (q 0) ≠ C.pointToward (C.plumbComponent q) (q 2) ∧
      C.pointToward (C.plumbComponent q) (q 1) ≠ C.pointToward (C.plumbComponent q) (q 2) :=
  (C.exists_pairwise_ne_pointToward q).choose_spec

omit [Fintype L] in
/-- Where the cross ratio of the tree at a quadruple `q` is finite, the projections of the marks
of `q 0` and `q 1`, and those of `q 2` and `q 3`, onto `plumbComponent C q` are distinct. -/
theorem pointToward_plumbComponent_ne_of_crossRatios_ne {q : Fin 4 ↪ L}
    (hq : C.crossRatios q ≠ ∞) :
    C.pointToward (C.plumbComponent q) (q 0) ≠ C.pointToward (C.plumbComponent q) (q 1) ∧
      C.pointToward (C.plumbComponent q) (q 2) ≠ C.pointToward (C.plumbComponent q) (q 3) := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
  refine ⟨h01, fun h ↦ hq ?_⟩
  rw [crossRatios_eq_crossRatio h01 h02 h12, OnePoint.crossRatio_eq_infty_iff, h]
  exact Or.inr rfl

/-- The vector of the mark of `q k` on `plumbComponent C q`, over the polynomial ring whose
variables are the parameters `(s, t)`. -/
def plumbVector (q : Fin 4 ↪ L) (k : Fin 4) :
    Fin 2 → MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  C.markVector (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)))
    (fun j ↦ ![C.stratumCoordPoly (.inr j), 1]) (C.plumbComponent q) (q k)

/-- The definition of the polynomial vectors of a quadruple. -/
theorem plumbVector_def (q : Fin 4 ↪ L) (k : Fin 4) :
    C.plumbVector q k =
      C.markVector (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)))
        (fun j ↦ ![C.stratumCoordPoly (.inr j), 1]) (C.plumbComponent q) (q k) :=
  (rfl)

/-- The numerator `[v₂, v₁] [v₀, v₃]` of the cross ratio of the quadruple `q` in the plumbing,
for the polynomial vectors `v k` of its marks, writing `[u, w]` for the determinant of the matrix
with rows `u` and `w`: the numerator `TreeCurve.crossRatioNum` for the plumbing matrices over
the polynomial ring of the parameters, on `plumbComponent C q`. -/
def plumbNum (q : Fin 4 ↪ L) : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  C.crossRatioNum (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)))
    (fun j ↦ ![C.stratumCoordPoly (.inr j), 1]) (C.plumbComponent q) q

/-- The definition of the numerator. -/
theorem plumbNum_def (q : Fin 4 ↪ L) :
    C.plumbNum q = (of ![C.plumbVector q 2, C.plumbVector q 1]).det *
      (of ![C.plumbVector q 0, C.plumbVector q 3]).det :=
  C.crossRatioNum_def _ _ _ q

/-- The denominator `[v₀, v₁] [v₂, v₃]` of the cross ratio of the quadruple `q` in the plumbing,
for the polynomial vectors `v k` of its marks: the denominator `TreeCurve.crossRatioDen` for the
plumbing matrices over the polynomial ring of the parameters, on `plumbComponent C q`. -/
def plumbDen (q : Fin 4 ↪ L) : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  C.crossRatioDen (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)))
    (fun j ↦ ![C.stratumCoordPoly (.inr j), 1]) (C.plumbComponent q) q

/-- The definition of the denominator. -/
theorem plumbDen_def (q : Fin 4 ↪ L) :
    C.plumbDen q = (of ![C.plumbVector q 0, C.plumbVector q 1]).det *
      (of ![C.plumbVector q 2, C.plumbVector q 3]).det :=
  C.crossRatioDen_def _ _ _ q

/-- Evaluated at `(s, t)`, a determinant of two polynomial vectors of a quadruple is the
determinant of the vectors of the marks for the positions `stratumCoord C p + s p`. -/
theorem eval_det_plumbVector (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L)
    (k l : Fin 4) :
    eval (Sum.elim s t) (of ![C.plumbVector q k, C.plumbVector q l]).det =
      (of ![C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t)
          (fun j ↦ ![C.stratumCoord (.inr j) + s (.inr j), 1]) (C.plumbComponent q) (q k),
        C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t)
          (fun j ↦ ![C.stratumCoord (.inr j) + s (.inr j), 1]) (C.plumbComponent q)
          (q l)]).det := by
  simp [det_fin_two, plumbVector_def, markVector_eq_eval_comp]

/-- **The cross ratios of the plumbing.** At the parameters `(s, t)`, the value at the quadruple
`q` is the quotient `projDiv` in `OnePoint ℂ` of the numerator `TreeCurve.plumbNum C q` by the
denominator `TreeCurve.plumbDen C q`, evaluated at `(s, t)`: `∞` where the denominator
vanishes. -/
def plumbCrossRatios (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L) :
    OnePoint ℂ :=
  projDiv ↑(eval (Sum.elim s t) (C.plumbNum q)) ↑(eval (Sum.elim s t) (C.plumbDen q))

/-- The definition of the cross ratios of the plumbing. -/
theorem plumbCrossRatios_def (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L) :
    C.plumbCrossRatios s t q =
      projDiv ↑(eval (Sum.elim s t) (C.plumbNum q)) ↑(eval (Sum.elim s t) (C.plumbDen q)) :=
  (rfl)

/-- **At gluing parameters `0` the cross ratios of the plumbing are those of the deformation
along the stratum**: for a parameter `s` along the stratum, the vectors of the marks on a
component span their projections onto it in the deformation, in the coordinate of the
component. -/
theorem plumbCrossRatios_eq_crossRatios_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) : C.plumbCrossRatios s 0 = (C.stratumDeform s hs).crossRatios := by
  ext q
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
  set w := C.plumbComponent q
  have hs' := C.mem_stratumParams_iff.1 hs
  set x : C.Flag × Bool ⊕ L → ℂ := fun p ↦ C.stratumCoord p + s p
  choose r hr c _ hm using fun k ↦ C.exists_markVector_zero_eq_smul x hs' w (q k)
  have hfst (k : Fin 4) : (C.marking.specialPoint (r k)).1 = w := congrArg Sigma.fst (hr k)
  -- In the coordinate of `w`, the projection of the mark of `q k` in the deformation is at
  -- `x (r k)`.
  have hpt (k : Fin 4) :
      C.stratumChart w • (C.stratumDeform s hs).pointToward w (q k) = (x (r k) : OnePoint ℂ) := by
    rw [pointToward_stratumDeform s hs (hr k), ← hfst k, stratumChart_smul_stratumPoint]
  have hv (k : Fin 4) :
      C.markVector (C.plumbingMatrix x 0) (fun j ↦ ![x (.inr j), 1]) w (q k) ≠ 0 :=
    C.markVector_zero_ne_zero x hs' w (q k)
  have hmk (k : Fin 4) : equivProjectivization ℂ (x (r k) : OnePoint ℂ) =
      Projectivization.mk ℂ
        (C.markVector (C.plumbingMatrix x 0) (fun j ↦ ![x (.inr j), 1]) w (q k)) (hv k) := by
    rw [equivProjectivization_apply_coe, eq_comm, Projectivization.mk_eq_mk_iff']
    exact ⟨c k, (hm k).symm⟩
  have hne {k l : Fin 4} (h : C.pointToward w (q k) ≠ C.pointToward w (q l)) :
      (x (r k) : OnePoint ℂ) ≠ x (r l) := fun he ↦ h <| by
    have hrl := hs' _ _ ((hfst k).trans (hfst l).symm) (OnePoint.coe_injective he)
    exact (congrArg Sigma.snd (hr k)).symm.trans
      (congrArg Sigma.snd ((congrArg _ hrl).trans (hr l)))
  have hA := crossRatio_eq_det (p := fun k ↦ (x (r k) : OnePoint ℂ)) hv hmk (hne h01) (hne h02)
    (hne h12)
  have hD (k l : Fin 4) (h : C.pointToward w (q k) ≠ C.pointToward w (q l)) :
      (C.stratumDeform s hs).pointToward w (q k) ≠ (C.stratumDeform s hs).pointToward w (q l) :=
    fun he ↦ hne h (by rw [← hpt, ← hpt, he])
  rw [crossRatios_eq_crossRatio (hD 0 1 h01) (hD 0 2 h02) (hD 1 2 h12),
    ← crossRatio_psl_smul (C.stratumChart w), hpt, hpt, hpt, hpt, hA, plumbCrossRatios_def,
    plumbNum_def, plumbDen_def, map_mul, map_mul]
  simp only [eval_det_plumbVector]
  -- The two sides differ only by the local abbreviations `w` and `x`.
  rfl

/-- **At `(0, 0)` the cross ratios of the plumbing are those of the tree**: there the vectors of
the marks on a component span their projections onto it, in the coordinate of the component. -/
theorem plumbCrossRatios_zero : C.plumbCrossRatios 0 0 = C.crossRatios := by
  simpa only [stratumDeform_zero] using
    C.plumbCrossRatios_eq_crossRatios_stratumDeform 0 C.zero_mem_stratumParams

/-- **The denominator of a finite cross ratio does not vanish near `(0, 0)`.** If the cross ratio
of the tree at the quadruple `q` is finite, the denominator `TreeCurve.plumbDen C q` of the
plumbing cross ratio does not vanish at `(0, 0)`, where the plumbing cross ratio is that of the
tree, so it does not vanish near `(0, 0)`. -/
theorem eventually_eval_plumbDen_ne_zero {q : Fin 4 ↪ L} (hq : C.crossRatios q ≠ ∞) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      eval (Sum.elim st.1 st.2) (C.plumbDen q) ≠ 0 := by
  have hc : Continuous fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      eval (Sum.elim st.1 st.2) (C.plumbDen q) :=
    (MvPolynomial.continuous_eval _).comp Homeomorph.sumArrowHomeomorphProdArrow.symm.continuous
  refine hc.continuousAt.eventually_ne fun h0 ↦ hq ?_
  rw [Prod.fst_zero, Prod.snd_zero] at h0
  rw [← congrFun C.plumbCrossRatios_zero q, plumbCrossRatios_def, h0, coe_projDiv_coe_zero]

/-- The vectors of the marks at the parameters `st`. -/
private abbrev mv (st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)) (v : C.V) (i : L) :
    Fin 2 → ℂ :=
  C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + st.1 p) st.2)
    (fun j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) v i

private theorem continuous_det_mv (v : C.V) (i j : L) :
    Continuous fun st ↦ (of ![C.mv st v i, C.mv st v j]).det := by
  have h (k : L) (a : Fin 2) : Continuous fun st ↦ C.mv st v k a :=
    (continuous_apply a).comp (C.continuous_markVector v k)
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
  exact ((h i 0).mul (h j 1)).sub ((h i 1).mul (h j 0))

private theorem mv_zero (v : C.V) (i : L) :
    C.mv 0 v i =
      C.markVector (C.plumbingMatrix C.stratumCoord 0)
        (fun j ↦ ![C.stratumCoord (.inr j), 1]) v i := by
  simp only [mv, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero]

/-- Near `(0, 0)`, the vectors of the marks of `i` and `j` on `v` are independent where the
projections of the two marks onto `v` are distinct. -/
private theorem eventually_det_mv_ne_zero {v : C.V} {i j : L}
    (h : C.pointToward v i ≠ C.pointToward v j) :
    ∀ᶠ st in 𝓝 0, (of ![C.mv st v i, C.mv st v j]).det ≠ 0 := by
  refine (C.continuous_det_mv v i j).continuousAt.eventually_ne ?_
  rw [mv_zero, mv_zero]
  exact C.det_markVector_stratumCoord_zero_ne_zero h

/-- The conditions on the parameters under which the plumbing is computed. -/
private def Good (st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)) : Prop :=
  st.1 ∈ C.stratumParams ∧ (∀ v i, C.mv st v i ≠ 0) ∧
    (∀ q : Fin 4 ↪ L, (of ![C.mv st (C.plumbComponent q) (q 0),
        C.mv st (C.plumbComponent q) (q 1)]).det ≠ 0 ∧
      (of ![C.mv st (C.plumbComponent q) (q 0), C.mv st (C.plumbComponent q) (q 2)]).det ≠ 0 ∧
      (of ![C.mv st (C.plumbComponent q) (q 1), C.mv st (C.plumbComponent q) (q 2)]).det ≠ 0) ∧
    ∀ i j, i ≠ j → (of ![C.mv st (C.marking.point i).1 i, C.mv st (C.marking.point i).1 j]).det ≠ 0

private theorem eventually_good : ∀ᶠ st in 𝓝 0, C.Good st := by
  have h1 : ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0, st.1 ∈ C.stratumParams :=
    continuous_fst.tendsto (0 : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ))
      (by simpa using C.stratumParams_mem_nhds)
  refine h1.and
    ((eventually_all.2 fun v ↦ eventually_all.2 fun i ↦ C.eventually_markVector_ne_zero v i).and
    ((eventually_all.2 fun q ↦ ?_).and (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_)))
  · obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
    exact (C.eventually_det_mv_ne_zero h01).and
      ((C.eventually_det_mv_ne_zero h02).and (C.eventually_det_mv_ne_zero h12))
  · by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    have hne := pointToward_ne_of_isBetween hij
      (SerreGraph.isBetween_left (C.isTree.nonempty_path (C.marking.point i).1
        (C.marking.point j).1))
    exact (C.eventually_det_mv_ne_zero hne).mono fun _ h _ ↦ h

/-- On good parameters, the points of the marks of `q 0`, `q 1`, `q 2` on `plumbComponent C q`
are pairwise distinct. -/
private theorem ofHomogeneous_mv_ne {st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)}
    (h : C.Good st) (q : Fin 4 ↪ L) :
    ofHomogeneous (C.mv st (C.plumbComponent q) (q 0)) ≠
        ofHomogeneous (C.mv st (C.plumbComponent q) (q 1)) ∧
      ofHomogeneous (C.mv st (C.plumbComponent q) (q 0)) ≠
        ofHomogeneous (C.mv st (C.plumbComponent q) (q 2)) ∧
      ofHomogeneous (C.mv st (C.plumbComponent q) (q 1)) ≠
        ofHomogeneous (C.mv st (C.plumbComponent q) (q 2)) := by
  obtain ⟨-, hv, hq, -⟩ := h
  obtain ⟨h01, h02, h12⟩ := hq q
  exact ⟨(ofHomogeneous_eq_ofHomogeneous_iff (hv _ _) (hv _ _)).not.2 h01,
    (ofHomogeneous_eq_ofHomogeneous_iff (hv _ _) (hv _ _)).not.2 h02,
    (ofHomogeneous_eq_ofHomogeneous_iff (hv _ _) (hv _ _)).not.2 h12⟩

/-- On good parameters the plumbing cross ratio is the cross ratio of the points of the marks on
`plumbComponent`. -/
private theorem plumbCrossRatios_eq_crossRatio {st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)}
    (h : C.Good st) (q : Fin 4 ↪ L) :
    C.plumbCrossRatios st.1 st.2 q =
      crossRatio (ofHomogeneous (C.mv st (C.plumbComponent q) (q 0)))
        (ofHomogeneous (C.mv st (C.plumbComponent q) (q 1)))
        (ofHomogeneous (C.mv st (C.plumbComponent q) (q 2)))
        (ofHomogeneous (C.mv st (C.plumbComponent q) (q 3))) := by
  obtain ⟨h01, h02, h12⟩ := C.ofHomogeneous_mv_ne h q
  rw [crossRatio_eq_det (p := fun k ↦ ofHomogeneous (C.mv st (C.plumbComponent q) (q k))) _
    (fun k ↦ equivProjectivization_ofHomogeneous (h.2.1 _ (q k))) h01 h02 h12,
    plumbCrossRatios_def, plumbNum_def, plumbDen_def, map_mul, map_mul]
  simp only [eval_det_plumbVector]

/-- Near good parameters, the plumbing cross ratios are continuous. -/
private theorem continuousAt_plumbCrossRatios {st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)}
    (h : ∀ᶠ st' in 𝓝 st, C.Good st') (q : Fin 4 ↪ L) :
    ContinuousAt (fun st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      C.plumbCrossRatios st'.1 st'.2 q) st := by
  have hst := h.self_of_nhds
  obtain ⟨h01, h02, h12⟩ := C.ofHomogeneous_mv_ne hst q
  set w := C.plumbComponent q
  have hpt (k : Fin 4) : ContinuousAt (fun st' ↦ ofHomogeneous (C.mv st' w (q k))) st :=
    ContinuousAt.comp (f := fun st' ↦ C.mv st' w (q k))
      (continuousAt_ofHomogeneous (hst.2.1 w (q k)))
      (C.continuous_markVector w (q k)).continuousAt
  have hc := (hpt 0).crossRatio (hpt 1) (hpt 2) (hpt 3) h01 h02 h12
  refine hc.congr ?_
  filter_upwards [h] with st' h'
  exact (C.plumbCrossRatios_eq_crossRatio h' q).symm

/-- Where the parameters are good and no gluing parameter vanishes, the plumbing cross ratios
are the cross ratios of a configuration. -/
private theorem plumbCrossRatios_mem_range {st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)}
    (h : C.Good st) (ht : ∀ f, st.2 f ≠ 0) :
    C.plumbCrossRatios st.1 st.2 ∈ range (StableCurve.crossRatios (L := L)) := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty C.V)
  obtain ⟨-, hv, -, hij⟩ := id h
  -- The vectors of a mark on two components correspond under the transition matrix.
  have hT (v w : C.V) (i : L) := C.exists_markVector_eq_smul_mulVec ht
    (C.plumbingMatrix_mul_plumbingMatrix_rev (fun p ↦ C.stratumCoord p + st.1 p) st.2)
    (fun j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) v w i
  have hdetT (v w : C.V) := C.det_transitionMatrix_plumbingMatrix_ne_zero
    (x := fun p ↦ C.stratumCoord p + st.1 p) ht v w
  have hinj : Function.Injective fun i ↦ ofHomogeneous (C.mv st w₀ i) := by
    intro i j hpij
    by_contra hne
    refine absurd ((ofHomogeneous_eq_ofHomogeneous_iff (hv w₀ i) (hv w₀ j)).1 hpij) ?_
    obtain ⟨a, ha, hai⟩ := hT w₀ (C.marking.point i).1 i
    obtain ⟨b, hb, hbj⟩ := hT w₀ (C.marking.point i).1 j
    simp only [mv]
    rw [hai, hbj, Matrix.det_of_smul_smul, Matrix.det_of_mulVec_mulVec, ← mul_assoc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (hdetT _ _)) (hij i j hne)
  refine ⟨⟨_, hinj⟩, funext fun q ↦ ?_⟩
  rw [StableCurve.crossRatios_apply, C.plumbCrossRatios_eq_crossRatio h q]
  -- The points of the marks on `plumbComponent q` are the images of those on `w₀` under the
  -- transition matrix.
  set w := C.plumbComponent q
  obtain ⟨g, hgT⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (hdetT w w₀).isUnit
  have hg (i : L) : ofHomogeneous (C.mv st w i) = g • ofHomogeneous (C.mv st w₀ i) := by
    obtain ⟨c, hc, hci⟩ := hT w w₀ i
    rw [← ofHomogeneous_gl_smul g (hv w₀ i), Units.smul_def, hgT, Matrix.smul_eq_mulVec,
      show C.mv st w i = _ from hci, ofHomogeneous_smul_of_ne_zero hc]
  simp only [hg, crossRatio_gl_smul, Function.Embedding.coeFn_mk]

/-- **The plumbing cross ratios lie in the space of stable curves** near `(0, 0)`, for a stable
tree: they are limits of the cross ratios of configurations. -/
theorem eventually_plumbCrossRatios_mem_moduliSet (hC : C.IsStable) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      C.plumbCrossRatios st.1 st.2 ∈ moduliSet L := by
  filter_upwards [C.eventually_good.eventually_nhds] with st hst
  rw [moduliSet_def, mem_ofPred_eq]
  refine ⟨C.three_le_card_of_isStable hC, ?_⟩
  -- Approximate by parameters with no gluing parameter zero.
  have hD : Dense {st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) | ∀ f, st'.2 f ≠ 0} := by
    have h := (dense_univ (X := C.Flag × Bool ⊕ L → ℂ)).prod
      (dense_pi (ι := C.Flag) univ fun _ _ ↦ dense_compl_singleton (0 : ℂ))
    convert h using 1
    ext st'
    simp
  have : (𝓝[{st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) | ∀ f, st'.2 f ≠ 0}] st).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hD st)
  have hlim : Tendsto (fun st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      C.plumbCrossRatios st'.1 st'.2) (𝓝 st) (𝓝 (C.plumbCrossRatios st.1 st.2)) :=
    tendsto_pi_nhds.2 fun q ↦ (C.continuousAt_plumbCrossRatios hst q).tendsto
  refine mem_closure_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s :=
    {st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) | ∀ f, st'.2 f ≠ 0}))) ?_
  filter_upwards [nhdsWithin_le_nhds hst, self_mem_nhdsWithin] with st' hg hD'
  exact C.plumbCrossRatios_mem_range hg hD'

/-- **The cross ratios of a stable tree of spheres lie in the space of stable curves**: they are
the plumbing cross ratios at `(0, 0)`. -/
theorem crossRatios_mem_moduliSet (hC : C.IsStable) : C.crossRatios ∈ moduliSet L := by
  have h := (C.eventually_plumbCrossRatios_mem_moduliSet hC).self_of_nhds
  rwa [Prod.fst_zero, Prod.snd_zero, plumbCrossRatios_zero] at h

/-- **The point of the space of stable curves of a stable tree of spheres**: its cross
ratios. -/
def toModuli (hC : C.IsStable) : Moduli L :=
  ⟨C.crossRatios, C.crossRatios_mem_moduliSet hC⟩

/-- The coordinates of the point of a stable tree of spheres are its cross ratios. -/
@[simp]
theorem coe_toModuli (hC : C.IsStable) :
    (C.toModuli hC : (Fin 4 ↪ L) → OnePoint ℂ) = C.crossRatios :=
  (rfl)

/-- Isomorphic stable trees of spheres give the same point of the space of stable curves. -/
theorem toModuli_eq_of_iso {C' : TreeCurve L} (e : C.Iso C') (hC : C.IsStable)
    (hC' : C'.IsStable) : C.toModuli hC = C'.toModuli hC' :=
  Subtype.ext (crossRatios_eq_of_iso e)

/-- The point of the space of stable curves of the curve of a configuration is the cross-ratio
vector of the configuration. -/
@[simp]
theorem toModuli_ofConfig (p : L ↪ OnePoint ℂ) (hC : (ofConfig p).IsStable) :
    (ofConfig p).toModuli hC =
      ⟨StableCurve.crossRatios p,
        StableCurve.crossRatios_mem_moduliSet ((isStable_ofConfig_iff p).1 hC) p⟩ :=
  Subtype.ext (crossRatios_ofConfig p)

open scoped Classical in
/-- **The plumbing of a stable tree of spheres** with stratum parameters `s` and gluing
parameters `t`, one for each node: the point of the space of stable curves whose cross ratios
are `TreeCurve.plumbCrossRatios C s t`, for `(s, t)` near `0`
(`TreeCurve.eventually_coe_plumb`), and the point `C.toModuli hC` of the tree where
`TreeCurve.plumbCrossRatios C s t` is not in `moduliSet L`. -/
def plumb (hC : C.IsStable) (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) : Moduli L :=
  if h : C.plumbCrossRatios s t ∈ moduliSet L then ⟨_, h⟩
  else C.toModuli hC

open scoped Classical in
/-- The definition of the plumbing of a stable tree of spheres. -/
theorem plumb_def (hC : C.IsStable) (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) :
    C.plumb hC s t =
      if h : C.plumbCrossRatios s t ∈ moduliSet L then ⟨_, h⟩
      else C.toModuli hC :=
  (rfl)

/-- Near `(0, 0)` the cross ratios of the plumbing are `TreeCurve.plumbCrossRatios`. -/
theorem eventually_coe_plumb (hC : C.IsStable) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      (C.plumb hC st.1 st.2 : (Fin 4 ↪ L) → OnePoint ℂ) = C.plumbCrossRatios st.1 st.2 := by
  filter_upwards [C.eventually_plumbCrossRatios_mem_moduliSet hC] with st h
  simp [plumb_def, h]

/-- **At gluing parameters `0` the plumbing of a stable tree is the point of its deformation
along the stratum**, for every parameter `s` along the stratum. -/
theorem plumb_eq_toModuli_stratumDeform (hC : C.IsStable) (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) :
    C.plumb hC s 0 = (C.stratumDeform s hs).toModuli ((isStable_stratumDeform_iff s hs).2 hC) := by
  have h : C.plumbCrossRatios s 0 ∈ moduliSet L := by
    rw [C.plumbCrossRatios_eq_crossRatios_stratumDeform s hs]
    exact crossRatios_mem_moduliSet _ ((isStable_stratumDeform_iff s hs).2 hC)
  refine Subtype.ext ?_
  rw [plumb_def, dite_eq_left h, coe_toModuli]
  exact C.plumbCrossRatios_eq_crossRatios_stratumDeform s hs
/-- **The plumbing is continuous near `(0, 0)`**: on a neighbourhood of `0`, its cross ratios
are the quotients `TreeCurve.plumbCrossRatios` of polynomials in the parameters, which are
continuous there. -/
theorem eventually_continuousAt_plumb (hC : C.IsStable) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      ContinuousAt (fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦ C.plumb hC st.1 st.2)
        st := by
  filter_upwards [C.eventually_good.eventually_nhds, (C.eventually_coe_plumb hC).eventually_nhds]
    with st hg hcoe
  refine IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_pi.2 fun q ↦ ?_)
  refine (C.continuousAt_plumbCrossRatios hg q).congr ?_
  filter_upwards [hcoe] with st' h
  exact (congrFun h q).symm

/-- **At `(0, 0)` the plumbing of a stable tree is its point** of the space of stable curves. -/
theorem plumb_zero (hC : C.IsStable) : C.plumb hC 0 0 = C.toModuli hC := by
  rw [C.plumb_eq_toModuli_stratumDeform hC 0 C.zero_mem_stratumParams]
  congr 1
  simp [stratumDeform_zero]

/-- **The cross ratios of the plumbing are rational in the parameters.** For each quadruple `q`
of labels there are polynomials `P` and `Q` in the parameters `(s, t)` such that, on a
neighbourhood of `0`, they do not vanish together and the cross ratio of `plumb C hC s t` at `q`
is their quotient `projDiv` in `OnePoint ℂ`, which is `∞` where `Q` vanishes; at `(0, 0)` this
quotient is `C.crossRatios q`. -/
theorem crossRatios_plumb (hC : C.IsStable) (q : Fin 4 ↪ L) :
    ∃ P Q : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ,
      (∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
        (eval (Sum.elim st.1 st.2) P ≠ 0 ∨ eval (Sum.elim st.1 st.2) Q ≠ 0) ∧
        (C.plumb hC st.1 st.2 : (Fin 4 ↪ L) → OnePoint ℂ) q =
          projDiv ↑(eval (Sum.elim st.1 st.2) P) ↑(eval (Sum.elim st.1 st.2) Q)) ∧
      projDiv ↑(eval (Sum.elim 0 0) P) ↑(eval (Sum.elim 0 0) Q) = C.crossRatios q := by
  refine ⟨C.plumbNum q, C.plumbDen q, ?_, by
    rw [← plumbCrossRatios_def, plumbCrossRatios_zero]⟩
  filter_upwards [C.eventually_coe_plumb hC, C.eventually_good] with st hcoe hg
  refine ⟨?_, by rw [hcoe, plumbCrossRatios_def]⟩
  -- If both vanished, the fourth point would be both the third and the first.
  obtain ⟨-, h02, h12⟩ := C.ofHomogeneous_mv_ne hg q
  obtain ⟨-, hv, hq, -⟩ := hg
  obtain ⟨h01, -, -⟩ := hq q
  set w := C.plumbComponent q
  have heq {k l : Fin 4} (h : (of ![C.mv st w (q k), C.mv st w (q l)]).det = 0) :
      ofHomogeneous (C.mv st w (q k)) = ofHomogeneous (C.mv st w (q l)) :=
    (ofHomogeneous_eq_ofHomogeneous_iff (hv w (q k)) (hv w (q l))).2 h
  simp only [plumbNum_def, plumbDen_def, map_mul, eval_det_plumbVector]
  by_contra! h
  obtain ⟨hP, hQ⟩ := h
  have h23 := heq ((mul_eq_zero.1 hQ).resolve_left h01)
  have h21 : (of ![C.mv st w (q 2), C.mv st w (q 1)]).det ≠ 0 := fun h ↦ h12 (heq h).symm
  exact h02 ((heq ((mul_eq_zero.1 hP).resolve_left h21)).trans h23.symm)

end Plumb

end TreeCurve

end SymplecticGeometry.StableCurve

end
