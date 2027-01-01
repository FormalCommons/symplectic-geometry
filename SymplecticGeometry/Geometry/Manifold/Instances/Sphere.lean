/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Analysis.InnerProductSpace.Orientation
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import TauCeti.LinearAlgebra.Orientation.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.LinearAlgebra.Determinant.Cons
import SymplecticGeometry.LinearAlgebra.Orientation.LinearMapSign
import SymplecticGeometry.Analysis.Calculus.ContDiff.OfReal

/-!
# Maps into a unit sphere that are smooth within a set, on a set or at a point

Mathlib's `ContMDiff.codRestrict_sphere` says that a map into the unit sphere of a real inner
product space `E` is smooth when its composite with the inclusion `sphere 0 1 → E` is. This file
gives the version within a set at a point, `ContMDiffWithinAt.of_coe_sphere`, whose proof adapts
that of Mathlib's `ContMDiff.codRestrict_sphere` to a single chart, and from it the versions at a
point, `ContMDiffAt.of_coe_sphere`, and on a set, `ContMDiffOn.of_coe_sphere`. For `E = ℂ` they
apply to maps into `Circle`.

It also shows that the inclusion `sphere 0 1 → E` of the unit sphere of an `(n + 1)`-dimensional
space is a smooth embedding at every order (`isSmoothEmbedding_coe_sphere`): a topological
embedding, and an immersion by Tau Ceti's `ContMDiff.isImmersion_of_injective_mfderiv`, its
derivative being injective by Mathlib's `injective_mvfderiv_subtypeVal_sphere` and Tau Ceti's
`TauCeti.injective_mvfderiv_iff`.

Next, it shows that the direction `z ↦ z / ‖z‖ = exp (i arg z)` is a smooth map from `ℂ \ {0}`
to the circle
(`Circle.contMDiffOn_exp_arg`), by Tau Ceti's `Complex.contDiffOn_div_norm_pow`.

Last, it makes the inclusion `Circle → ℂˣ` a smooth group homomorphism
(`Circle.contMDiffToUnits`), and gives the polar decomposition of `ℂˣ` as a global
diffeomorphism `Circle.polarDiffeo : ℝ × Circle ≃ ℂˣ`, `(t, u) ↦ exp t * u`, whose inverse is
`z ↦ (log ‖z‖, exp (i arg z))` (`Circle.polarDiffeo_symm_apply`). Mathlib's `Complex.polarCoord`
is a partial homeomorphism of `ℂ` only.

Finally, for the unit sphere of an oriented real inner product space `E` of dimension `n + 2`,
it gives at each point `w` a chart `orientedStereographic o w` into `ℝⁿ⁺¹`, centred at `w`,
whose frame comes after the outward normal `w` in the orientation `o`. It is the stereographic
projection `stereographic` from the antipode `-w`, followed by the coordinates of an
orthonormal basis `orientedStereographicBasis o w` of the hyperplane `w^⊥` (Mathlib's
`Orientation.finOrthonormalBasis`) oriented by Tau Ceti's `Orientation.orthogonalSpanSingleton`.
Mathlib's chart `stereographic'` takes an arbitrary orthonormal basis of the hyperplane instead.
Its inverse, read in `E`, is defined and smooth on all of `ℝⁿ⁺¹`
(`contDiff_coe_comp_orientedStereographic_symm`), and its derivative `T` at the centre sends
the standard basis to that orthonormal basis
(`fderiv_coe_comp_orientedStereographic_symm_single`), so that `w, T e₀, …, T eₙ` is a positive
basis of `E` (`volumeForm_finCons_fderiv_coe_comp_orientedStereographic_symm_pos`); for
`E = ℝⁿ⁺²` with its standard orientation, the matrix with these columns has positive
determinant (`det_finCons_fderiv_coe_comp_orientedStereographic_symm_pos`). Hence, for a
continuous linear map `L : ℝⁿ⁺² → ℝⁿ⁺¹`, the determinant of `L ∘ T` has the sign of the matrix
`innerConsMatrix w L`, whose first row is `w` and whose further rows are those of `L`
(`sign_det_comp_fderiv_coe_comp_orientedStereographic_symm`), by a bordered determinant identity
(`det_innerConsMatrix_mul_det_finCons`) derived from Tau Ceti's
`TauCeti.det_cons_of_apply_eq_zero`. That matrix sends `u` to `(⟪w, u⟫, L u)`
(`innerConsMatrix_mulVec`), so its determinant is nonzero exactly when no nonzero `u` orthogonal
to `w` has `L u = 0` (`det_innerConsMatrix_ne_zero_iff`, by Mathlib's
`Matrix.exists_mulVec_eq_zero_iff`). Its sign is the sign `Orientation.linearMapSign` of that map,
for the standard orientation of the source and, on `ℝ × ℝⁿ`, the product of the standard
orientations of `ℝ` and `ℝⁿ` in this order (`sign_det_innerConsMatrix_eq_linearMapSign`, from
`Orientation.linearMapSign_orientation_eq_sign_det`).

In these coordinates, the radial map `(u, s) ↦ (1 - s) • ψ u` of the sphere times a depth `s`,
with `ψ` the inverse of the chart read in `E`, has at `(0, t)` the derivative
`(v, r) ↦ (1 - t) • T v - r • w` (`hasFDerivAt_one_sub_smul_coe_orientedStereographic_symm`).
For `c > 0`, the vectors `c • T e₀, …, c • T eₙ, -w` form a basis of sign `(-1) ^ n`
(`neg_one_pow_mul_volumeForm_snoc_smul_fderiv_coe_comp_orientedStereographic_symm_pos`): `w` moves
from the front to the end, which costs `(-1) ^ (n + 1)` by Mathlib's
`AlternatingMap.map_insertNth`, and is replaced by `-w`. For `E = ℝⁿ⁺²` and `t < 1`, read
through an identification `ℝⁿ⁺¹ × ℝ ≃ ℝⁿ⁺²` that puts the depth last, this derivative has
determinant of sign `(-1) ^ n`
(`neg_one_pow_mul_det_one_sub_smul_coe_orientedStereographic_symm_pos`).
-/

public section

open Set Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

variable {m : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map into the unit sphere of `E` is `C^m` within a set at a point if its composite with the
inclusion `sphere 0 1 → E` is `C^m` within that set at that point. -/
theorem ContMDiffWithinAt.of_coe_sphere {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {f : M → sphere (0 : E) 1} {s : Set M} {x : M}
    (hf : ContMDiffWithinAt I 𝓘(ℝ, E) m (fun y ↦ (f y : E)) s x) :
    ContMDiffWithinAt I (𝓡 n) m f s x := by
  rw [contMDiffWithinAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hf.continuousWithinAt, ?_⟩
  -- the chart at `f x` is the stereographic projection from `v = -f x`, followed by `U`
  set v : sphere (0 : E) 1 := -f x with hv
  let U : _ ≃ₗᵢ[ℝ] _ :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  have h : ContDiffAt ℝ ω (U ∘ stereoToFun (v : E)) (f x) := by
    refine ((U.contDiff.contDiffOn (s := univ)).comp_inter
      (contDiffOn_stereoToFun (v := (v : E)))).contDiffAt ?_
    rw [preimage_univ, inter_univ]
    refine ((continuous_const.inner continuous_id).isOpen_preimage _ isOpen_ne).mem_nhds ?_
    simp [hv, inner_neg_left]
    norm_num
  convert (h.contMDiffAt.of_le le_top).comp_contMDiffWithinAt x hf using 1
  ext y : 1
  rw [Function.comp_apply, extChartAt_coe, TauCeti.chartAt_sphere, ← hv, stereographic',
    OpenPartialHomeomorph.coe_trans, Function.comp_apply, Function.comp_apply,
    stereographic_apply]
  simp [U, hv, inner_neg_left, sub_eq_add_neg]

/-- A map into the unit sphere of `E` is `C^m` at a point if its composite with the inclusion
`sphere 0 1 → E` is `C^m` there. -/
theorem ContMDiffAt.of_coe_sphere {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {f : M → sphere (0 : E) 1} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, E) m (fun y ↦ (f y : E)) x) :
    ContMDiffAt I (𝓡 n) m f x :=
  contMDiffWithinAt_univ.1 (contMDiffWithinAt_univ.2 hf).of_coe_sphere

/-- A map into the unit sphere of `E` is `C^m` on a set if its composite with the inclusion
`sphere 0 1 → E` is `C^m` there. -/
theorem ContMDiffOn.of_coe_sphere {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {f : M → sphere (0 : E) 1} {s : Set M}
    (hf : ContMDiffOn I 𝓘(ℝ, E) m (fun x ↦ (f x : E)) s) :
    ContMDiffOn I (𝓡 n) m f s :=
  fun x hx ↦ (hf x hx).of_coe_sphere

/-- The inclusion `sphere 0 1 → E` of the unit sphere of an `(n + 1)`-dimensional real inner
product space is a `C^m` smooth embedding, for every `m`, analytic included. -/
theorem isSmoothEmbedding_coe_sphere {n : ℕ} [Fact (finrank ℝ E = n + 1)] :
    Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, E) m ((↑) : sphere (0 : E) 1 → E) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  refine Manifold.IsSmoothEmbedding.of_le (m := ω)
    ⟨(contMDiff_coe_sphere (n := n)).isImmersion_of_injective_mfderiv (by simp)
      fun v ↦ TauCeti.injective_mvfderiv_iff.mp (injective_mvfderiv_subtypeVal_sphere v),
      Topology.IsEmbedding.subtypeVal⟩ le_top

attribute [local instance] finrank_real_complex_fact'

/-- The direction `z / ‖z‖ = exp (i arg z)` is a smooth map from `ℂ \ {0}` to the circle. -/
theorem Circle.contMDiffOn_exp_arg {n : ℕ∞ω} :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) n (fun z : ℂ ↦ Circle.exp (Complex.arg z)) {0}ᶜ := by
  refine ContMDiffOn.of_coe_sphere (E := ℂ) (contMDiffOn_iff_contDiffOn.2 ?_)
  refine (Complex.contDiffOn_div_norm_pow 1).congr fun z hz ↦ ?_
  simp [Circle.coe_exp, Complex.exp_arg_mul_I (show z ≠ 0 from hz)]


noncomputable section

namespace Circle

open Complex

/-- The inclusion of the unit circle into `ℂˣ`, as a smooth group homomorphism. -/
def contMDiffToUnits : ContMDiffMonoidMorphism (𝓡 1) 𝓘(ℝ, ℂ) ∞ Circle ℂˣ where
  toMonoidHom := Circle.toUnits
  contMDiff_toFun :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val contMDiff_coe_sphere

@[simp]
theorem coe_contMDiffToUnits_apply (u : Circle) : ((contMDiffToUnits u : ℂˣ) : ℂ) = u :=
  (rfl)

/-- The inclusion of the unit circle into `ℂˣ` is injective. -/
theorem injective_contMDiffToUnits : Function.Injective contMDiffToUnits := fun u v h ↦
  Circle.ext <| by simpa using congrArg Units.val h

/-- The map `(t, u) ↦ exp t * u` from `ℝ × Circle` to `ℂˣ`. -/
private def polarFun (p : ℝ × Circle) : ℂˣ :=
  Units.mk0 (Complex.exp p.1 * p.2) (mul_ne_zero (Complex.exp_ne_zero _) p.2.coe_ne_zero)

/-- The map `z ↦ (log ‖z‖, exp (i arg z))` from `ℂˣ` to `ℝ × Circle`. -/
private def polarInv (z : ℂˣ) : ℝ × Circle :=
  (Real.log ‖(z : ℂ)‖, Circle.exp (arg z))

private theorem polarInv_polarFun (p : ℝ × Circle) : polarInv (polarFun p) = p := by
  refine Prod.ext ?_ ?_
  · simp [polarInv, polarFun, Complex.norm_exp]
  · rw [polarInv, polarFun, Units.val_mk0, ← ofReal_exp, arg_ofReal_mul (Real.exp_pos _),
      Circle.exp_arg]

private theorem polarFun_polarInv (z : ℂˣ) : polarFun (polarInv z) = z := by
  refine Units.ext ?_
  rw [polarFun, polarInv, Units.val_mk0, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 z.ne_zero),
    Circle.coe_exp, norm_mul_exp_arg_mul_I]

private theorem contMDiff_polarFun : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ polarFun := by
  refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
  have h : Units.val ∘ polarFun = (fun q : ℂ × ℂ ↦ q.1 * q.2) ∘
      fun p : ℝ × Circle ↦ (Complex.exp p.1, (p.2 : ℂ)) :=
    funext fun _ ↦ Units.val_mk0 _
  rw [h]
  refine (contMDiff_iff_contDiff.2 contDiff_mul).comp (ContMDiff.prodMk_space ?_
    (contMDiff_coe_sphere.comp contMDiff_snd))
  exact (ContDiff.contMDiff (Complex.contDiff_exp.comp contDiff_ofReal)).comp contMDiff_fst

private theorem contMDiff_polarInv : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ).prod (𝓡 1)) ∞ polarInv := by
  refine ContMDiff.prodMk (fun z ↦ ?_) (fun z ↦ ?_)
  · have hz : (z : ℂ) ≠ 0 := z.ne_zero
    refine ContMDiffAt.comp (g := fun w : ℂ ↦ Real.log ‖w‖) z
      (ContDiffAt.contMDiffAt ?_) Units.contMDiff_val.contMDiffAt
    exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp _ (contDiffAt_norm ℝ hz)
  · exact (Circle.contMDiffOn_exp_arg.contMDiffAt
      (isOpen_compl_singleton.mem_nhds z.ne_zero)).comp z Units.contMDiff_val.contMDiffAt

/-- The polar decomposition of `ℂˣ`: the diffeomorphism `ℝ × Circle ≃ ℂˣ`, `(t, u) ↦ exp t * u`.
-/
def polarDiffeo : (ℝ × Circle) ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓘(ℝ, ℂ)⟯ ℂˣ where
  toFun := polarFun
  invFun := polarInv
  left_inv := polarInv_polarFun
  right_inv := polarFun_polarInv
  contMDiff_toFun := contMDiff_polarFun
  contMDiff_invFun := contMDiff_polarInv

@[simp]
theorem coe_polarDiffeo_apply (t : ℝ) (u : Circle) :
    (polarDiffeo (t, u) : ℂ) = Complex.exp t * u :=
  -- `polarDiffeo` is `polarFun` by definition.
  Units.val_mk0 (mul_ne_zero (Complex.exp_ne_zero _) u.coe_ne_zero)

@[simp]
theorem polarDiffeo_symm_apply (z : ℂˣ) :
    polarDiffeo.symm z = (Real.log ‖(z : ℂ)‖, Circle.exp (arg z)) :=
  (rfl)

end Circle

namespace SymplecticGeometry

section OrientedStereographic

variable {n : ℕ} [Fact (finrank ℝ E = n + 1 + 1)]

/-- For a point `w` of the unit sphere of an oriented space `E` of dimension `n + 2`, an
orthonormal basis `b` of the hyperplane `(ℝ ∙ -w)ᗮ = w^⊥` such that `w, b₀, …, bₙ` is a positive
basis of `E` (`volumeForm_finCons_orientedStereographicBasis_pos`). -/
def orientedStereographicBasis (o : Orientation ℝ E (Fin (n + 1 + 1))) (w : sphere (0 : E) 1) :
    OrthonormalBasis (Fin (n + 1)) ℝ (ℝ ∙ ((-w : sphere (0 : E) 1) : E))ᗮ :=
  ((-o).orthogonalSpanSingleton (ne_zero_of_mem_unit_sphere (-w))).finOrthonormalBasis
    n.succ_pos (Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere (-w)))

/-- The basis `orientedStereographicBasis o w` of `(ℝ ∙ -w)ᗮ` is positive for the orientation
with `-w` as positive normal for the reversed orientation `-o`. -/
theorem orientation_orientedStereographicBasis (o : Orientation ℝ E (Fin (n + 1 + 1)))
    (w : sphere (0 : E) 1) :
    (orientedStereographicBasis o w).toBasis.orientation =
      (-o).orthogonalSpanSingleton (ne_zero_of_mem_unit_sphere (-w)) :=
  Orientation.finOrthonormalBasis_orientation _ _ _

/-- The outward normal `w` followed by `orientedStereographicBasis o w` is a positive basis of
`E` for the orientation `o`. -/
theorem volumeForm_finCons_orientedStereographicBasis_pos
    (o : Orientation ℝ E (Fin (n + 1 + 1))) (w : sphere (0 : E) 1) :
    0 < o.volumeForm (Fin.cons (w : E) fun k ↦ (orientedStereographicBasis o w k : E)) := by
  -- The basis is positive for the orientation of `(ℝ ∙ -w)ᗮ` with `-w` as positive normal for
  -- `-o`; both changes of sign cancel.
  have h := ((-o).orientation_eq_orthogonalSpanSingleton_iff (ne_zero_of_mem_unit_sphere (-w))
    (orientedStereographicBasis o w).toBasis).1 (orientation_orientedStereographicBasis o w)
  have hc : (Fin.cons ((-w : sphere (0 : E) 1) : E) fun k ↦
      ((orientedStereographicBasis o w).toBasis k : E)) =
      Function.update (Fin.cons (w : E) fun k ↦ (orientedStereographicBasis o w k : E) :
        Fin (n + 1 + 1) → E) 0 (-(w : E)) := by
    rw [Fin.update_cons_zero, OrthonormalBasis.coe_toBasis]
    exact congrArg (fun x : E ↦ (Fin.cons x _ : Fin (n + 1 + 1) → E)) (coe_neg_sphere w)
  rwa [hc, Orientation.volumeForm_neg_orientation, neg_apply, AlternatingMap.map_update_neg,
    Fin.update_cons_zero, neg_neg] at h

/-- **Oriented stereographic chart.** For a point `w` of the unit sphere of an oriented space `E`
of dimension `n + 2`, the stereographic projection from the antipode `-w`, followed by the
coordinates in the orthonormal basis `orientedStereographicBasis o w` of `w^⊥`. It sends `w` to
`0`, and the derivative of its inverse there carries the standard frame of `ℝⁿ⁺¹` to a frame that
comes after `w` in the orientation `o`
(`volumeForm_finCons_fderiv_coe_comp_orientedStereographic_symm_pos`). -/
def orientedStereographic (o : Orientation ℝ E (Fin (n + 1 + 1))) (w : sphere (0 : E) 1) :
    OpenPartialHomeomorph (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin (n + 1))) :=
  stereographic (norm_eq_of_mem_sphere (-w)) ≫ₕ
    (orientedStereographicBasis o w).repr.toHomeomorph.toOpenPartialHomeomorph

variable (o : Orientation ℝ E (Fin (n + 1 + 1))) (w : sphere (0 : E) 1)

/-- The oriented stereographic chart at `w` is stereographic projection from `-w` followed by
the coordinates in `orientedStereographicBasis o w`. -/
theorem orientedStereographic_def : orientedStereographic o w =
    stereographic (norm_eq_of_mem_sphere (-w)) ≫ₕ
      (orientedStereographicBasis o w).repr.toHomeomorph.toOpenPartialHomeomorph := (rfl)

@[simp]
theorem orientedStereographic_source : (orientedStereographic o w).source = {-w}ᶜ := by
  rw [orientedStereographic_def, OpenPartialHomeomorph.trans_source, stereographic_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]

@[simp]
theorem orientedStereographic_target : (orientedStereographic o w).target = univ := by
  rw [orientedStereographic_def, OpenPartialHomeomorph.trans_target, stereographic_target,
    Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]

theorem mem_orientedStereographic_source : w ∈ (orientedStereographic o w).source := by
  simpa using ne_neg_of_mem_unit_sphere ℝ w

@[simp]
theorem orientedStereographic_apply_self : orientedStereographic o w w = 0 := by
  rw [orientedStereographic_def, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    stereographic_neg_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    LinearIsometryEquiv.coe_toHomeomorph, map_zero]

/-- The inverse of the oriented stereographic chart at `w` sends the centre `0` back to `w`. -/
@[simp]
theorem orientedStereographic_symm_zero : (orientedStereographic o w).symm 0 = w := by
  rw [← orientedStereographic_apply_self o w,
    (orientedStereographic o w).left_inv (mem_orientedStereographic_source o w)]

/-- Read in `E`, the inverse of `orientedStereographic o w` is the inverse `stereoInvFunAux` of
stereographic projection from `-w`, precomposed with the linear isometry of `ℝⁿ⁺¹` onto `w^⊥`
given by `orientedStereographicBasis o w`. It is defined on all of `ℝⁿ⁺¹`. -/
theorem coe_comp_orientedStereographic_symm :
    ((↑) : sphere (0 : E) 1 → E) ∘ (orientedStereographic o w).symm =
      stereoInvFunAux ((-w : sphere (0 : E) 1) : E) ∘ (↑) ∘
        (orientedStereographicBasis o w).repr.symm := by
  funext y
  rw [orientedStereographic_def, OpenPartialHomeomorph.coe_trans_symm]
  exact TauCeti.coe_stereographic_symm_apply _ _

/-- Read in `E`, the inverse of `orientedStereographic o w` is smooth. -/
theorem contDiff_coe_comp_orientedStereographic_symm {k : ℕ∞ω} :
    ContDiff ℝ k (((↑) : sphere (0 : E) 1 → E) ∘ (orientedStereographic o w).symm) := by
  rw [coe_comp_orientedStereographic_symm]
  exact contDiff_stereoInvFunAux.comp ((ℝ ∙ ((-w : sphere (0 : E) 1) : E))ᗮ.subtypeL.contDiff.comp
    (orientedStereographicBasis o w).repr.symm.toContinuousLinearEquiv.contDiff)

/-- Read in `E`, the inverse of `orientedStereographic o w` has at the image `0` of `w` the
derivative `y ↦ ∑ₖ yₖ bₖ`, for `b = orientedStereographicBasis o w`. -/
theorem hasFDerivAt_coe_comp_orientedStereographic_symm :
    HasFDerivAt (((↑) : sphere (0 : E) 1 → E) ∘ (orientedStereographic o w).symm)
      ((ℝ ∙ ((-w : sphere (0 : E) 1) : E))ᗮ.subtypeL ∘L
        ((orientedStereographicBasis o w).repr.symm.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (ℝ ∙ ((-w : sphere (0 : E) 1) : E))ᗮ))
      0 := by
  rw [coe_comp_orientedStereographic_symm]
  have h : HasFDerivAt (stereoInvFunAux ((-w : sphere (0 : E) 1) : E) ∘ (↑))
      (ℝ ∙ ((-w : sphere (0 : E) 1) : E))ᗮ.subtypeL
      ((orientedStereographicBasis o w).repr.symm 0) := by
    rw [map_zero]
    exact hasFDerivAt_stereoInvFunAux_comp_coe _
  exact h.comp 0 (orientedStereographicBasis o w).repr.symm.toContinuousLinearEquiv.hasFDerivAt

/-- Read in `E`, the derivative at the centre of the inverse of `orientedStereographic o w`
sends the `k`-th standard basis vector of `ℝⁿ⁺¹` to the `k`-th vector of
`orientedStereographicBasis o w`. -/
theorem fderiv_coe_comp_orientedStereographic_symm_single (k : Fin (n + 1)) :
    fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (orientedStereographic o w).symm)
        0 (EuclideanSpace.single k 1) =
      (orientedStereographicBasis o w k : E) := by
  rw [(hasFDerivAt_coe_comp_orientedStereographic_symm o w).fderiv,
    ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
    OrthonormalBasis.repr_symm_single, Submodule.subtypeL_apply]

/-- For the oriented stereographic chart at `w`, with `T` the derivative at the centre of its
inverse read in `E`, the outward normal `w` followed by `T e₀, …, T eₙ` is a positive basis of
`E` for the orientation `o`. -/
theorem volumeForm_finCons_fderiv_coe_comp_orientedStereographic_symm_pos :
    0 < o.volumeForm (Fin.cons (w : E) fun k ↦
      fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (orientedStereographic o w).symm)
        0 (EuclideanSpace.single k 1)) := by
  simp_rw [fderiv_coe_comp_orientedStereographic_symm_single]
  exact volumeForm_finCons_orientedStereographicBasis_pos o w

/-- **Radial map in the oriented stereographic chart.** In the coordinates `u` of
`orientedStereographic o w` on the sphere and a depth `s`, the radial map
`(u, s) ↦ (1 - s) • ψ u`, with `ψ` the inverse of the chart read in `E`, has at `(0, t)` the
derivative `(v, r) ↦ (1 - t) • T v - r • w`, where `T` is the derivative of `ψ` at `0`. -/
theorem hasFDerivAt_one_sub_smul_coe_orientedStereographic_symm (t : ℝ) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
        (1 - p.2) • ((orientedStereographic o w).symm p.1 : E))
      ((1 - t) • (fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (orientedStereographic o w).symm) 0
          ∘L ContinuousLinearMap.fst ℝ _ ℝ) -
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).smulRight (w : E))
      (0, t) := by
  have hψ := hasFDerivAt_coe_comp_orientedStereographic_symm o w
  have h₁ : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ 1 - p.2)
      (-ContinuousLinearMap.snd ℝ _ ℝ) ((0 : EuclideanSpace ℝ (Fin (n + 1))), t) :=
    hasFDerivAt_snd.const_sub 1
  have h₂ := hψ.comp ((0 : EuclideanSpace ℝ (Fin (n + 1))), t) hasFDerivAt_fst
  refine (h₁.smul h₂).congr_fderiv ?_
  ext p <;> simp [hψ.fderiv, sub_eq_add_neg]

/-- For the oriented stereographic chart at `w`, with `T` the derivative at `0` of its inverse
read in `E`, and `c > 0`, the vectors `c • T e₀, …, c • T eₙ, -w` form a basis of `E` of sign
`(-1) ^ n` for the orientation `o`: moving `w` from the front to the end costs `(-1) ^ (n + 1)`
(Mathlib's `AlternatingMap.map_insertNth` at the last position), and replacing it by `-w` one
more sign. -/
theorem neg_one_pow_mul_volumeForm_snoc_smul_fderiv_coe_comp_orientedStereographic_symm_pos
    {c : ℝ} (hc : 0 < c) :
    0 < (-1) ^ n * o.volumeForm (Fin.snoc (fun k ↦ c •
      fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (orientedStereographic o w).symm) 0
        (EuclideanSpace.single k 1)) (-(w : E))) := by
  have h := volumeForm_finCons_fderiv_coe_comp_orientedStereographic_symm_pos o w
  set T := fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (orientedStereographic o w).symm) 0
  have hv : (Matrix.vecCons (-(w : E)) fun k ↦ c • T (EuclideanSpace.single k 1) :
      Fin (n + 1 + 1) → E) = fun i ↦ (Fin.cons (-1 : ℝ) (fun _ ↦ c) : Fin (n + 1 + 1) → ℝ) i •
        (Fin.cons (w : E) fun k ↦ T (EuclideanSpace.single k 1) : Fin (n + 1 + 1) → E) i := by
    funext i
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
  rw [← Fin.insertNth_last', AlternatingMap.map_insertNth, Fin.val_last, hv,
    AlternatingMap.map_smul_univ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, zsmul_eq_mul]
  have hsq : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have he : (-1 : ℝ) ^ n * (((-1 : ℤ) ^ (n + 1) : ℤ) * (-1 * c ^ (n + 1) *
      o.volumeForm (Fin.cons (w : E) fun k ↦ T (EuclideanSpace.single k 1)))) =
      c ^ (n + 1) * o.volumeForm (Fin.cons (w : E) fun k ↦ T (EuclideanSpace.single k 1)) := by
    push_cast
    linear_combination (c ^ (n + 1) *
      o.volumeForm (Fin.cons (w : E) fun k ↦ T (EuclideanSpace.single k 1))) * hsq
  rw [he]
  exact mul_pos (pow_pos hc _) h

end OrientedStereographic

section EuclideanSpace

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- For the unit sphere of `ℝⁿ⁺²` with its standard orientation, and `T` the derivative at the
centre of the inverse of the oriented stereographic chart at `w`, read in `ℝⁿ⁺²`, the matrix whose
columns are `w, T e₀, …, T eₙ` has positive determinant. Equivalently, the linear map
`ℝ × ℝⁿ⁺¹ → ℝⁿ⁺²`, `(t, u) ↦ t • w + T u`, has positive determinant in the standard bases. -/
theorem det_finCons_fderiv_coe_comp_orientedStereographic_symm_pos {n : ℕ}
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :
    0 < (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.det (Fin.cons (w : _) fun k ↦
      fderiv ℝ (((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 → _) ∘
          (orientedStereographic (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
            w).symm) 0
        (EuclideanSpace.single k 1)) := by
  rw [← Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ) rfl]
  exact volumeForm_finCons_fderiv_coe_comp_orientedStereographic_symm_pos _ w

/-- For `w ∈ ℝⁿ⁺¹` and a continuous linear map `L : ℝⁿ⁺¹ → ℝⁿ`, the matrix whose first row is
`w` and whose further rows are those of the matrix of `L` in the standard bases. It is the matrix
of `u ↦ (⟪w, u⟫, L u)`, with `ℝ × ℝⁿ` read as `ℝⁿ⁺¹` by `Fin.cons` (`innerConsMatrix_mulVec`). -/
def innerConsMatrix {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Matrix.vecCons w.ofLp (Matrix.of.symm (Matrix.toEuclideanLin.symm L.toLinearMap)))

theorem innerConsMatrix_def {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    innerConsMatrix w L = Matrix.of
      (Matrix.vecCons w.ofLp (Matrix.of.symm (Matrix.toEuclideanLin.symm L.toLinearMap))) :=
  (rfl)

@[simp]
theorem innerConsMatrix_apply_zero {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) (j : Fin (n + 1)) :
    innerConsMatrix w L 0 j = w j := by
  simp [innerConsMatrix_def]

@[simp]
theorem innerConsMatrix_apply_succ {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (j : Fin (n + 1)) :
    innerConsMatrix w L k.succ j = L (EuclideanSpace.single j 1) k := by
  simp [innerConsMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_apply]

/-- The matrix `innerConsMatrix w L` sends `u` to `(⟪w, u⟫, L u)`, read in `ℝⁿ⁺¹` by
`Fin.cons`: it is the matrix of `u ↦ (⟪w, u⟫, L u)` in the standard bases. -/
theorem innerConsMatrix_mulVec {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    (innerConsMatrix w L).mulVec u.ofLp = Fin.cons ⟪w, u⟫ (L u).ofLp := by
  rw [innerConsMatrix_def, Matrix.cons_mulVec, Equiv.apply_symm_apply,
    ← Matrix.ofLp_toLpLin (p := 2) (q := 2), LinearEquiv.apply_symm_apply]
  simp [PiLp.inner_apply, dotProduct, mul_comm, Matrix.vecCons]

/-- Let `w ∈ ℝⁿ⁺¹` and `L : ℝⁿ⁺¹ → ℝⁿ` be continuous linear. The matrix `innerConsMatrix w L` of
`v ↦ (⟪w, v⟫, L v)` has nonzero determinant exactly when that map is injective: every `v`
orthogonal to `w` with `L v = 0` vanishes. -/
theorem det_innerConsMatrix_ne_zero_iff {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (innerConsMatrix w L).det ≠ 0 ↔
      ∀ v : EuclideanSpace ℝ (Fin (n + 1)), ⟪w, v⟫ = 0 → L v = 0 → v = 0 := by
  have hM : ∀ u : EuclideanSpace ℝ (Fin (n + 1)),
      (innerConsMatrix w L).mulVec u.ofLp = 0 ↔ ⟪w, u⟫ = 0 ∧ L u = 0 := by
    intro u
    rw [innerConsMatrix_mulVec, funext_iff, Fin.forall_fin_succ, WithLp.ext_iff, funext_iff]
    simp
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff, not_exists]
  refine ⟨fun h v hw hv ↦ ?_, fun h v ⟨hv, hMv⟩ ↦ ?_⟩
  · by_contra hv0
    exact h v.ofLp ⟨by simpa using hv0, (hM v).2 ⟨hw, hv⟩⟩
  · obtain ⟨hw, hLv⟩ := (hM (WithLp.toLp 2 v)).1 hMv
    exact hv (by simpa using congrArg WithLp.ofLp (h _ hw hLv))

/-- The sign of the determinant of `innerConsMatrix w L` is the sign
`Orientation.linearMapSign` of `u ↦ (⟪w, u⟫, L u)`, for the standard orientation of `ℝⁿ⁺¹` and
the orientation of `ℝ × ℝⁿ` that lists the standard basis vector of `ℝ` first and then the
standard basis of `ℝⁿ`, indexed by `Fin (n + 1)` along `1 + n = n + 1`. The coordinates of
`(a, y)` in that ordered basis are `Fin.cons a y`, so the matrix of the map in these bases is
`innerConsMatrix w L` (`innerConsMatrix_mulVec`). -/
theorem sign_det_innerConsMatrix_eq_linearMapSign {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (SignType.sign (innerConsMatrix w L).det : ℤ) =
      Orientation.linearMapSign (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
        (Orientation.reindex ℝ _ (finCongr (Nat.add_comm 1 n))
          ((Basis.singleton (Fin 1) ℝ).orientation.prod
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation (finrank_self ℝ)
            finrank_euclideanSpace_fin))
        ((innerSL ℝ w).prod L).toLinearMap := by
  rw [Orientation.prod_basis_orientation, ← Basis.orientation_reindex,
    Orientation.linearMapSign_orientation_eq_sign_det]
  congr 3
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.repr_reindex_apply]
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · have h0 : (finCongr (Nat.add_comm 1 n)).symm 0 = Fin.castAdd n 0 := Fin.ext (by simp)
    rw [h0, finSumFinEquiv_symm_apply_castAdd]
    simp [EuclideanSpace.inner_single_right]
  · have hk : (finCongr (Nat.add_comm 1 n)).symm k.succ = Fin.natAdd 1 k :=
      Fin.ext (by simp [Nat.add_comm])
    rw [hk, finSumFinEquiv_symm_apply_natAdd]
    simp

/-- Let `w` be a unit vector of `ℝⁿ⁺²`, `v₀, …, vₙ` vectors orthogonal to `w`, and
`L : ℝⁿ⁺² → ℝⁿ⁺¹` a continuous linear map. Then the determinant of the matrix
`innerConsMatrix w L` of `u ↦ (⟪w, u⟫, L u)` times the determinant of the vectors
`w, v₀, …, vₙ` in the standard basis is the determinant of the matrix with columns
`L v₀, …, L vₙ`. -/
theorem det_innerConsMatrix_mul_det_finCons {n : ℕ}
    {w : EuclideanSpace ℝ (Fin (n + 1 + 1))} (hw : ‖w‖ = 1)
    (L : EuclideanSpace ℝ (Fin (n + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1 + 1))} (hv : ∀ k, ⟪w, v k⟫ = 0) :
    (innerConsMatrix w L).det *
      (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.det (Fin.cons w v) =
    (Matrix.of fun k l ↦ L (v l) k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det := by
  have h := TauCeti.det_cons_of_apply_eq_zero (Dual.eval ℝ _ w) (Dual.eval ℝ _ ∘ v) (innerₛₗ ℝ w)
    (fun k ↦ (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).toLinearMap ∘ₗ
      L.toLinearMap) (by simpa using hv)
  rw [Dual.eval_apply, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq, hw, one_pow,
    one_mul] at h
  -- The entries of the product below are those of `innerConsMatrix w L *ᵥ u` for the columns `u`
  -- of the basis.
  have hMu : ∀ (i : Fin (n + 1 + 1)) (u : EuclideanSpace ℝ (Fin (n + 1 + 1))),
      ∑ l, innerConsMatrix w L i l * u l =
        (Fin.cons ⟪w, u⟫ (L u).ofLp : Fin (n + 1 + 1) → ℝ) i := fun i u ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (innerConsMatrix_mulVec w L u) i
  rw [Basis.det_apply, ← Matrix.det_mul]
  convert h using 2
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, hMu]
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp
  · ext k l
    simp

/-- Let `T` be the derivative at `0` of the inverse of the oriented stereographic chart of the unit
sphere of `ℝⁿ⁺²` at `w`, read in `ℝⁿ⁺²`, and `L : ℝⁿ⁺² → ℝⁿ⁺¹` a continuous linear map. Then
`L ∘ T` has determinant of the same sign as the matrix `innerConsMatrix w L` of
`u ↦ (⟪w, u⟫, L u)`. -/
theorem sign_det_comp_fderiv_coe_comp_orientedStereographic_symm {n : ℕ}
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)
    (L : EuclideanSpace ℝ (Fin (n + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    SignType.sign (L ∘L fderiv ℝ ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1 + 1))) ∘
          (orientedStereographic (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
            w).symm) 0).det =
      SignType.sign (innerConsMatrix (w : EuclideanSpace ℝ (Fin (n + 1 + 1))) L).det := by
  set T := fderiv ℝ ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 →
    EuclideanSpace ℝ (Fin (n + 1 + 1))) ∘
      (orientedStereographic (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
        w).symm) 0
  -- The vectors `T eₖ` are tangent to the sphere at `w`.
  have hv : ∀ k, ⟪(w : EuclideanSpace ℝ (Fin (n + 1 + 1))),
      T (EuclideanSpace.single k 1)⟫ = 0 := by
    intro k
    rw [fderiv_coe_comp_orientedStereographic_symm_single]
    have := (orientedStereographicBasis
      (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation w k).property
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    simpa [inner_neg_left] using this
  have hLT : (L ∘L T).det =
      (Matrix.of fun k l ↦ L (T (EuclideanSpace.single l 1)) k :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis]
    refine congrArg Matrix.det (Matrix.ext fun k l ↦ ?_)
    simp [LinearMap.toMatrix_apply]
  rw [hLT, ← det_innerConsMatrix_mul_det_finCons (norm_eq_of_mem_sphere w) L hv, sign_mul,
    sign_pos (det_finCons_fderiv_coe_comp_orientedStereographic_symm_pos w), mul_one]

/-- For the unit sphere of `ℝⁿ⁺²` with its standard orientation and a depth `t < 1`, the
derivative `D (v, r) = (1 - t) • T v - r • w` at `(0, t)` of the radial map
`(u, s) ↦ (1 - s) • ψ u` in the oriented stereographic chart at `w`
(`hasFDerivAt_one_sub_smul_coe_orientedStereographic_symm`), read as an endomorphism of `ℝⁿ⁺²`
through a continuous linear equivalence `L : ℝⁿ⁺¹ × ℝ ≃ ℝⁿ⁺²` that sends the standard basis of
`ℝⁿ⁺¹` to the first `n + 1` standard basis vectors of `ℝⁿ⁺²` and `(0, 1)` to the last, has
determinant of sign `(-1) ^ n`. -/
theorem neg_one_pow_mul_det_one_sub_smul_coe_orientedStereographic_symm_pos {n : ℕ}
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) {t : ℝ} (ht : t < 1)
    (L : (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1 + 1)))
    (hL : ∀ k, L (EuclideanSpace.single k 1, 0) = EuclideanSpace.single k.castSucc 1)
    (hL' : L (0, 1) = EuclideanSpace.single (Fin.last _) 1) :
    0 < (-1) ^ n * (((1 - t) • (fderiv ℝ
        (((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1 + 1))) ∘
          (orientedStereographic (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
            w).symm) 0 ∘L ContinuousLinearMap.fst ℝ _ ℝ) -
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).smulRight
        (w : EuclideanSpace ℝ (Fin (n + 1 + 1)))) ∘L L.symm.toContinuousLinearMap).det := by
  set e := (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis
  set T := fderiv ℝ (((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 →
    EuclideanSpace ℝ (Fin (n + 1 + 1))) ∘ (orientedStereographic e.orientation w).symm) 0
  set D := (1 - t) • (T ∘L ContinuousLinearMap.fst ℝ _ ℝ) -
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).smulRight
      (w : EuclideanSpace ℝ (Fin (n + 1 + 1)))
  -- The columns of `D ∘ L⁻¹` in the standard basis are `(1 - t) • T e₀, …, (1 - t) • T eₙ, -w`.
  have hcols : ⇑(D ∘L L.symm.toContinuousLinearMap) ∘ ⇑e = Fin.snoc
      (fun k ↦ (1 - t) • T (EuclideanSpace.single k 1))
      (-(w : EuclideanSpace ℝ (Fin (n + 1 + 1)))) := by
    funext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have h : L.symm (EuclideanSpace.single (Fin.last _) 1) = (0, 1) := by
        rw [L.symm_apply_eq, hL']
      simp [e, D, h]
    · have h : L.symm (EuclideanSpace.single k.castSucc 1) = (EuclideanSpace.single k 1, 0) := by
        rw [L.symm_apply_eq, hL]
      simp [e, D, h]
  have h := neg_one_pow_mul_volumeForm_snoc_smul_fderiv_coe_comp_orientedStereographic_symm_pos
    e.orientation w (sub_pos.2 ht)
  have hdet := e.det_comp
    ((D ∘L L.symm.toContinuousLinearMap : _ →L[ℝ] _) : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1 + 1))) e
  rw [ContinuousLinearMap.coe_coe, Basis.det_self, mul_one] at hdet
  rwa [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ) rfl,
    ← hcols, hdet] at h

end EuclideanSpace

end SymplecticGeometry

end

end
