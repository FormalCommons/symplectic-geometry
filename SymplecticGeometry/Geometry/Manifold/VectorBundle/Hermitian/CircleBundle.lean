/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Associated
public import TauCeti.Topology.VectorBundle.Smul
public import SymplecticGeometry.Analysis.CStarAlgebra.Unitary.ContinuousLinearMap
public import SymplecticGeometry.Analysis.Normed.Operator.SpanSingleton
public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import SymplecticGeometry.LinearAlgebra.Complex.FiniteDimensional
public import SymplecticGeometry.LinearAlgebra.FiniteDimensional.FinrankOne
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.FiberBundle.ModelFiber
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.UnitVectors
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Topology.FiberBundle.Principal.ChangeGroup
import SymplecticGeometry.Topology.VectorBundle.LineBundle
import SymplecticGeometry.Geometry.Manifold.Instances.Sphere
import SymplecticGeometry.GroupTheory.GroupAction.Hom
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.Frame
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# The circle bundle of a Hermitian line bundle

Let `E → B` be a complex vector bundle of rank one whose fibres are complex inner product spaces
with a continuous norm (`TauCeti.ContinuousFiberNorm`), for instance a Hermitian line bundle given
by an `i`-invariant smooth metric `g` with the inner products `g.complexInnerProductSpace hI`. Its
unit vectors form the type `SymplecticGeometry.Bundle.UnitVectors F E`, over the base by
`SymplecticGeometry.Bundle.UnitVectors.proj`, with the charts of a regular level set
`SymplecticGeometry.Bundle.UnitVectors.levelSetChartedSpace` under smoothness hypotheses. This
file proves the topological facts, which hold over any base:

* `Circle` acts on the unit vectors by scalar multiplication in the fibres, continuously, freely
  (`SymplecticGeometry.Bundle.circleBundle_smul_eq_iff`) and with the fibres as orbits
  (`SymplecticGeometry.Bundle.exists_circleBundle_smul_eq_iff`);
* a unitary frame `φ : ℂ ≃ₗᵢ[ℂ] E x` of a fibre is multiplication by the unit vector `φ 1`, which
  identifies the total space of Tau Ceti's unitary frame bundle
  `TauCeti.OrthonormalFrameBundle.Fiber ℂ F E ℂ` with the unit vectors
  (`SymplecticGeometry.Bundle.circleBundleHomeomorph`); the right action of
  `unitary (ℂ →L[ℂ] ℂ)` on frames becomes the action of `Circle` along the isomorphism
  `Unitary.continuousLinearMapCircleEquiv`, which sends `u` to `u 1`, and the right action of
  `Circle` on frames becomes its action on unit vectors
  (`SymplecticGeometry.Bundle.circleBundleHomeomorph_op_circle_smul`);
* the unitary frame bundle is a principal `Circle`-bundle
  (`SymplecticGeometry.Bundle.instPrincipalBundleCircleFiber`), obtained from Tau Ceti's principal
  `unitary (ℂ →L[ℂ] ℂ)`-bundle structure (`TauCeti.OrthonormalFrameBundle.instPrincipalBundleFiber`)
  by changing the structure group along that isomorphism
  (`TauCeti.PrincipalBundle.changeGroup`); its trivializations are those of Tau Ceti's bundle
  followed by the isomorphism on the fibre coordinate
  (`Bundle.Trivialization.transModelFiber`). Such a trivialization reads a frame `φ` as the
  inner product `⟪σ 1, φ 1⟫` with the unit vector of the local frame `σ`
  (`Bundle.Trivialization.coe_snd_transModelFiber_orthonormalFrameBundleFiber`), so its
  transition functions are the inner products `⟪σ' 1, σ 1⟫`
  (`Bundle.Trivialization.coe_coordChange_transModelFiber_orthonormalFrameBundleFiber`).

The rank-one condition is the instance `Fact (Module.finrank ℂ F = 1)`. The instances
`FiniteDimensional.of_fact_finrank_eq_one` and
`Module.fact_finrank_self_eq_of_fact_finrank_eq_one`, from
`SymplecticGeometry.LinearAlgebra.FiniteDimensional.FinrankOne`, derive from it that `F` is
finite-dimensional and has the rank of `ℂ`. The topology on the frames with model fibre `Circle`
is induced from Tau Ceti's along the identity of points (`TauCeti.totalSpaceModelFiberInduced`,
`SymplecticGeometry.Bundle.isInducing_totalSpaceMk'_circleFiber`).

The smooth structure is added for a smooth complex line bundle `V` over a manifold whose fibres
carry their own Hermitian products and real inner products for the same norm, the real ones
`C^n` (`IsContMDiffRiemannianBundle`), with a continuous norm (`TauCeti.ContinuousFiberNorm`).
This covers bundles that come with such instances, such as associated bundles with Tau Ceti's
metric. A Hermitian line bundle `(g, hI)`, with a smooth `i`-invariant real metric `g`, is the case
of the instances of the class `SymplecticGeometry.Bundle.ContMDiffHermitianMetric` of
`SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Hermitian`, which holds `g` and
`hI`; this file adds the scoped instance
`SymplecticGeometry.Bundle.ContMDiffHermitianMetric.contMDiffFiberBundle` for the smooth principal
bundle structure below, at every exponent `m ≤ n` given as a `Fact`, so that a proof installs
them all with one `let`. Under the class, its lemmas
`SymplecticGeometry.Bundle.ContMDiffHermitianMetric.real_inner_eq`,
`SymplecticGeometry.Bundle.ContMDiffHermitianMetric.norm_sq_eq` and
`SymplecticGeometry.Bundle.ContMDiffHermitianMetric.inner_eq` express the inner products and
norms through `g`.
The unit vector `σ 1` of a local unitary frame is then a smooth local section
(`Bundle.Trivialization.contMDiffOn_orthonormalFrameAt_one`, a case of the smoothness of local
unitary frames in any rank,
`Bundle.Trivialization.contMDiffOn_totalSpaceMk_orthonormalFrameAt_complex`), so the transition
functions above are smooth. By Tau Ceti's
`TauCeti.PrincipalBundle.contMDiffFiberBundle_iff`, the unitary frames thus form a smooth
principal `Circle`-bundle (`SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber`), charted
through the fibre as `TauCeti.ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)`; Tau Ceti's
`TauCeti.ManifoldTotalSpace.isSubmersion_proj` applies to its projection. A family of unitary
frames over an open set is smooth into this bundle exactly when its unit vectors are smooth into
the total space of `V` (`SymplecticGeometry.Bundle.contMDiffOn_circleFiber_iff`); the map that
sends a frame to its unit vector is itself smooth
(`SymplecticGeometry.Bundle.contMDiff_circleFiber_frame_one`), and so are the real coordinates
`φ ↦ ⟪c • τ 1, φ 1⟫` of the frames against a smooth local family of frames `τ`
(`SymplecticGeometry.Bundle.contMDiffOn_real_inner_smul_frame_one`). Hence the normalization
`s / ‖s‖` of a smooth section `s` with no zero on an open set, as the family of
frames `SymplecticGeometry.Bundle.normalizedFrame (s x)`, is smooth there
(`SymplecticGeometry.Bundle.contMDiffOn_normalizedFrame`). The same normalization applied to a
family of maps `σ x : Q x → V (f x)` from the fibres of another bundle `Q` over a map `f` gives a
map of total spaces, `SymplecticGeometry.Bundle.normalizedFrameMap f σ`, which lies over `f`
(`SymplecticGeometry.Bundle.proj_comp_normalizedFrameMap`), is smooth when `σ` is smooth
without zeros (`SymplecticGeometry.Bundle.contMDiff_normalizedFrameMap`), and is equivariant when
`σ` has no zero and `σ (q · z) = χ z • σ q` for a map `χ : Circle → Circle`
(`SymplecticGeometry.Bundle.normalizedFrameMap_op_smul`). Every point of the base has a
smooth local section of the circle bundle
(`SymplecticGeometry.Bundle.exists_contMDiffOn_circleFiber`). For a
finite-dimensional base without boundary, `circleBundleHomeomorph` is a diffeomorphism onto the
unit vectors with the charts `SymplecticGeometry.Bundle.UnitVectors.levelSetChartedSpace` of a
regular level set (`SymplecticGeometry.Bundle.circleBundleDiffeomorph`),
equivariant fibre by fibre (`SymplecticGeometry.Bundle.circleBundleDiffeomorph_op_smul`). It
and its inverse are computed by `SymplecticGeometry.Bundle.circleBundleDiffeomorph_homeomorph`,
`SymplecticGeometry.Bundle.coe_circleBundleDiffeomorph_homeomorph` and
`SymplecticGeometry.Bundle.circleBundleDiffeomorph_symm_apply`.

## Main definitions

* `SymplecticGeometry.Bundle.circleBundleHomeomorph`: the total space of the unitary frame bundle
  is homeomorphic to the unit vectors, by `φ ↦ φ 1`.
* `SymplecticGeometry.Bundle.instFiberBundleCircleFiber`,
  `SymplecticGeometry.Bundle.instPrincipalBundleCircleFiber`: the unitary frame bundle as a
  principal `Circle`-bundle.
* `SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber`: for a smooth Hermitian line
  bundle, it is a smooth principal `Circle`-bundle.
* `SymplecticGeometry.Bundle.circleBundleDiffeomorph`: `circleBundleHomeomorph` as a
  diffeomorphism onto the unit vectors with their regular-level smooth structure.
* `SymplecticGeometry.Bundle.normalizedFrame`: the unitary frame `z ↦ (z / ‖v‖) • v` of a nonzero
  vector `v` of a fibre.
* `SymplecticGeometry.Bundle.normalizedFrameMap`: the map `q ↦ normalizedFrame (σ q)` from the total
  space of a bundle over `B'` to the unitary frames, over a map `f : B' → B`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7
  (the unit circle bundle of a Hermitian line bundle as a principal circle bundle).
* D. Husemoller, *Fibre Bundles*, third edition, Graduate Texts in Mathematics 20, Springer
  (1994), Chapter 4 (principal bundles) and Chapter 5, §§4–5 (the bundle of unitary frames).
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti TauCeti.OrthonormalFrameBundle
open scoped Manifold ContDiff InnerProductSpace

namespace SymplecticGeometry.Bundle

/-! ### The action of `Circle` on unit vectors -/

section Action

variable {B F : Type*} {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)]

/-- `Circle` acts on the unit vectors of a bundle with complex normed fibres by scalar
multiplication in the fibres. -/
instance instSMulCircleBundle : SMul Circle (UnitVectors F E) where
  smul z p := UnitVectors.mk ⟨p.val.proj, (z : ℂ) • p.val.snd⟩ <| by
    rw [norm_smul, Circle.norm_coe, p.norm_val, one_mul]

/-- The action of `z : Circle` multiplies a unit vector by `z` in its fibre. -/
@[simp]
theorem circleBundle_smul_apply (z : Circle) (p : UnitVectors F E) :
    (z • p).val = ⟨p.val.proj, (z : ℂ) • p.val.snd⟩ :=
  UnitVectors.val_mk _ _

/-- The scalar multiplication of `Circle` on unit vectors is an action. -/
instance instMulActionCircleBundle : MulAction Circle (UnitVectors F E) where
  one_smul p := UnitVectors.ext <| by simp
  mul_smul z w p := UnitVectors.ext <| by
    rw [circleBundle_smul_apply, circleBundle_smul_apply, circleBundle_smul_apply, Circle.coe_mul,
      mul_smul]

/-- The action of `Circle` on unit vectors preserves the base point. -/
@[simp]
theorem proj_circleBundle_smul (z : Circle) (p : UnitVectors F E) : (z • p).proj = p.proj := by
  simp [← UnitVectors.proj_val]

/-- **The action of `Circle` on unit vectors is free.** -/
@[simp]
theorem circleBundle_smul_eq_iff {z w : Circle} {p : UnitVectors F E} :
    z • p = w • p ↔ z = w := by
  refine ⟨fun h ↦ Circle.ext ?_, fun h ↦ h ▸ rfl⟩
  have hp : p.val.snd ≠ 0 := norm_ne_zero_iff.1 (p.norm_val.symm ▸ one_ne_zero)
  rw [UnitVectors.ext_iff, circleBundle_smul_apply, circleBundle_smul_apply] at h
  exact smul_left_injective ℂ hp (TotalSpace.mk_inj.1 h)

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]

/-- The action of `Circle` on unit vectors is continuous. -/
instance instContinuousSMulCircleBundle : ContinuousSMul Circle (UnitVectors F E) where
  continuous_smul := UnitVectors.isEmbedding_val.continuous_iff.2 <| by
    simp_rw [Function.comp_def, circleBundle_smul_apply]
    exact Continuous.smul_totalSpace (continuous_subtypeVal.comp continuous_fst)
      (UnitVectors.continuous_val.comp continuous_snd)

variable [Fact (finrank ℂ F = 1)]

/-- **The orbits of `Circle` on unit vectors are the fibres**, for a bundle of complex rank one. -/
theorem exists_circleBundle_smul_eq_iff {p q : UnitVectors F E} :
    (∃ z : Circle, z • p = q) ↔ p.proj = q.proj := by
  refine ⟨fun ⟨z, h⟩ ↦ h ▸ (proj_circleBundle_smul z p).symm, ?_⟩
  rw [UnitVectors.proj_def, UnitVectors.proj_def]
  induction p using UnitVectors.induction_mk with | mk v hu => ?_
  induction q using UnitVectors.induction_mk with | mk v' hw => ?_
  obtain ⟨x, u⟩ := v
  obtain ⟨y, w⟩ := v'
  rw [UnitVectors.val_mk, UnitVectors.val_mk]
  rintro (rfl : x = y)
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu.symm ▸ one_ne_zero)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' u hu0).1
    (VectorBundle.finrank_eq_one ℂ F E Fact.out x) w
  have hc : ‖c‖ = 1 := by simpa [norm_smul, show ‖u‖ = 1 from hu] using hw
  refine ⟨⟨c, mem_sphere_zero_iff_norm.2 hc⟩,
    UnitVectors.ext <| (circleBundle_smul_apply _ _).trans ?_⟩
  rw [UnitVectors.val_mk, UnitVectors.val_mk]

end Action

/-! ### Unitary frames of a line bundle as unit vectors -/

section Homeomorph

variable {B F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [Fact (finrank ℂ F = 1)]

open scoped Classical in
/-- The **normalization** of a vector `v` of a fibre of a complex line bundle, as a unitary frame:
for `v ≠ 0`, the frame `z ↦ (z / ‖v‖) • v`, whose unit vector is `v / ‖v‖`
(`SymplecticGeometry.Bundle.frame_normalizedFrame_apply`). For `v = 0` it is some unitary frame
of the fibre. -/
def normalizedFrame {x : B} (v : E x) : Fiber ℂ F E ℂ x :=
  haveI : Nontrivial (E x) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) (VectorBundle.finrank_eq_one ℂ F E Fact.out x)
  let w : E x := if v = 0 then (exists_ne (0 : E x)).choose else v
  have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 <| by
    dsimp only [w]
    split_ifs with h
    exacts [(exists_ne _).choose_spec, h]
  .ofFrame (LinearIsometryEquiv.toSpanSingleton ℂ _
    (VectorBundle.finrank_eq_one ℂ F E Fact.out x) (v := (‖w‖ : ℂ)⁻¹ • w) (by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hw]))

/-- The normalization of a nonzero vector `v` is the frame `z ↦ (z / ‖v‖) • v`. -/
@[simp]
theorem frame_normalizedFrame_apply {x : B} {v : E x} (hv : v ≠ 0) (z : ℂ) :
    (normalizedFrame (F := F) v).frame z = (z / ‖v‖) • v := by
  simp only [normalizedFrame, Fiber.frame_ofFrame, LinearIsometryEquiv.toSpanSingleton_apply, hv,
    ↓reduceIte]
  rw [smul_smul, div_eq_mul_inv]

/-- The unit vector of the normalization of a nonzero vector `v` is `normalize v`, for any real
normed structure on the fibre compatible with the complex one. -/
theorem frame_normalizedFrame_one {x : B} [NormedSpace ℝ (E x)] [IsScalarTower ℝ ℂ (E x)]
    {v : E x} (hv : v ≠ 0) :
    (normalizedFrame (F := F) v).frame 1 = NormedSpace.normalize v := by
  rw [frame_normalizedFrame_apply hv, one_div, NormedSpace.normalize.eq_1, ← Complex.ofReal_inv,
    ← Complex.coe_algebraMap, algebraMap_smul]

/-- Scaling the unit vector of the normalization of `v` by the norm of `v` gives back `v`, for
any real structure on the fibre compatible with the complex one. This holds for every `v`, the
zero vector included. -/
@[simp]
theorem norm_smul_frame_normalizedFrame_one {x : B} [Module ℝ (E x)] [IsScalarTower ℝ ℂ (E x)]
    (v : E x) : ‖v‖ • (normalizedFrame (F := F) v).frame 1 = v := by
  obtain rfl | h := eq_or_ne v 0
  · simp
  · rw [frame_normalizedFrame_apply h, one_div, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal, smul_inv_smul₀ (by simpa using h)]

/-- The normalization of a vector `v` of norm one is the frame `z ↦ z • v`. -/
theorem frame_normalizedFrame_apply_of_norm_eq_one {x : B} {v : E x} (hv : ‖v‖ = 1) (z : ℂ) :
    (normalizedFrame (F := F) v).frame z = z • v := by
  rw [frame_normalizedFrame_apply (norm_ne_zero_iff.1 (by simp [hv])), hv]
  simp

/-- A unitary frame `φ` is the normalization of its unit vector `φ 1`. -/
@[simp]
theorem normalizedFrame_frame_one {x : B} (φ : Fiber ℂ F E ℂ x) :
    normalizedFrame (F := F) (φ.frame 1) = φ :=
  Fiber.ext <| LinearIsometryEquiv.ext fun z ↦ by
    rw [frame_normalizedFrame_apply_of_norm_eq_one (by simp), ← map_eq_smul_map_one]

/-- The normalization of a vector does not change when the vector is multiplied by a positive
real number, for any real structure on the fibre compatible with the complex one. -/
theorem normalizedFrame_smul_of_pos {r : ℝ} (hr : 0 < r) {x : B} [Module ℝ (E x)]
    [IsScalarTower ℝ ℂ (E x)] (v : E x) :
    normalizedFrame (F := F) (r • v) = normalizedFrame (F := F) v := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  obtain rfl | hv := eq_or_ne v 0
  · rw [smul_zero]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine Fiber.ext <| LinearIsometryEquiv.ext fun z ↦ ?_
  simp only [frame_normalizedFrame_apply (smul_ne_zero hr' hv), frame_normalizedFrame_apply hv,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, smul_smul]
  congr 1
  push_cast
  field_simp

/-- The total space of the unitary frame bundle of a complex line bundle is homeomorphic to its
unit vectors: a frame `φ : ℂ ≃ₗᵢ[ℂ] E x` goes to the unit vector `φ 1`. -/
def circleBundleHomeomorph :
    TotalSpace (unitary (ℂ →L[ℂ] ℂ)) (Fiber ℂ F E ℂ) ≃ₜ UnitVectors F E where
  toFun φ := UnitVectors.mk ⟨φ.proj, φ.snd.frame 1⟩ (by simp)
  invFun p := ⟨p.val.proj, normalizedFrame p.val.snd⟩
  left_inv φ := by
    -- `simp` does not rewrite `val_mk` under the dependent `TotalSpace.mk`.
    dsimp only
    rw [UnitVectors.val_mk]
    exact TotalSpace.ext rfl (heq_of_eq (normalizedFrame_frame_one φ.snd))
  right_inv p := UnitVectors.ext <| by
    rw [UnitVectors.val_mk, frame_normalizedFrame_apply_of_norm_eq_one p.norm_val, one_smul]
  continuous_toFun :=
    UnitVectors.continuous_mk (continuous_totalSpace_iff.1 continuous_id 1) fun _ ↦ by simp
  continuous_invFun := by
    refine continuous_totalSpace_iff.2 fun z ↦ ?_
    simpa only [frame_normalizedFrame_apply_of_norm_eq_one, UnitVectors.norm_val] using
      Continuous.smul_totalSpace (continuous_const (y := z)) UnitVectors.continuous_val

/-- `circleBundleHomeomorph` sends a frame `φ` of `E x` to the unit vector `φ 1`. -/
@[simp]
theorem circleBundleHomeomorph_apply (φ : TotalSpace (unitary (ℂ →L[ℂ] ℂ)) (Fiber ℂ F E ℂ)) :
    (circleBundleHomeomorph φ).val = ⟨φ.proj, φ.snd.frame 1⟩ :=
  UnitVectors.val_mk _ _

/-- `circleBundleHomeomorph` lies over the base: a frame of `E x` goes to a unit vector of
`E x`. -/
@[simp]
theorem proj_circleBundleHomeomorph (φ : TotalSpace (unitary (ℂ →L[ℂ] ℂ)) (Fiber ℂ F E ℂ)) :
    (circleBundleHomeomorph φ).proj = φ.proj := by
  simp [← UnitVectors.proj_val]

/-- The inverse of `circleBundleHomeomorph` lies over the base: a unit vector of `E x` goes to a
frame of `E x`. -/
@[simp]
theorem proj_circleBundleHomeomorph_symm (p : UnitVectors F E) :
    ((circleBundleHomeomorph (F := F)).symm p).proj = p.proj :=
  (UnitVectors.proj_def p).symm

/-- The inverse of `circleBundleHomeomorph` sends a unit vector `v` to the frame `z ↦ z • v`. -/
@[simp]
theorem circleBundleHomeomorph_symm_apply_frame (p : UnitVectors F E) (z : ℂ) :
    (⟨_, ((circleBundleHomeomorph (F := F)).symm p).snd.frame z⟩ : TotalSpace F E) =
      ⟨p.val.proj, z • p.val.snd⟩ :=
  TotalSpace.mk_inj.2 (frame_normalizedFrame_apply_of_norm_eq_one p.norm_val z)

/-- `circleBundleHomeomorph` turns the right action of `unitary (ℂ →L[ℂ] ℂ)` on frames into the
action of `Circle` on unit vectors, along `Unitary.continuousLinearMapCircleEquiv`. -/
theorem circleBundleHomeomorph_smul (u : unitary (ℂ →L[ℂ] ℂ)) {x : B} (φ : Fiber ℂ F E ℂ x) :
    circleBundleHomeomorph (⟨x, op u • φ⟩ : TotalSpace (unitary (ℂ →L[ℂ] ℂ)) (Fiber ℂ F E ℂ)) =
      Unitary.continuousLinearMapCircleEquiv u • circleBundleHomeomorph ⟨x, φ⟩ := by
  rw [UnitVectors.ext_iff, circleBundle_smul_apply, circleBundleHomeomorph_apply,
    circleBundleHomeomorph_apply, Fiber.frame_smul_apply, unop_op,
    Unitary.coe_continuousLinearMapCircleEquiv_apply, map_eq_smul_map_one]

end Homeomorph

/-! ### The right action of `Circle` on unitary frames -/

/-- `Circle` acts on the right on the unitary frames of a fibre, through
`Unitary.continuousLinearMapCircleEquiv`: `z` precomposes a frame with multiplication by `z`. -/
instance instMulActionCircleFiber {B F : Type*} {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℂ (E x)] (x : B) : MulAction Circleᵐᵒᵖ (Fiber ℂ F E ℂ x) :=
  MulAction.compHom _
    (MulEquiv.op Unitary.continuousLinearMapCircleEquiv.symm.toMulEquiv).toMonoidHom

end SymplecticGeometry.Bundle

namespace TauCeti.OrthonormalFrameBundle.Fiber

variable {B F : Type*} {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)]

theorem op_circle_smul_eq {x : B} (z : Circle) (φ : Fiber ℂ F E ℂ x) :
    op z • φ = op (Unitary.continuousLinearMapCircleEquiv.symm z) • φ :=
  (rfl)

/-- The action of `z : Circle` precomposes a frame with multiplication by `z`. -/
@[simp]
theorem frame_op_circle_smul_apply {x : B} (z : Circle) (φ : Fiber ℂ F E ℂ x) (v : ℂ) :
    (op z • φ).frame v = φ.frame ((z : ℂ) * v) := by
  rw [op_circle_smul_eq, Fiber.frame_smul_apply, unop_op,
    Unitary.continuousLinearMapCircleEquiv_symm_apply]

/-- The action of `z : Circle` multiplies the unit vector `φ 1` of a frame by `z`. -/
theorem frame_one_op_circle_smul {x : B} (z : Circle) (φ : Fiber ℂ F E ℂ x) :
    (op z • φ).frame 1 = (z : ℂ) • φ.frame 1 := by
  rw [frame_op_circle_smul_apply, mul_one, SymplecticGeometry.map_eq_smul_map_one]

/-- On fibres that also carry a real inner product for the same norm, the action of `z : Circle`
rotates by `z` the real coordinates of the unit vector of a frame: for every vector `u` of the
fibre, `⟪u, (op z • φ) 1⟫ = re z * ⟪u, φ 1⟫ - im z * ⟪i • u, φ 1⟫`. -/
theorem real_inner_frame_one_op_circle_smul [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, IsScalarTower ℝ ℂ (E x)] {x : B} (z : Circle) (φ : Fiber ℂ F E ℂ x) (u : E x) :
    ⟪u, (op z • φ).frame 1⟫_ℝ =
      (z : ℂ).re * ⟪u, φ.frame 1⟫_ℝ - (z : ℂ).im * ⟪Complex.I • u, φ.frame 1⟫_ℝ := by
  rw [frame_one_op_circle_smul, SymplecticGeometry.real_inner_complex_smul_right]

end TauCeti.OrthonormalFrameBundle.Fiber

namespace SymplecticGeometry.Bundle

section Equivariance

variable {B F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [Fact (finrank ℂ F = 1)]

/-- **`circleBundleHomeomorph` is `Circle`-equivariant**: it turns the right action of `Circle`
on frames into its action on unit vectors. -/
theorem circleBundleHomeomorph_op_circle_smul (z : Circle) {x : B} (φ : Fiber ℂ F E ℂ x) :
    circleBundleHomeomorph (⟨x, op z • φ⟩ : TotalSpace (unitary (ℂ →L[ℂ] ℂ)) (Fiber ℂ F E ℂ)) =
      z • circleBundleHomeomorph ⟨x, φ⟩ := by
  simp [Fiber.op_circle_smul_eq, circleBundleHomeomorph_smul]

/-- **`normalizedFrame` is `Circle`-equivariant**: the normalization of `z • v`, for `z : Circle`
and a nonzero vector `v`, is the normalization of `v` acted on by `z`. -/
theorem normalizedFrame_circle_smul (z : Circle) {x : B} {v : E x} (hv : v ≠ 0) :
    normalizedFrame (F := F) ((z : ℂ) • v) = op z • normalizedFrame (F := F) v := by
  refine Fiber.ext (LinearIsometryEquiv.ext fun w ↦ ?_)
  rw [Fiber.frame_op_circle_smul_apply, frame_normalizedFrame_apply hv,
    frame_normalizedFrame_apply (smul_ne_zero (Circle.coe_ne_zero z) hv), norm_smul,
    Circle.norm_coe, one_mul, smul_smul]
  ring_nf

end Equivariance

/-! ### The unitary frame bundle as a principal `Circle`-bundle -/

section Principal

variable {B F : Type*} {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- The topology on the total space of the unitary frame bundle with model fibre `Circle`,
induced from the one with model fibre `unitary (ℂ →L[ℂ] ℂ)` along the identity of points
(`TauCeti.totalSpaceModelFiberInduced`), as `FiberBundle.ofModelFiberHomeomorph` and
`TauCeti.PrincipalBundle.changeGroup` ask. -/
instance instTopologicalSpaceTotalSpaceCircleFiber :
    TopologicalSpace (TotalSpace Circle (Fiber ℂ F E ℂ)) :=
  TauCeti.totalSpaceModelFiberInduced (unitary (ℂ →L[ℂ] ℂ)) Circle (Fiber ℂ F E ℂ)

/-- The identity of points, from the unitary frames with model fibre `Circle` to those with model
fibre `unitary (ℂ →L[ℂ] ℂ)`, is inducing: the topology `instTopologicalSpaceTotalSpaceCircleFiber`
is induced along it. -/
theorem isInducing_totalSpaceMk'_circleFiber :
    Topology.IsInducing fun p : TotalSpace Circle (Fiber ℂ F E ℂ) ↦
      TotalSpace.mk' (unitary (ℂ →L[ℂ] ℂ)) p.proj p.snd :=
  TauCeti.isInducing_totalSpaceModelFiberInduced _ _ _

variable [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiberBundle F E]
  [VectorBundle ℂ F E] [ContinuousFiberNorm F E] [Fact (finrank ℂ F = 1)]

/-- The unitary frames of a complex line bundle form a fibre bundle with fibre `Circle`: Tau Ceti's
frame bundle with its model fibre `unitary (ℂ →L[ℂ] ℂ)` replaced by `Circle` along
`Unitary.continuousLinearMapCircleEquiv` (`FiberBundle.ofModelFiberHomeomorph`). -/
instance instFiberBundleCircleFiber : FiberBundle Circle (Fiber ℂ F E ℂ) :=
  FiberBundle.ofModelFiberHomeomorph _ (Unitary.continuousLinearMapCircleEquiv : _ ≃ₜ Circle)
      isInducing_totalSpaceMk'_circleFiber

/-- **The unitary frames of a complex line bundle form a principal `Circle`-bundle**, `Circle`
acting on the right by precomposition with multiplication: the change of structure group of
Tau Ceti's principal `unitary (ℂ →L[ℂ] ℂ)`-bundle along
`Unitary.continuousLinearMapCircleEquiv`. -/
instance instPrincipalBundleCircleFiber : PrincipalBundle Circle (Fiber ℂ F E ℂ) :=
  PrincipalBundle.changeGroup Unitary.continuousLinearMapCircleEquiv
    isInducing_totalSpaceMk'_circleFiber fun _ _ _ ↦ rfl

end Principal

/-! ### The normalized frames of a family of vectors over a map -/

section NormalizedFrameMap

variable {B B' F G : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [Fact (finrank ℂ F = 1)] {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)]

/-- The **normalized frames of a family of vectors over a map.** For a map `f : B' → B` and maps
`σ x : Q x → E (f x)` from the fibres of a bundle `Q` over `B'` to the fibres of a complex line
bundle `E` over `B`, the map of charted total spaces that sends a point `q` of `Q` over `x` to the
unitary frame `normalizedFrame (σ x q)` of `E (f x)`. Where `σ x q ≠ 0`, the unit vector of this
frame is `σ x q / ‖σ x q‖`. Over the identity of `B`, for `Q` with model fibre `Circle`, it is
the fibrewise map of the normalizations (`SymplecticGeometry.Bundle.normalizedFrameMap_id`). -/
def normalizedFrameMap (f : B' → B) (σ : ∀ x, Q x → E (f x)) :
    ManifoldTotalSpace G Q → ManifoldTotalSpace Circle (Fiber ℂ F E ℂ) := fun q ↦
  ManifoldTotalSpace.homeomorph _ _
    ⟨f (ManifoldTotalSpace.proj G Q q),
      normalizedFrame (σ _ ((ManifoldTotalSpace.homeomorph G Q).symm q).snd)⟩

theorem normalizedFrameMap_def (f : B' → B) (σ : ∀ x, Q x → E (f x)) :
    normalizedFrameMap (F := F) (G := G) f σ = fun q ↦
      ManifoldTotalSpace.homeomorph _ _
        ⟨f (ManifoldTotalSpace.proj G Q q),
          normalizedFrame (σ _ ((ManifoldTotalSpace.homeomorph G Q).symm q).snd)⟩ :=
  (rfl)

/-- At a point `p` of the total space of `Q`, `normalizedFrameMap f σ` is the frame
`normalizedFrame (σ _ p.snd)` over `f p.proj`. -/
@[simp]
theorem normalizedFrameMap_homeomorph (f : B' → B) (σ : ∀ x, Q x → E (f x))
    (p : TotalSpace G Q) :
    normalizedFrameMap (F := F) f σ (ManifoldTotalSpace.homeomorph G Q p) =
      ManifoldTotalSpace.homeomorph _ _ ⟨f p.proj, normalizedFrame (σ _ p.snd)⟩ := by
  rw [normalizedFrameMap_def]
  beta_reduce
  -- The fibre point depends on the base point: expose both to rewrite them together.
  unfold ManifoldTotalSpace.proj
  rw [Homeomorph.symm_apply_apply]

/-- Read in the total space of the frame bundle, `normalizedFrameMap f σ` sends `q` over `x` to
the frame `normalizedFrame (σ x q)` over `f x`. -/
@[simp]
theorem homeomorph_symm_normalizedFrameMap (f : B' → B) (σ : ∀ x, Q x → E (f x))
    (q : ManifoldTotalSpace G Q) :
    (ManifoldTotalSpace.homeomorph _ _).symm (normalizedFrameMap (F := F) f σ q) =
      ⟨f (ManifoldTotalSpace.proj G Q q),
        normalizedFrame (σ _ ((ManifoldTotalSpace.homeomorph G Q).symm q).snd)⟩ := by
  rw [normalizedFrameMap_def]
  beta_reduce
  rw [Homeomorph.symm_apply_apply]

/-- `normalizedFrameMap f σ` lies over `f`: it sends `q` to a frame over the image under `f` of the
base point of `q`. -/
@[simp]
theorem proj_normalizedFrameMap (f : B' → B) (σ : ∀ x, Q x → E (f x))
    (q : ManifoldTotalSpace G Q) :
    ManifoldTotalSpace.proj _ _ (normalizedFrameMap (F := F) f σ q) =
      f (ManifoldTotalSpace.proj G Q q) := by
  rw [ManifoldTotalSpace.proj, homeomorph_symm_normalizedFrameMap]

/-- Over the identity of `B`, `normalizedFrameMap` is Tau Ceti's fibrewise map
`ManifoldTotalSpace.fiberwiseMap` of the normalizations `q ↦ normalizedFrame (σ x q)`, for a
bundle `Q` over `B` with model fibre `Circle`. -/
theorem normalizedFrameMap_id {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)]
    (σ : ∀ x, Q x → E x) :
    normalizedFrameMap (F := F) (G := Circle) id σ =
      ManifoldTotalSpace.fiberwiseMap fun x q ↦ normalizedFrame (σ x q) := by
  funext q
  obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph Circle Q).surjective q
  -- The two sides differ by `id` on the base point, which `id_eq` cannot rewrite under the
  -- dependent pair.
  rw [normalizedFrameMap_homeomorph, ManifoldTotalSpace.fiberwiseMap_homeomorph]
  rfl

/-- **`normalizedFrameMap` is equivariant with the weight of `σ`.** If `Circleᵐᵒᵖ` acts on the
fibres of `Q`, and `σ` has no zero and satisfies `σ x (q · z) = χ z • σ x q` for a map
`χ : Circle → Circle`, then `normalizedFrameMap f σ (q · z)` is `normalizedFrameMap f σ q · χ z`.
-/
theorem normalizedFrameMap_op_smul [∀ x, SMul Circleᵐᵒᵖ (Q x)] {f : B' → B}
    {σ : ∀ x, Q x → E (f x)} (χ : Circle → Circle) (hσ₀ : ∀ x q, σ x q ≠ 0)
    (hσ : ∀ (z : Circle) x (q : Q x), σ x (op z • q) = (χ z : ℂ) • σ x q) (z : Circle)
    (q : ManifoldTotalSpace G Q) :
    normalizedFrameMap (F := F) f σ (op z • q) = op (χ z) • normalizedFrameMap (F := F) f σ q := by
  obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G Q).surjective q
  rw [ManifoldTotalSpace.smul_homeomorph, normalizedFrameMap_homeomorph,
    normalizedFrameMap_homeomorph, ManifoldTotalSpace.smul_homeomorph, hσ,
    normalizedFrame_circle_smul _ (hσ₀ _ _)]

end NormalizedFrameMap

end SymplecticGeometry.Bundle

/-! ### The trivializations of the principal `Circle`-bundle -/

namespace Bundle.Trivialization

open SymplecticGeometry.Bundle

variable {B F : Type*} {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [TopologicalSpace (TotalSpace F E)] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E] (e : Trivialization F (π F E)) [e.IsLinear ℂ]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] (c : Basis ι ℂ F)
  (b : OrthonormalBasis ι ℂ ℂ)

/-- The trivialization of the principal `Circle`-bundle given by the Gram–Schmidt trivialization of
the unitary frame bundle over `e` reads a frame `φ` over the base set of `e` as the inner product
`⟪σ 1, φ 1⟫` of the unit vectors given by `φ` and by the local frame `σ = e.orthonormalFrameAt c b`.
-/
theorem coe_snd_transModelFiber_orthonormalFrameBundleFiber
    (p : TotalSpace Circle (Fiber ℂ F E ℂ)) (hp : p.proj ∈ e.baseSet) :
    (((e.orthonormalFrameBundle c b).orthonormalFrameBundleFiber.transModelFiber
      (Unitary.continuousLinearMapCircleEquiv : _ ≃ₜ Circle)
      isInducing_totalSpaceMk'_circleFiber p).2 : ℂ) =
      ⟪e.orthonormalFrameAt c b p.proj 1, p.snd.frame 1⟫_ℂ := by
  rw [transModelFiber_apply, orthonormalFrameBundleFiber_apply, totalSpaceEquiv_apply,
    orthonormalFrameBundle_apply_mk e c b ⟨_, hp⟩]
  simp only [e.orthonormalFrameAt_of_mem c b hp]
  rw [LinearIsometryEquiv.inner_map_eq_flip]
  simp

/-- The inverse of the trivialization of `coe_snd_transModelFiber_orthonormalFrameBundleFiber`
sends `(y, z)`, for `y` in the base set of `e`, to a frame over `y` whose unit vector is `z • σ 1`,
for the local frame `σ = e.orthonormalFrameAt c b` at `y`. -/
theorem frame_transModelFiber_orthonormalFrameBundleFiber_symm_one {y : B} (hy : y ∈ e.baseSet)
    (z : Circle) :
    (⟨_, (((e.orthonormalFrameBundle c b).orthonormalFrameBundleFiber.transModelFiber
      (Unitary.continuousLinearMapCircleEquiv : _ ≃ₜ Circle)
      isInducing_totalSpaceMk'_circleFiber).toOpenPartialHomeomorph.symm
        (y, z)).snd.frame 1⟩ : TotalSpace F E) = ⟨y, (z : ℂ) • e.orthonormalFrameAt c b y 1⟩ := by
  rw [transModelFiber_symm_apply, orthonormalFrameBundleFiber_symm_apply,
    e.orthonormalFrameBundle_symm_apply c b ⟨y, hy⟩,
    TauCeti.totalSpaceModelFiberHomeomorph_symm_apply, totalSpaceEquiv_symm_apply]
  simp only [OrthonormalFrameBundle.proj_smul, e.orthonormalFrameAt_of_mem c b hy]
  exact congrArg (TotalSpace.mk y)
    (Fiber.frame_one_op_circle_smul (F := F) z ⟨e.orthonormalFrame c b ⟨y, hy⟩⟩)

/-- The transition function between two of the trivializations of
`coe_snd_transModelFiber_orthonormalFrameBundleFiber` is the inner product `⟪σ' 1, σ 1⟫` of the
unit vectors of their local frames. -/
theorem coe_coordChange_transModelFiber_orthonormalFrameBundleFiber
    (e' : Trivialization F (π F E)) [e'.IsLinear ℂ] (c' : Basis ι ℂ F)
    (b' : OrthonormalBasis ι ℂ ℂ) {y : B} (hy : y ∈ e.baseSet) (hy' : y ∈ e'.baseSet) :
    (((e.orthonormalFrameBundle c b).orthonormalFrameBundleFiber.transModelFiber
      (Unitary.continuousLinearMapCircleEquiv : _ ≃ₜ Circle)
      isInducing_totalSpaceMk'_circleFiber).coordChange
        ((e'.orthonormalFrameBundle c' b').orthonormalFrameBundleFiber.transModelFiber
          (Unitary.continuousLinearMapCircleEquiv : _ ≃ₜ Circle)
          isInducing_totalSpaceMk'_circleFiber) y 1 : ℂ) =
      ⟪e'.orthonormalFrameAt c' b' y 1, e.orthonormalFrameAt c b y 1⟫_ℂ := by
  have key (q : TotalSpace F E) (hq : q = ⟨y, ((1 : Circle) : ℂ) • e.orthonormalFrameAt c b y 1⟩) :
      ⟪e'.orthonormalFrameAt c' b' q.proj 1, q.snd⟫_ℂ =
        ⟪e'.orthonormalFrameAt c' b' y 1, e.orthonormalFrameAt c b y 1⟫_ℂ := by
    subst hq
    rw [Circle.coe_one, one_smul]
  rw [coordChange]
  refine (e'.coe_snd_transModelFiber_orthonormalFrameBundleFiber c' b' _ ?_).trans
    (key _ (e.frame_transModelFiber_orthonormalFrameBundleFiber_symm_one c b hy 1))
  convert hy'
  exact proj_symm_apply' _ (by simpa using hy)

end Bundle.Trivialization

/-! ### The smooth structure -/

section Smooth

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  {n : ℕ∞ω}

attribute [local instance] finrank_real_complex_fact'

open scoped VectorBundle.ComplexToReal Module.ComplexToReal

variable [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]

/-- On a smooth complex line bundle whose fibres carry a Hermitian product and a real inner product
for the same norm, the real one `C^n`, the unit vector `σ 1` of the local unitary frame
`σ = e.orthonormalFrameAt c b` of a trivialization `e` of the atlas is a `C^n` section over the
base set of `e`: the case `w = 1` of
`Bundle.Trivialization.contMDiffOn_totalSpaceMk_orthonormalFrameAt_complex`. -/
theorem Bundle.Trivialization.contMDiffOn_orthonormalFrameAt_one
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] (c : Basis ι ℂ F)
    (b : OrthonormalBasis ι ℂ ℂ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ (⟨y, e.orthonormalFrameAt c b y 1⟩ : TotalSpace F V)) e.baseSet :=
  e.contMDiffOn_totalSpaceMk_orthonormalFrameAt_complex
    (e.mem_maximalAtlas_of_memTrivializationAtlas I n) c b 1

namespace SymplecticGeometry.Bundle

variable [ContinuousFiberNorm F V] [Fact (finrank ℂ F = 1)]

/-- **The unitary frames of a smooth Hermitian line bundle form a smooth principal
`Circle`-bundle.** For a smooth complex line bundle `V` whose fibres carry a Hermitian product and
a real inner product for the same norm, the real one `C^n`, the principal `Circle`-bundle
`instPrincipalBundleCircleFiber` of its unitary frames is a `C^n` fibre bundle: its transition
functions, the inner products `⟪σ' 1, σ 1⟫` of the unit vectors of two local unitary frames, are
`C^n`. So `TauCeti.ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)` is a `C^n` manifold on which Tau
Ceti's smooth principal-bundle API applies. -/
theorem contMDiffFiberBundle_circleFiber [IsManifold I n B] :
    ContMDiffFiberBundle n Circle (Fiber ℂ F V ℂ) I (𝓡 1) := by
  refine (PrincipalBundle.contMDiffFiberBundle_iff (n := n) (G := Circle)
    (P := Fiber ℂ F V ℂ) (IB := I) (IG := 𝓡 1)).2 fun t₁ t₂ h₁ h₂ ↦ ?_
  obtain ⟨s₁, hs₁, rfl⟩ := (FiberBundle.trivializationAtlas_ofModelFiberHomeomorph
    (unitary (ℂ →L[ℂ] ℂ)) (Unitary.continuousLinearMapCircleEquiv : _ ≃ₜ Circle)
    isInducing_totalSpaceMk'_circleFiber).subset
        h₁.out
  obtain ⟨s₂, hs₂, rfl⟩ := (FiberBundle.trivializationAtlas_ofModelFiberHomeomorph
    (unitary (ℂ →L[ℂ] ℂ)) (Unitary.continuousLinearMapCircleEquiv : _ ≃ₜ Circle)
    isInducing_totalSpaceMk'_circleFiber).subset
        h₂.out
  obtain ⟨e₁, he₁, c₁, b₁, rfl⟩ :=
    (Trivialization.memTrivializationAtlas_orthonormalFrameBundleFiber_iff s₁).1 ⟨hs₁⟩
  obtain ⟨e₂, he₂, c₂, b₂, rfl⟩ :=
    (Trivialization.memTrivializationAtlas_orthonormalFrameBundleFiber_iff s₂).1 ⟨hs₂⟩
  simp only [Trivialization.transModelFiber_baseSet,
    Trivialization.baseSet_orthonormalFrameBundleFiber,
    Trivialization.baseSet_orthonormalFrameBundle]
  refine ContMDiffOn.of_coe_sphere (E := ℂ) ?_
  exact (ContMDiffOn.inner_bundle_complex (b := id)
    ((e₂.contMDiffOn_orthonormalFrameAt_one c₂ b₂).mono Set.inter_subset_right)
    ((e₁.contMDiffOn_orthonormalFrameAt_one c₁ b₁).mono Set.inter_subset_left)).congr
    fun y hy ↦ e₁.coe_coordChange_transModelFiber_orthonormalFrameBundleFiber c₁ b₁ e₂ c₂ b₂
      hy.1 hy.2

variable [IsManifold I n B]

attribute [local instance] contMDiffFiberBundle_circleFiber

/-- The map sending a unitary frame `φ` of `V x` to its unit vector `⟨x, φ 1⟩` is `C^n`, from the
total space of the smooth principal `Circle`-bundle of `contMDiffFiberBundle_circleFiber` to the
total space of `V`. -/
theorem contMDiff_circleFiber_frame_one :
    ContMDiff (I.prod (𝓡 1)) (I.prod 𝓘(ℝ, F)) n fun x : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) ↦
      (⟨ManifoldTotalSpace.proj _ _ x,
        ((ManifoldTotalSpace.homeomorph _ _).symm x).snd.frame 1⟩ : TotalSpace F V) := by
  intro x₀
  set h := ManifoldTotalSpace.homeomorph Circle (Fiber ℂ F V ℂ)
  have ht := trivialization_mem_atlas Circle (Fiber ℂ F V ℂ) (h.symm x₀).proj
  obtain ⟨s, hs, hst⟩ := (FiberBundle.trivializationAtlas_ofModelFiberHomeomorph
    (unitary (ℂ →L[ℂ] ℂ)) (Unitary.continuousLinearMapCircleEquiv : _ ≃ₜ Circle)
    isInducing_totalSpaceMk'_circleFiber).subset ht
  replace hst := hst.symm
  beta_reduce at hst
  obtain ⟨e, he, c, b, rfl⟩ :=
    (Trivialization.memTrivializationAtlas_orthonormalFrameBundleFiber_iff s).1 ⟨hs⟩
  set t := trivializationAt Circle (Fiber ℂ F V ℂ) (h.symm x₀).proj
  have hx₀ : x₀ ∈ h.symm ⁻¹' t.source :=
    t.mem_source.2 (mem_baseSet_trivializationAt Circle (Fiber ℂ F V ℂ) _)
  have hU : IsOpen (h.symm ⁻¹' t.source) := t.open_source.preimage h.symm.continuous
  -- In the trivialization `t`, the map is `(y, z) ↦ ⟨y, z • σ 1⟩`.
  have hG : ContMDiffOn (I.prod (𝓡 1)) (I.prod 𝓘(ℝ, F)) n
      (fun q : B × Circle ↦ (⟨q.1, (q.2 : ℂ) • e.orthonormalFrameAt c b q.1 1⟩ : TotalSpace F V))
      (e.baseSet ×ˢ Set.univ) :=
    (contMDiff_coe_sphere.comp contMDiff_snd).contMDiffOn.smul_totalSpace
      ((e.contMDiffOn_orthonormalFrameAt_one c b).comp contMDiff_fst.contMDiffOn
        fun q (hq : q ∈ e.baseSet ×ˢ Set.univ) ↦ hq.1)
  have hb : t.baseSet = e.baseSet := by rw [hst]; simp
  refine ((hG.comp (ManifoldTotalSpace.contMDiffOn_trivialization t) fun x hx ↦ ?_).contMDiffAt
    (hU.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  · rw [← hb, ← t.target_eq]
    exact t.map_source hx
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    have hq : (t (h.symm x)).1 ∈ e.baseSet := by
      have h' := t.map_source hx
      rw [t.target_eq, hb] at h'
      exact h'.1
    rw [Set.mem_preimage, hst] at hx
    rw [hst] at hq
    -- Unfold `proj`, so that the rewrite of `h.symm x` below also reaches the base point.
    simp only [Function.comp_apply, hst, ManifoldTotalSpace.proj]
    conv_lhs => rw [← (Trivialization.toOpenPartialHomeomorph _).left_inv hx]
    exact e.frame_transModelFiber_orthonormalFrameBundleFiber_symm_one c b hq _

section Sections

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- **Smooth families of unitary frames are smooth families of unit vectors.** On an open set `U`,
a family `σ m` of unitary frames of `V (b m)` is `C^n` as a map into the smooth principal
`Circle`-bundle of `contMDiffFiberBundle_circleFiber` if and only if its family of unit vectors
`σ m 1` is `C^n` as a map into the total space of `V`. -/
theorem contMDiffOn_circleFiber_iff {b : M → B} {U : Set M} (hU : IsOpen U)
    (σ : ∀ m, Fiber ℂ F V ℂ (b m)) :
    ContMDiffOn IM (I.prod (𝓡 1)) n
        (fun m ↦ ManifoldTotalSpace.homeomorph Circle (Fiber ℂ F V ℂ) ⟨b m, σ m⟩) U ↔
      ContMDiffOn IM (I.prod 𝓘(ℝ, F)) n (fun m ↦ (⟨b m, (σ m).frame 1⟩ : TotalSpace F V)) U := by
  refine ⟨fun h ↦ (contMDiff_circleFiber_frame_one.comp_contMDiffOn h).congr
    fun m _ ↦ ?_, fun h m₀ hm₀ ↦ ?_⟩
  · exact congrArg (fun p : TotalSpace Circle (Fiber ℂ F V ℂ) ↦ (⟨p.proj, p.snd.frame 1⟩ :
      TotalSpace F V))
      ((ManifoldTotalSpace.homeomorph Circle (Fiber ℂ F V ℂ)).symm_apply_apply ⟨b m, σ m⟩).symm
  have hb : ContMDiffOn IM I n b U := (Bundle.contMDiff_proj V).comp_contMDiffOn h
  refine (ManifoldTotalSpace.contMDiffAt_iff.2
    ⟨hb.contMDiffAt (hU.mem_nhds hm₀), ?_⟩).contMDiffWithinAt
  have ht := trivialization_mem_atlas Circle (Fiber ℂ F V ℂ) (b m₀)
  obtain ⟨s, hs, hst⟩ := (FiberBundle.trivializationAtlas_ofModelFiberHomeomorph
    (unitary (ℂ →L[ℂ] ℂ)) (Unitary.continuousLinearMapCircleEquiv : _ ≃ₜ Circle)
    isInducing_totalSpaceMk'_circleFiber).subset ht
  replace hst := hst.symm
  beta_reduce at hst
  obtain ⟨e, he, c, b', rfl⟩ :=
    (Trivialization.memTrivializationAtlas_orthonormalFrameBundleFiber_iff s).1 ⟨hs⟩
  have hbase : (trivializationAt Circle (Fiber ℂ F V ℂ) (b m₀)).baseSet = e.baseSet := by
    rw [hst]; simp
  have hW : IsOpen (U ∩ b ⁻¹' e.baseSet) := hb.continuousOn.isOpen_inter_preimage hU e.open_baseSet
  have hm : m₀ ∈ U ∩ b ⁻¹' e.baseSet :=
    ⟨hm₀, hbase ▸ mem_baseSet_trivializationAt Circle (Fiber ℂ F V ℂ) (b m₀)⟩
  -- Over the base set of `e`, the fibre coordinate of `σ m` is `⟪τ 1, σ m 1⟫` for the local
  -- unitary frame `τ` of `e`.
  refine ContMDiffAt.of_coe_sphere (E := ℂ) (((ContMDiffOn.inner_bundle_complex (b := b)
    ((e.contMDiffOn_orthonormalFrameAt_one c b').comp (hb.mono Set.inter_subset_left)
      fun m hm ↦ hm.2) (h.mono Set.inter_subset_left)).congr fun m hm ↦ ?_).contMDiffAt
    (hW.mem_nhds hm))
  have key := e.coe_snd_transModelFiber_orthonormalFrameBundleFiber c b'
    (⟨b m, σ m⟩ : TotalSpace Circle (Fiber ℂ F V ℂ)) hm.2
  rw [← hst] at key
  exact key

/-- **The coordinates of a frame against a smooth local frame are smooth.** Let `τ` be a family of
unitary frames of `V`, `C^n` on an open set `U` of the base as a map into the smooth principal
`Circle`-bundle, and `c` a complex number. On the frames over `U`, the real function
`φ ↦ ⟪c • τ (p φ) 1, φ 1⟫`, for the projection `p`, is `C^n`. For `c = 1` and `c = i`, these are
the coordinates of `φ 1` in the real orthonormal pair `τ (p φ) 1`, `i • τ (p φ) 1`. -/
theorem contMDiffOn_real_inner_smul_frame_one {U : Set B} (hU : IsOpen U)
    {τ : ∀ x, Fiber ℂ F V ℂ x}
    (hτ : ContMDiffOn I (I.prod (𝓡 1)) n
      (fun x ↦ ManifoldTotalSpace.homeomorph Circle (Fiber ℂ F V ℂ) ⟨x, τ x⟩) U) (c : ℂ) :
    ContMDiffOn (I.prod (𝓡 1)) 𝓘(ℝ) n
      (fun φ : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) ↦
        ⟪c • (τ (ManifoldTotalSpace.proj _ _ φ)).frame 1,
          ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1⟫_ℝ)
      (ManifoldTotalSpace.proj Circle (Fiber ℂ F V ℂ) ⁻¹' U) := by
  have hp : ContMDiff (I.prod (𝓡 1)) I n
      (ManifoldTotalSpace.proj Circle (Fiber ℂ F V ℂ)) :=
    ManifoldTotalSpace.contMDiff_proj _ _ _ I (𝓡 1)
  have hu := (contMDiffOn_circleFiber_iff (b := id) hU τ).1 hτ
  exact ((contMDiffOn_const (c := c)).smul_totalSpace hu |>.comp hp.contMDiffOn
    fun _ h ↦ h).inner_bundle contMDiff_circleFiber_frame_one.contMDiffOn

/-- **The normalization of a smooth nonvanishing section is a smooth section of the circle
bundle.** If `s` is a `C^n` family of vectors of `V (b m)` with no zero on an open set `U`, the
family of unitary frames `normalizedFrame (s m)`, with unit vectors `s m / ‖s m‖`, is `C^n` on
`U` as a map into the smooth principal `Circle`-bundle of `contMDiffFiberBundle_circleFiber`. -/
theorem contMDiffOn_normalizedFrame {b : M → B} {s : ∀ m, V (b m)} {U : Set M} (hU : IsOpen U)
    (hs : ContMDiffOn IM (I.prod 𝓘(ℝ, F)) n (fun m ↦ (⟨b m, s m⟩ : TotalSpace F V)) U)
    (h0 : ∀ m ∈ U, s m ≠ 0) :
    ContMDiffOn IM (I.prod (𝓡 1)) n (fun m ↦ ManifoldTotalSpace.homeomorph Circle
      (Fiber ℂ F V ℂ) ⟨b m, normalizedFrame (F := F) (s m)⟩) U := by
  refine (contMDiffOn_circleFiber_iff hU _).2 ((hs.normalize_bundle h0).congr fun m hm ↦ ?_)
  rw [frame_normalizedFrame_one (F := F) (h0 m hm)]

section NormalizedFrameMap

variable {B' : Type*} [TopologicalSpace B'] [ChartedSpace HM B']
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
  {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle G Q]

/-- **The normalized frames of a smooth family of nonzero vectors are smooth.** If the map
`q ↦ σ x q ∈ V (f x)`, for `q` in the fibre of `Q` over `x`, is `C^n` from the total space of `Q`
to that of `V` and has no zero, then `normalizedFrameMap f σ` is `C^n` from the total space of `Q`
to the smooth principal `Circle`-bundle of `contMDiffFiberBundle_circleFiber`. -/
theorem contMDiff_normalizedFrameMap {f : B' → B} {σ : ∀ x, Q x → V (f x)}
    (hσ : ContMDiff (IM.prod IG) (I.prod 𝓘(ℝ, F)) n fun q : ManifoldTotalSpace G Q ↦
      (⟨f (ManifoldTotalSpace.proj G Q q),
        σ _ ((ManifoldTotalSpace.homeomorph G Q).symm q).snd⟩ : TotalSpace F V))
    (hσ₀ : ∀ x q, σ x q ≠ 0) :
    ContMDiff (IM.prod IG) (I.prod (𝓡 1)) n (normalizedFrameMap (F := F) (G := G) f σ) := by
  rw [← contMDiffOn_univ, normalizedFrameMap_def]
  exact contMDiffOn_normalizedFrame isOpen_univ hσ.contMDiffOn fun q _ ↦ hσ₀ _ _

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [ContinuousFiberNorm F V] [TopologicalSpace B']
  [TopologicalSpace G] [∀ x, TopologicalSpace (Q x)] [FiberBundle G Q] in
/-- **`normalizedFrameMap f σ` lies over `f`**: followed by the projection of the frame bundle to
`B`, it is the projection of `Q` to `B'` followed by `f`. -/
theorem proj_comp_normalizedFrameMap (f : B' → B) (σ : ∀ x, Q x → V (f x)) :
    ManifoldTotalSpace.proj Circle (Fiber ℂ F V ℂ) ∘ normalizedFrameMap (F := F) (G := G) f σ =
      f ∘ ManifoldTotalSpace.proj G Q :=
  funext fun q ↦ by simp

end NormalizedFrameMap

/-- **Every point has a smooth local section of the circle bundle.** Every point `x₀` of the base
has an open neighbourhood `U` with a family `σ` of unitary frames, `C^n` on `U` as a map into the
smooth principal `Circle`-bundle of `contMDiffFiberBundle_circleFiber`: the local unitary frame
of a trivialization of `V` at `x₀`. -/
theorem exists_contMDiffOn_circleFiber (x₀ : B) :
    ∃ U : Set B, IsOpen U ∧ x₀ ∈ U ∧ ∃ σ : ∀ x, Fiber ℂ F V ℂ x,
      ContMDiffOn I (I.prod (𝓡 1)) n
        (fun x ↦ ManifoldTotalSpace.homeomorph Circle (Fiber ℂ F V ℂ) ⟨x, σ x⟩) U := by
  let e := trivializationAt F V x₀
  let c : Basis (Fin 1) ℂ F := Module.finBasisOfFinrankEq ℂ F Fact.out
  let b := OrthonormalBasis.singleton (Fin 1) ℂ
  refine ⟨e.baseSet, e.open_baseSet, mem_baseSet_trivializationAt F V x₀,
    fun x ↦ .ofFrame (e.orthonormalFrameAt c b x), ?_⟩
  exact (contMDiffOn_circleFiber_iff (b := id) e.open_baseSet _).2
    (e.contMDiffOn_orthonormalFrameAt_one c b)

end Sections

variable [I.Boundaryless] [FiniteDimensional ℝ EB]

/-- The inverse of `circleBundleHomeomorph`, from the unit vectors with the regular-level charts
`UnitVectors.levelSetChartedSpace I hn` to the unitary frames, is `C^n`. -/
private theorem contMDiff_circleBundleHomeomorph_symm (hn : 1 ≤ n) :
    letI := UnitVectors.levelSetChartedSpace (F := F) (V := V) I hn
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (I.prod (𝓡 1)) n
      fun p : UnitVectors F V ↦ ManifoldTotalSpace.homeomorph _ _
        (⟨(circleBundleHomeomorph.symm p).proj, (circleBundleHomeomorph.symm p).snd⟩ :
          TotalSpace Circle (Fiber ℂ F V ℂ)) := by
  let := UnitVectors.levelSetChartedSpace (F := F) (V := V) I hn
  have hval := UnitVectors.isSmoothEmbedding_val_levelSetChartedSpace (F := F) (V := V) I hn
  refine contMDiffOn_univ.1 <| (contMDiffOn_circleFiber_iff
    (b := fun p : UnitVectors F V ↦ p.val.proj) isOpen_univ
    fun p ↦ (circleBundleHomeomorph.symm p).snd).2 (hval.contMDiff.contMDiffOn.congr fun p _ ↦ ?_)
  have h1 := circleBundleHomeomorph_symm_apply_frame (F := F) p 1
  rw [one_smul] at h1
  exact h1

variable (I) in
/-- **The unitary frames of a smooth Hermitian line bundle are diffeomorphic to its unit
vectors.** For `n ≥ 1`, `circleBundleHomeomorph`, `φ ↦ φ 1`, is a `C^n` diffeomorphism from the
smooth principal `Circle`-bundle of `contMDiffFiberBundle_circleFiber` onto the unit vectors with
the charts of a regular level set, `UnitVectors.levelSetChartedSpace I hn`. -/
def circleBundleDiffeomorph (hn : 1 ≤ n) :
    letI := UnitVectors.levelSetChartedSpace (F := F) (V := V) I hn
    ManifoldTotalSpace Circle (Fiber ℂ F V ℂ) ≃ₘ^n⟮I.prod (𝓡 1),
      𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ)⟯ UnitVectors F V :=
  letI := UnitVectors.levelSetChartedSpace (F := F) (V := V) I hn
  { toEquiv := (((ManifoldTotalSpace.homeomorph Circle (Fiber ℂ F V ℂ)).symm.trans
      (TauCeti.totalSpaceModelFiberHomeomorph _ _ isInducing_totalSpaceMk'_circleFiber)).trans
        circleBundleHomeomorph).toEquiv
    contMDiff_toFun :=
      (UnitVectors.isSmoothEmbedding_val_levelSetChartedSpace (F := F) (V := V) I
        hn).contMDiff_iff_comp.2
        (contMDiff_circleFiber_frame_one.congr fun x ↦ by
          simp [TauCeti.totalSpaceModelFiberHomeomorph_apply])
    contMDiff_invFun := (contMDiff_circleBundleHomeomorph_symm hn).congr fun p ↦ by
      simp [TauCeti.totalSpaceModelFiberHomeomorph_symm_apply] }

/-- `circleBundleDiffeomorph` is `circleBundleHomeomorph`, read through the identification of the
total space of the unitary frame bundle with model fibre `Circle` with
`TauCeti.ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)`. -/
theorem circleBundleDiffeomorph_homeomorph (hn : 1 ≤ n) (p : TotalSpace Circle (Fiber ℂ F V ℂ)) :
    circleBundleDiffeomorph I hn (ManifoldTotalSpace.homeomorph _ _ p) =
      circleBundleHomeomorph ⟨p.proj, p.snd⟩ := by
  -- `circleBundleDiffeomorph` is defined as `circleBundleHomeomorph` after the change of model
  -- fibre, and this is the statement of that definition.
  change circleBundleHomeomorph (TauCeti.totalSpaceModelFiberHomeomorph _ _
    isInducing_totalSpaceMk'_circleFiber
    ((ManifoldTotalSpace.homeomorph _ _).symm (ManifoldTotalSpace.homeomorph _ _ p))) = _
  rw [Homeomorph.symm_apply_apply, TauCeti.totalSpaceModelFiberHomeomorph_apply]

/-- `circleBundleDiffeomorph` sends a frame `φ` of `V x` to the unit vector `φ 1`. -/
@[simp]
theorem coe_circleBundleDiffeomorph_homeomorph (hn : 1 ≤ n)
    (p : TotalSpace Circle (Fiber ℂ F V ℂ)) :
    (circleBundleDiffeomorph I hn (ManifoldTotalSpace.homeomorph _ _ p)).val =
      ⟨p.proj, p.snd.frame 1⟩ := by
  rw [circleBundleDiffeomorph_homeomorph, circleBundleHomeomorph_apply]

/-- The inverse of `circleBundleDiffeomorph` sends a unit vector `p` to the frame
`circleBundleHomeomorph.symm p`, read in `TauCeti.ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)`. -/
@[simp]
theorem circleBundleDiffeomorph_symm_apply (hn : 1 ≤ n) :
    letI := UnitVectors.levelSetChartedSpace (F := F) (V := V) I hn
    ∀ p : UnitVectors F V,
      (circleBundleDiffeomorph I hn).symm p = ManifoldTotalSpace.homeomorph _ _
        ⟨(circleBundleHomeomorph.symm p).proj, (circleBundleHomeomorph.symm p).snd⟩ := by
  let := UnitVectors.levelSetChartedSpace (F := F) (V := V) I hn
  intro p
  rw [← (circleBundleDiffeomorph I hn).symm_apply_apply (ManifoldTotalSpace.homeomorph _ _ _),
    circleBundleDiffeomorph_homeomorph]
  exact congrArg _ (circleBundleHomeomorph.apply_symm_apply p).symm

/-- **`circleBundleDiffeomorph` is `Circle`-equivariant**, fibre by fibre: it turns the right action
of `Circle` on the frames of `V x` into its action on unit vectors. -/
theorem circleBundleDiffeomorph_op_smul (hn : 1 ≤ n) (z : Circle) {x : B} (φ : Fiber ℂ F V ℂ x) :
    circleBundleDiffeomorph I hn (ManifoldTotalSpace.homeomorph _ _ ⟨x, op z • φ⟩) =
      z • circleBundleDiffeomorph I hn (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ⟩) := by
  rw [circleBundleDiffeomorph_homeomorph, circleBundleDiffeomorph_homeomorph]
  exact circleBundleHomeomorph_op_circle_smul z φ

end SymplecticGeometry.Bundle

end Smooth

/-! ### Smooth Hermitian metrics -/

section Metric

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  {n : ℕ∞ω}

attribute [local instance] finrank_real_complex_fact'

open scoped VectorBundle.ComplexToReal Module.ComplexToReal

variable [ContMDiffVectorBundle n F V I] (g : ContMDiffRiemannianMetric I n F V)
  (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)

namespace SymplecticGeometry.Bundle

open scoped ContMDiffHermitianMetric in
/- With the class installed by one `let`, the fibres get their Hermitian products and norms. -/
example (x : B) (v w : V x) : True := by
  let : ContMDiffHermitianMetric I n F V := ⟨g, hI⟩
  have : ⟪v, w⟫_ℂ = (g.inner x v w : ℂ) + Complex.I * (g.inner x (Complex.I • v) w : ℂ) :=
    ContMDiffHermitianMetric.inner_eq x v w
  have : ⟪v, w⟫_ℝ = g.inner x v w := ContMDiffHermitianMetric.real_inner_eq x v w
  have : ‖v‖ ^ 2 = g.inner x v v := ContMDiffHermitianMetric.norm_sq_eq x v
  trivial

variable [Fact (finrank ℂ F = 1)]

namespace ContMDiffHermitianMetric

/- The exponent `m` is separate from `n`, which the metric fixes, so that a search for a `C^m`
structure, such as the `C^1` manifold structure of the total space, applies this instance once.
With the conclusion at `n`, the search tries it at each exponent between `m` and `n`, and each
failure unfolds the fibre inner products of two metrics; that exceeds the default limits. -/
/-- The unitary frames of a `C^n` Hermitian line bundle form a `C^m` principal `Circle`-bundle
for every `m ≤ n`: `contMDiffFiberBundle_circleFiber` at the instances of the class. -/
scoped instance contMDiffFiberBundle {m : ℕ∞ω} [ContMDiffHermitianMetric I n F V]
    [IsManifold I n B] [hm : Fact (m ≤ n)] :
    ContMDiffFiberBundle m Circle (Fiber ℂ F V ℂ) I (𝓡 1) :=
  haveI := contMDiffFiberBundle_circleFiber (I := I) (n := n) (F := F) (V := V)
  ContMDiffFiberBundle.of_le hm.out

end ContMDiffHermitianMetric

open scoped ContMDiffHermitianMetric in
/- Under a `C^∞` metric installed by one `let`, instance search finds the `C^1` manifold
structure of the total space of the circle bundle, which curvatures of connection forms need. -/
example [IsManifold I ∞ B] [ContMDiffVectorBundle ∞ F V I]
    (g : ContMDiffRiemannianMetric I ∞ F V)
    (hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) : True := by
  let : ContMDiffHermitianMetric I ∞ F V := ⟨g, hI⟩
  have : IsManifold (I.prod (𝓡 1)) 1 (ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)) :=
    inferInstance
  trivial

end SymplecticGeometry.Bundle

end Metric

end
