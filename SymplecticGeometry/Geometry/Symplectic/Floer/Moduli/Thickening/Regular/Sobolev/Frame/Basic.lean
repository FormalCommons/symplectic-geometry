/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ContinuousLinearMapAt
import SymplecticGeometry.Topology.VectorBundle.Frame
import TauCeti.Topology.FiberBundle.Separation

/-!
# Frames along the cylinders of a thickened Floer trajectory

To compare the linearized operator of a thickened Floer trajectory `x` with an operator on
weighted Sobolev spaces of maps into a fixed space, the tangent vectors of `M` along each cylinder
of `x` are read in a frame. This file defines these frames.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.CylinderFrame x i F`: a frame along the cylinder
  `i` of `x`, a smooth family of invertible real-linear maps `Φ z : F → T_(x.cylinderMap i z) M`
  of period one in `t`, carrying `Complex.I` to the structure of the flow line `x.flowLine i`,
  carrying `Im ⟪·, ·⟫` to `ω` near both ends, and tending at both ends to loops of unitary frames
  (`SymplecticGeometry.IsUnitaryLoopFrame`) along the periodic orbits of the ends. The
  convergence at an end is that of the points `(x.cylinderMap i z, Φ z v)` of the tangent bundle,
  for each `v`, in `C¹` in the charts of the tangent bundle
  (`SymplecticGeometry.Floer.TendstoLoopC1` for the model `I.tangent`); it includes the
  convergence of the base points to the orbit.
* `CylinderFrame.limitFrameAtBot` and `CylinderFrame.limitFrameAtTop`: these loops of unitary
  frames.

## Main results

* `CylinderFrame.ext`: a frame is determined by its values.
* `CylinderFrame.eventually_isSymplecticFrame`: for every `R` large enough, a frame is a
  symplectic frame, in the sense of Tau Ceti's `TauCeti.SmoothTwoForm.IsSymplecticFrame`, on
  `R ≤ |s|`.
* `CylinderFrame.isUnitaryLoopFrame_limitFrameAtBot`,
  `CylinderFrame.tendstoLoopC1_limitFrameAtBot` and their versions at `+∞`: the limits are
  loops of unitary frames, and the frame tends to them.
* `CylinderFrame.limitFrameAtBot_eq`, `CylinderFrame.limitFrameAtTop_eq`: the limits are the
  only continuous loops to which the frame tends.
* `CylinderFrame.finrank_real_eq`: a frame exists only when `dim_ℝ T M = 2 dim_ℂ F`; and
  `CylinderFrame.finiteDimensional`, `CylinderFrame.finiteDimensional_complex`: `F` is then
  finite-dimensional over `ℝ` and over `ℂ`.
* `CylinderFrame.contMDiff_totalSpace_mk_toEquiv_apply`: a frame is smooth into the tangent
  bundle jointly in the point and the vector.
* `CylinderFrame.continuous_toEquiv_symm_apply`: a vector field along the cylinder that is
  continuous into the tangent bundle has continuous coordinates `(Φ z)⁻¹ (V z)` in a frame,
  although the values `Φ z` themselves are only compared through a trivialization of `TM`;
  `CylinderFrame.contDiff_toEquiv_symm_apply` is the same for `C^n` vector fields, and
  `CylinderFrame.contDiff_inverse_apply` states it with `(Φ z).inverse`.
* `CylinderFrame.contDiff_exp_smul_inverse`: for a smooth weight `κ`, a smooth vector field has
  smooth weighted coordinates `e^{κ(s)} (Φ z)⁻¹ (V z)`; conversely,
  `CylinderFrame.contMDiff_totalSpace_mk_apply`: smooth coordinates `v` give the smooth vector
  field `z ↦ Φ z (v z)`.
* `CylinderFrame.differentiableAt_sectionCoord_fst`,
  `CylinderFrame.differentiableAt_sectionCoord_snd`:
  on a fixed vector, the coordinate readings of a frame along the two coordinate lines through a
  point are differentiable.

The condition near the ends asks for some `R` and holds for every larger one, so it can be
combined with the facts that the structure of the flow line is that of a vertex, and compatible
with `ω`, for `|s|` large (`JHSimplex.eventually_J_eq`, `JHSimplex.compatible`). Since the
conditions at the ends are propositions, a frame is determined by its values (`CylinderFrame.ext`).

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (unitary trivializations
  along Floer cylinders and their asymptotic orbits).
-/

public noncomputable section

open TauCeti TauCeti.Manifold Filter
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

namespace Floer

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

variable (x : ThickenedTrajectory σ p q β h 𝔰 A) (i : Fin (x.domain.length + 1))
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **A frame along a cylinder of a thickened trajectory**, read in a complex inner product space
`F`: a family of invertible real-linear maps `Φ z : F → T_(x.cylinderMap i z) M`, for `z = (s, t)`,
which

* is smooth as a map into the tangent bundle on each vector,
* has period one in `t`,
* carries multiplication by `Complex.I` to the almost complex structure of the flow line
  `x.flowLine i` at the time `s`,
* carries the symplectic form `Im ⟪·, ·⟫` of `F` to `ω` for `R ≤ |s|`, for some `R`, in the
  sense of Tau Ceti's `TauCeti.SmoothTwoForm.IsSymplecticFrame`,
* tends at `-∞` and at `+∞` to loops `ψ` of unitary frames (`IsUnitaryLoopFrame`) along the
  periodic orbits `γ` at the two ends of the cylinder, for the almost complex structures of their
  vertices: for each `v`, the points `(x.cylinderMap i z, Φ z v)` of the tangent bundle converge
  to the loop `t ↦ (γ t, ψ t v)` in `C¹` in the charts of the tangent bundle (`TendstoLoopC1`).

Such a frame forces `dim_ℝ T M = 2 dim_ℂ F` (`CylinderFrame.finrank_real_eq`). -/
structure CylinderFrame where
  /-- The linear maps of the frame, at the points of coordinates `(s, t)` of the cylinder. -/
  toFun : ℝ × ℝ → F →L[ℝ] E
  isInvertible' (z : ℝ × ℝ) : (toFun z).IsInvertible
  contMDiff' (v : F) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
    fun z ↦ (⟨x.cylinderMap i z, toFun z v⟩ : TangentBundle I M)
  apply_add_one' (s t : ℝ) : toFun (s, t + 1) = toFun (s, t)
  apply_I_smul' (z : ℝ × ℝ) (v : F) : toFun z (Complex.I • v) =
    σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (toFun z v)
  exists_isSymplecticFrame' : ∃ R : ℝ, SmoothTwoForm.IsSymplecticFrame ω
    (imInnerSymplecticForm F) (fun z : {z : ℝ × ℝ // R ≤ |z.1|} ↦ x.cylinderMap i z)
    fun z ↦ (isInvertible' z).toContinuousLinearEquiv
  exists_tendsto_atBot' : ∃ ψ : ℝ → F →L[ℝ] E,
    IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val ψ ∧
      ∀ v : F, TendstoLoopC1 I.tangent
        (fun z ↦ (⟨x.cylinderMap i z, toFun z v⟩ : TangentBundle I M))
        (fun t ↦ ⟨(x.orbit i.castSucc).2.val t, ψ t v⟩) atBot
  exists_tendsto_atTop' : ∃ ψ : ℝ → F →L[ℝ] E,
    IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val ψ ∧
      ∀ v : F, TendstoLoopC1 I.tangent
        (fun z ↦ (⟨x.cylinderMap i z, toFun z v⟩ : TangentBundle I M))
        (fun t ↦ ⟨(x.orbit i.succ).2.val t, ψ t v⟩) atTop

namespace CylinderFrame

variable {x i F}

instance : FunLike (x.CylinderFrame i F) (ℝ × ℝ) (F →L[ℝ] E) where
  coe := toFun
  coe_injective Φ Ψ h := by
    cases Φ
    cases Ψ
    congr

variable (Φ : x.CylinderFrame i F)

@[simp]
theorem toFun_eq_coe : Φ.toFun = ⇑Φ :=
  rfl

@[simp]
theorem coe_mk (f : ℝ × ℝ → F →L[ℝ] E) (h₁ h₂ h₃ h₄ h₅ h₆ h₇) :
    ⇑(⟨f, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ : x.CylinderFrame i F) = f :=
  rfl

/-- A frame along a cylinder is determined by its values. -/
@[ext]
theorem ext {Φ Ψ : x.CylinderFrame i F} (h : ∀ z, Φ z = Ψ z) : Φ = Ψ :=
  DFunLike.ext _ _ h

/-- A frame is invertible at every point. -/
theorem isInvertible (z : ℝ × ℝ) : (Φ z).IsInvertible := by
  rw [← toFun_eq_coe]
  exact Φ.isInvertible' z

/-- A frame is smooth as a map into the tangent bundle on each vector. The base points are
written `x.u (x.domain.cylinderPoint i z)` rather than `x.cylinderMap i z`, as in the vector
fields along the cylinder that are built from `x` and that the frame reads. -/
theorem contMDiff (v : F) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
    fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z v⟩ : TangentBundle I M) := by
  rw [← toFun_eq_coe]
  -- The field is stated over `x.cylinderMap i z`, which is exposed and unfolds to this form.
  exact Φ.contMDiff' v

/-- A frame has period one in `t`. -/
@[simp]
theorem apply_add_one (s t : ℝ) : Φ (s, t + 1) = Φ (s, t) := by
  rw [← toFun_eq_coe]
  exact Φ.apply_add_one' s t

/-- A frame carries multiplication by `Complex.I` to the almost complex structure of the flow
line of the cylinder. -/
theorem apply_I_smul (z : ℝ × ℝ) (v : F) : Φ z (Complex.I • v) =
    σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (Φ z v) := by
  rw [← toFun_eq_coe]
  exact Φ.apply_I_smul' z v

/-- The value of a frame at a point, as a continuous linear equivalence. -/
def toEquiv (z : ℝ × ℝ) : F ≃L[ℝ] E :=
  (Φ.isInvertible z).toContinuousLinearEquiv

@[simp]
theorem coe_toEquiv (z : ℝ × ℝ) : (Φ.toEquiv z : F →L[ℝ] E) = Φ z :=
  (Φ.isInvertible z).coe_toContinuousLinearEquiv

@[simp]
theorem toEquiv_apply (z : ℝ × ℝ) (v : F) : Φ.toEquiv z v = Φ z v :=
  (Φ.isInvertible z).toContinuousLinearEquiv_apply v

/-- The value of a frame as an equivalence carries multiplication by `Complex.I` to the almost
complex structure of the flow line of the cylinder. -/
theorem toEquiv_apply_I_smul (z : ℝ × ℝ) (v : F) : Φ.toEquiv z (Complex.I • v) =
    σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (Φ.toEquiv z v) := by
  rw [toEquiv_apply, toEquiv_apply]
  exact Φ.apply_I_smul z v

/-- The value of a frame as a continuous linear equivalence has period one in `t`. -/
@[simp]
theorem toEquiv_add_one (s t : ℝ) : Φ.toEquiv (s, t + 1) = Φ.toEquiv (s, t) :=
  ContinuousLinearEquiv.ext <| funext fun v ↦ by rw [toEquiv_apply, toEquiv_apply, apply_add_one]

/-- A frame at `z` undoes the inverse of its value at `z`. -/
@[simp]
theorem apply_toEquiv_symm_apply (z : ℝ × ℝ) (y : E) : Φ z ((Φ.toEquiv z).symm y) = y := by
  rw [← toEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse of the value of a frame at `z` is the inverse of the equivalence `Φ.toEquiv z`. -/
theorem inverse_apply (z : ℝ × ℝ) (y : E) : (Φ z).inverse y = (Φ.toEquiv z).symm y := by
  rw [← coe_toEquiv, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]

/-- **A frame is symplectic near the ends**: for every `R` large enough, on `R ≤ |s|` it carries
`Im ⟪·, ·⟫` to `ω`, as a symplectic frame along the map. -/
theorem eventually_isSymplecticFrame : ∀ᶠ R in atTop,
    SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F)
      (fun z : {z : ℝ × ℝ // R ≤ |z.1|} ↦ x.cylinderMap i z) fun z ↦ Φ.toEquiv z := by
  obtain ⟨R₀, hR₀⟩ := Φ.exists_isSymplecticFrame'
  filter_upwards [eventually_ge_atTop R₀] with R hR
  -- `Φ.toEquiv z` is the field's equivalence: `⇑Φ` unfolds to `Φ.toFun`.
  exact hR₀.comp (g := fun z : {z : ℝ × ℝ // R ≤ |z.1|} ↦ ⟨z.val, hR.trans z.property⟩)
    (continuous_subtypeVal.subtype_mk _)

/-- A frame exists only when the real dimension of `M` is twice the complex dimension of
`F`. -/
theorem finrank_real_eq (Φ : x.CylinderFrame i F) :
    Module.finrank ℝ E = 2 * Module.finrank ℂ F := by
  rw [← (Φ.toEquiv 0).toLinearEquiv.finrank_eq, finrank_real_of_complex]

/-- The space in which a frame is read is finite-dimensional over `ℝ`, since each value of the
frame is an isomorphism onto `E`. -/
theorem finiteDimensional (Φ : x.CylinderFrame i F) : FiniteDimensional ℝ F :=
  (Φ.toEquiv 0).symm.toLinearEquiv.finiteDimensional

/-- The space in which a frame is read is finite-dimensional over `ℂ`, since it is so over `ℝ`
(`CylinderFrame.finiteDimensional`). -/
theorem finiteDimensional_complex (Φ : x.CylinderFrame i F) : FiniteDimensional ℂ F :=
  have := Φ.finiteDimensional
  .of_restrictScalars_finite ℝ ℂ F

/-- A frame is smooth as a map into the tangent bundle jointly in the point and the vector:
`(z, v) ↦ (x.cylinderMap i z, Φ.toEquiv z v)` is smooth. -/
theorem contMDiff_totalSpace_mk_toEquiv_apply :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (⟨x.cylinderMap i p.1, Φ.toEquiv p.1 p.2⟩ : TangentBundle I M) := by
  have := Φ.finiteDimensional
  simp only [toEquiv_apply]
  rw [← toFun_eq_coe]
  exact Bundle.contMDiff_totalSpace_mk_apply_of_contMDiff (IB := I) (F := E)
    (V := TangentSpace I) (G := F) (f := x.cylinderMap i) (L := Φ.toFun) Φ.contMDiff'

/-- **A frame reads continuous vector fields continuously.** For a vector field `V` along the
cylinder, continuous as a map into the tangent bundle, the coordinates `(Φ z)⁻¹ (V z) ∈ F` of `V`
in the frame are continuous in `z`. -/
theorem continuous_toEquiv_symm_apply
    {V : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hV : Continuous fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), V z⟩ : TangentBundle I M)) :
    Continuous fun z ↦ (Φ.toEquiv z).symm (V z) := by
  have := Φ.finiteDimensional
  refine continuous_iff_continuousAt.2 fun z₀ ↦ Bundle.continuousAt_continuousLinearEquiv_symm_apply
    (F := E) (A := Φ.toEquiv) (fun v ↦ ?_) hV.continuousAt
  -- `Φ.toEquiv z v` is `Φ z v`, with the fibre written `TangentSpace I _` rather than `E`.
  exact (Φ.contMDiff v).continuous.continuousAt.congr
    (.of_forall fun z ↦ congrArg (Bundle.TotalSpace.mk _) (Φ.toEquiv_apply z v).symm)

/-- **A frame reads smooth vector fields smoothly.** For a vector field `V` along the cylinder
that is `C^n` as a map into the tangent bundle, for some `n ≤ ∞`, the coordinates
`(Φ z)⁻¹ (V z) ∈ F` of `V` in the frame are `C^n` in `z`. -/
theorem contDiff_toEquiv_symm_apply {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞))
    {V : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent n
      fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), V z⟩ : TangentBundle I M)) :
    ContDiff ℝ n fun z ↦ (Φ.toEquiv z).symm (V z) := by
  have := Φ.finiteDimensional
  refine contDiff_iff_contDiffAt.2 fun z₀ ↦
    Bundle.contDiffAt_continuousLinearEquiv_symm_apply_of_contMDiffAt (F := E) (IB := I)
      (A := Φ.toEquiv) (fun v ↦ ?_) (hV z₀)
  -- `Φ.toEquiv z v` is `Φ z v`, with the fibre written `TangentSpace I _` rather than `E`.
  exact ((Φ.contMDiff v).of_le hn z₀).congr_of_eventuallyEq
    (.of_forall fun z ↦ congrArg (Bundle.TotalSpace.mk _) (Φ.toEquiv_apply z v))

/-- `CylinderFrame.contDiff_toEquiv_symm_apply` written with `(Φ z).inverse`: for a vector field
`V` along the cylinder that is `C^n` as a map into the tangent bundle, for some `n ≤ ∞`, the
coordinates `z ↦ (Φ z).inverse (V z)` of `V` in the frame are `C^n`. -/
theorem contDiff_inverse_apply {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞))
    {V : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent n
      fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), V z⟩ : TangentBundle I M)) :
    ContDiff ℝ n fun z ↦ (Φ z).inverse (V z) := by
  convert Φ.contDiff_toEquiv_symm_apply hn hV using 2 with z
  exact Φ.inverse_apply z _

/-- **Weighted coordinates of a smooth vector field are smooth.** For a smooth weight `κ` and a
vector field `V` along the cylinder that is smooth as a map into the tangent bundle, the weighted
coordinates `z ↦ e^{κ(s)} (Φ z)⁻¹ (V z)` of `V` in the frame are smooth. -/
theorem contDiff_exp_smul_inverse {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    {V : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), V z⟩ : TangentBundle I M)) :
    ContDiff ℝ (⊤ : ℕ∞) fun z ↦ Real.exp (κ z.1) • (Φ z).inverse (V z) :=
  (Real.contDiff_exp.comp (hκ.comp contDiff_fst)).smul (Φ.contDiff_inverse_apply le_rfl hV)

/-- **A frame turns smooth coordinates into smooth vector fields.** For a smooth map
`v : ℝ × ℝ → F`, the vector field `z ↦ Φ z (v z)` along the cylinder is smooth as a map into the
tangent bundle. -/
theorem contMDiff_totalSpace_mk_apply {v : ℝ × ℝ → F} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z (v z)⟩ : TangentBundle I M) :=
  (Φ.contMDiff_totalSpace_mk_toEquiv_apply.comp (contMDiff_id.prodMk hv.contMDiff)).congr
    fun z ↦ by rw [Function.comp_apply, toEquiv_apply, x.cylinderMap_apply, id_eq]

/-- **A frame turns continuous coordinates into continuous vector fields.** For a continuous map
`v : ℝ × ℝ → F`, the vector field `z ↦ Φ z (v z)` along the cylinder is continuous as a map into
the tangent bundle. -/
theorem continuous_totalSpace_mk_apply {v : ℝ × ℝ → F} (hv : Continuous v) :
    Continuous
      fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z (v z)⟩ : TangentBundle I M) :=
  (Φ.contMDiff_totalSpace_mk_toEquiv_apply.continuous.comp (continuous_id.prodMk hv)).congr
    fun z ↦ by rw [Function.comp_apply, toEquiv_apply, x.cylinderMap_apply, id_eq]

/-- Along the line of fixed `t` through `z`, a frame applied to a fixed vector has differentiable
coordinate readings in the trivialization of the tangent bundle at `x.u` of the point `z`. -/
theorem differentiableAt_sectionCoord_fst (v : F) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (V := TangentSpace I)
      (fun s ↦ x.cylinderMap i (s, z.2)) (fun s ↦ Φ (s, z.2) v)
      (x.u (x.domain.cylinderPoint i z))) z.1 := by
  have h := ((Φ.contMDiff v).comp
    (contDiff_id.prodMk (contDiff_const (c := z.2))).contMDiff).mdifferentiableAt (x := z.1)
      (by simp)
  simp only [Function.comp_def, id_eq] at h
  exact differentiableAt_sectionCoord _ _ h (FiberBundle.mem_baseSet_trivializationAt' _)

/-- Along the line of fixed `s` through `z`, a frame applied to a fixed vector has differentiable
coordinate readings in the trivialization of the tangent bundle at `x.u` of the point `z`. -/
theorem differentiableAt_sectionCoord_snd (v : F) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (V := TangentSpace I)
      (fun t ↦ x.cylinderMap i (z.1, t)) (fun t ↦ Φ (z.1, t) v)
      (x.u (x.domain.cylinderPoint i z))) z.2 := by
  have h := ((Φ.contMDiff v).comp
    ((contDiff_const (c := z.1)).prodMk contDiff_id).contMDiff).mdifferentiableAt (x := z.2)
      (by simp)
  simp only [Function.comp_def, id_eq] at h
  exact differentiableAt_sectionCoord _ _ h (FiberBundle.mem_baseSet_trivializationAt' _)

/-! ### The limits at the ends -/

/-- The loop of unitary frames along the periodic orbit at the end `-∞` of the cylinder to which
a frame tends. -/
def limitFrameAtBot : ℝ → F →L[ℝ] E :=
  Φ.exists_tendsto_atBot'.choose

/-- The loop of unitary frames along the periodic orbit at the end `+∞` of the cylinder to which
a frame tends. -/
def limitFrameAtTop : ℝ → F →L[ℝ] E :=
  Φ.exists_tendsto_atTop'.choose

/-- The limit of a frame at `-∞` is a loop of unitary frames along the orbit at that end, for the
almost complex structure of its vertex. -/
theorem isUnitaryLoopFrame_limitFrameAtBot :
    IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val
      Φ.limitFrameAtBot :=
  Φ.exists_tendsto_atBot'.choose_spec.1

/-- The limit of a frame at `+∞` is a loop of unitary frames along the orbit at that end, for the
almost complex structure of its vertex. -/
theorem isUnitaryLoopFrame_limitFrameAtTop :
    IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val
      Φ.limitFrameAtTop :=
  Φ.exists_tendsto_atTop'.choose_spec.1

/-- A frame tends at `-∞` to its limit loop of frames: on each vector, in `C¹` in the charts of
the tangent bundle, locally uniformly in `t`. -/
theorem tendstoLoopC1_limitFrameAtBot (v : F) :
    TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z v⟩ : TangentBundle I M))
      (fun t ↦ ⟨(x.orbit i.castSucc).2.val t, Φ.limitFrameAtBot t v⟩) atBot := by
  rw [← toFun_eq_coe]
  -- The field is stated over `x.cylinderMap i z`, which is exposed and unfolds to this form.
  exact Φ.exists_tendsto_atBot'.choose_spec.2 v

/-- A frame tends at `+∞` to its limit loop of frames: on each vector, in `C¹` in the charts of
the tangent bundle, locally uniformly in `t`. -/
theorem tendstoLoopC1_limitFrameAtTop (v : F) :
    TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z v⟩ : TangentBundle I M))
      (fun t ↦ ⟨(x.orbit i.succ).2.val t, Φ.limitFrameAtTop t v⟩) atTop := by
  rw [← toFun_eq_coe]
  -- The field is stated over `x.cylinderMap i z`, which is exposed and unfolds to this form.
  exact Φ.exists_tendsto_atTop'.choose_spec.2 v

/-- **The limit of a frame at `-∞` is unique**: it is every family `ψ` along the orbit at that
end, continuous into the tangent bundle on each vector, to which the frame tends. A loop of
unitary frames is such a family (`IsUnitaryLoopFrame.continuous`). -/
theorem limitFrameAtBot_eq {ψ : ℝ → F →L[ℝ] E}
    (hψ : ∀ v : F, Continuous fun t ↦
      (⟨(x.orbit i.castSucc).2.val t, ψ t v⟩ : TangentBundle I M))
    (h : ∀ v : F, TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z v⟩ : TangentBundle I M))
      (fun t ↦ ⟨(x.orbit i.castSucc).2.val t, ψ t v⟩) atBot) :
    Φ.limitFrameAtBot = ψ := by
  funext t
  ext v
  exact Bundle.TotalSpace.mk_inj.1 (congrFun ((Φ.tendstoLoopC1_limitFrameAtBot v).unique (h v)
    (Φ.isUnitaryLoopFrame_limitFrameAtBot.continuous v) (hψ v)) t)

/-- **The limit of a frame at `+∞` is unique**: it is every family `ψ` along the orbit at that
end, continuous into the tangent bundle on each vector, to which the frame tends. A loop of
unitary frames is such a family (`IsUnitaryLoopFrame.continuous`). -/
theorem limitFrameAtTop_eq {ψ : ℝ → F →L[ℝ] E}
    (hψ : ∀ v : F, Continuous fun t ↦
      (⟨(x.orbit i.succ).2.val t, ψ t v⟩ : TangentBundle I M))
    (h : ∀ v : F, TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z v⟩ : TangentBundle I M))
      (fun t ↦ ⟨(x.orbit i.succ).2.val t, ψ t v⟩) atTop) :
    Φ.limitFrameAtTop = ψ := by
  funext t
  ext v
  exact Bundle.TotalSpace.mk_inj.1 (congrFun ((Φ.tendstoLoopC1_limitFrameAtTop v).unique (h v)
    (Φ.isUnitaryLoopFrame_limitFrameAtTop.continuous v) (hψ v)) t)

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
