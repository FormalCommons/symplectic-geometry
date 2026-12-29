/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Loop
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import SymplecticGeometry.Geometry.Symplectic.Floer.CovariantLinearization.TendstoLoop
import SymplecticGeometry.Geometry.Symplectic.Floer.Sobolev.Stationary
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Ends
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Stationary
import SymplecticGeometry.Order.Filter.AtTopBot.Prod
import SymplecticGeometry.Topology.Algebra.Periodic
import SymplecticGeometry.Topology.Separation.Regular
import SymplecticGeometry.Topology.VectorBundle.Frame
import SymplecticGeometry.Topology.VectorBundle.Tendsto

/-!
# The limits of the coefficient field of a cylinder frame at the ends

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
`x`, tending at `±∞` to the loops of unitary frames `ψ = Φ.limitFrameAtBot`,
`ψ = Φ.limitFrameAtTop` along the periodic orbits `γ` of the ends, with limit loops
`T = Φ.limitLoopAtBot`, `T = Φ.limitLoopAtTop`. This file shows that, for a continuous
torsion-free connection, the coefficient of order zero `CylinderFrame.zeroOrderCoeff Φ cov` tends
at each end, jointly as `s → ±∞` and `t → t₀`, to the term of order zero `a ↦ -(i • T_t₀ a)` of the
stationary operator `∂ₛ + i (∂ₜ - T_t)`, in the operator norm. So the coefficient field
`CylinderFrame.frameCoeffOf Φ cov` tends to Tau Ceti's stationary field
`TauCeti.Floer.stationaryJetCoeff` of the loop `T`, for multiplication by `i` on `F`. It also
shows that a vector field along the cylinder that tends to the zero section of `TM` as
`|s| → ∞`, and whose coordinates in the frame have period one in `t`, has coordinates that tend
to `0` as `|s| → ∞`, uniformly in `t`: at each time the joint limit above applies with `w = 0`,
and compactness of `[0, 1]` makes the limit uniform
(`Function.Periodic.tendsto_prod_top_of_forall_mem_Icc`). Conversely, coordinates of period one in
`t` that tend to `0` as `|s| → ∞` give a vector field that tends to the zero section: the
vectors `Φ z w` tend to those of the limit frame jointly in `w` and `z`
(`Bundle.tendsto_prod_mk_apply_of_forall_tendsto`).

Both ends are proved at once, along a filter `l` on `s` (`CylinderFrame.tendsto_toEquiv_symm_apply`,
`CylinderFrame.tendsto_zeroOrderCoeff`), from the three facts that each end supplies: the `C¹`
convergence of the frame to a loop of unitary frames along `l`, the eventual agreement of the
coefficient of order zero with that of the vertex data, and the value of the linearization at the
stationary cylinder in the limit frame.

## Main results

* `CylinderFrame.tendsto_toEquiv_symm_apply_atBot`,
  `CylinderFrame.tendsto_toEquiv_symm_apply_atTop`:
  a vector field along the cylinder that tends in `TM` to `ψ t₀ w` has coordinates in the frame
  that tend to `w`.
* `CylinderFrame.tendsto_toEquiv_symm_apply_zero`: a vector field along the cylinder that tends
  to the zero section of `TM` as `|s| → ∞` has coordinates in the frame that tend to `0`.
* `CylinderFrame.tendsto_totalSpace_mk_apply_zero`: the converse; if `v : ℝ × ℝ → F` has period
  one in `t` and tends to `0` as `|s| → ∞`, the vector field `z ↦ Φ z (v z)` tends to the zero
  section of `TM`.
* `CylinderFrame.tendsto_zeroOrderCoeff_atBot`, `CylinderFrame.tendsto_zeroOrderCoeff_atTop`: the
  limits of the coefficient of order zero.
* `CylinderFrame.tendsto_frameCoeffOf_atBot`, `CylinderFrame.tendsto_frameCoeffOf_atTop`,
  `CylinderFrame.tendsto_frameCoeff_atBot`, `CylinderFrame.tendsto_frameCoeff_atTop`: the limits
  of the coefficient field.

## Proof

Near the end, the coefficient of order zero is Tau Ceti's coefficient
`TauCeti.SmoothTwoForm.floerFrameCoeff` in the frame of the covariant linearization of the Floer
operator for the data of the vertex of that end, since on each `a : F` both are the reading in
the frame of that linearization applied to `w ↦ Φ w a`
(`CylinderFrame.eventually_zeroOrderCoeff_eq_atTop`). Since the vectors `Φ z a` tend to `ψ t a`
in `C¹` (`CylinderFrame.tendstoLoopC1_limitFrameAtTop`), that covariant linearization tends in
`TM` to the one at the stationary cylinder over `γ`, applied to `(s, t) ↦ ψ t a`
(`Floer.TendstoLoopC1.tendsto_floerLinearization`), which is
`ψ t₀ (-(i • T_t₀ a))` (`CylinderFrame.floerLinearization_limitFrameAtTop`). Since the frames
`Φ z` tend to the invertible `ψ t₀` on each vector, Tau Ceti's
`TauCeti.SmoothTwoForm.tendsto_floerFrameCoeff_of_tendsto_floerLinearization` turns this into
convergence of the coefficient to `a ↦ -(i • T_t₀ a)` in the operator norm. The coefficient field
is then read with `TauCeti.Floer.stationaryJetCoeff_ofComplexModule`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator
  of a Floer cylinder tends at its ends to that of the stationary cylinders over the orbits).
-/

public section

open CovariantDerivative Filter TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A} {i : Fin (x.domain.length + 1)}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace CylinderFrame

variable (Φ : x.CylinderFrame i F)

/-! ### Coordinates in the frame near the ends -/

/-- **Coordinates in a frame that tends to a loop of frames.** Let the frame `Φ` tend in `C¹`,
along a filter `l` on `s` and on each vector, to a loop of unitary frames `ψ` along a loop `γ`.
If a vector field `V` along the cylinder tends in the tangent bundle to `ψ t₀ w`, jointly as
`s` runs along `l` and `t → t₀`, then its coordinates `(Φ z)⁻¹ (V z)` in the frame tend to `w`. -/
theorem tendsto_toEquiv_symm_apply {l : Filter ℝ} {J : SmoothAlmostComplexStructure I M}
    {γ : ℝ → M} {ψ : ℝ → F →L[ℝ] E} (hψ : IsUnitaryLoopFrame ω J γ ψ)
    (hl : ∀ a, TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z a⟩ : TangentBundle I M))
      (fun t ↦ ⟨γ t, ψ t a⟩) l)
    {V : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    {t₀ : ℝ} {w : F}
    (hV : Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), V z⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t₀) (𝓝 ⟨γ t₀, ψ t₀ w⟩)) :
    Tendsto (fun z ↦ (Φ.toEquiv z).symm (V z)) (l ×ˢ 𝓝 t₀) (𝓝 w) := by
  have := Φ.finiteDimensional
  have hψ₀ := hψ.isInvertible t₀
  have hA (v : F) : Tendsto
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ.toEquiv z v⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 t₀) (𝓝 ⟨γ t₀, hψ₀.toContinuousLinearEquiv v⟩) := by
    rw [hψ₀.toContinuousLinearEquiv_apply]
    have h := (hl v).tendsto (t₀ := t₀) (hψ.continuous v).continuousAt
    -- `Φ.toEquiv z v` is `Φ z v`, with the fibre written `TangentSpace I _` rather than `E`.
    exact h.congr fun z ↦ congrArg (Bundle.TotalSpace.mk _) (Φ.toEquiv_apply z v).symm
  have h := Bundle.tendsto_continuousLinearEquiv_symm_apply hA hV
  rw [← hψ₀.toContinuousLinearEquiv_apply w] at h
  exact h.trans_eq (congrArg 𝓝 (hψ₀.toContinuousLinearEquiv.symm_apply_apply w))

/-- **Coordinates in a frame near `-∞`.** If a vector field `V` along the cylinder tends in the
tangent bundle to `ψ t₀ w`, jointly as `s → -∞` and `t → t₀`, for the limit frame
`ψ = Φ.limitFrameAtBot`, then its coordinates `(Φ z)⁻¹ (V z)` in the frame tend to `w`. -/
theorem tendsto_toEquiv_symm_apply_atBot
    {V : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    {t₀ : ℝ} {w : F}
    (hV : Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), V z⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t₀) (𝓝 ⟨(x.orbit i.castSucc).2.val t₀, Φ.limitFrameAtBot t₀ w⟩)) :
    Tendsto (fun z ↦ (Φ.toEquiv z).symm (V z)) (atBot ×ˢ 𝓝 t₀) (𝓝 w) :=
  Φ.tendsto_toEquiv_symm_apply Φ.isUnitaryLoopFrame_limitFrameAtBot
    Φ.tendstoLoopC1_limitFrameAtBot hV

/-- **Coordinates in a frame near `+∞`.** If a vector field `V` along the cylinder tends in the
tangent bundle to `ψ t₀ w`, jointly as `s → +∞` and `t → t₀`, for the limit frame
`ψ = Φ.limitFrameAtTop`, then its coordinates `(Φ z)⁻¹ (V z)` in the frame tend to `w`. -/
theorem tendsto_toEquiv_symm_apply_atTop
    {V : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    {t₀ : ℝ} {w : F}
    (hV : Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), V z⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t₀) (𝓝 ⟨(x.orbit i.succ).2.val t₀, Φ.limitFrameAtTop t₀ w⟩)) :
    Tendsto (fun z ↦ (Φ.toEquiv z).symm (V z)) (atTop ×ˢ 𝓝 t₀) (𝓝 w) :=
  Φ.tendsto_toEquiv_symm_apply Φ.isUnitaryLoopFrame_limitFrameAtTop
    Φ.tendstoLoopC1_limitFrameAtTop hV

/-- **Coordinates in a frame of a field that tends to the zero section.** Let the frame `Φ` tend
in `C¹`, along a filter `l` on `s` and on each vector, to a loop of unitary frames `ψ` along a
loop `γ`. If a vector field `V` along the cylinder tends to the zero section of `TM` along
`l ×ˢ ⊤`, and its coordinates in the frame have period one in `t`, then these coordinates tend to
`0` along `l ×ˢ ⊤`, that is, uniformly in `t`. -/
theorem tendsto_toEquiv_symm_apply_prod_top {l : Filter ℝ} {J : SmoothAlmostComplexStructure I M}
    {γ : ℝ → M} {ψ : ℝ → F →L[ℝ] E} (hψ : IsUnitaryLoopFrame ω J γ ψ)
    (hl : ∀ a, TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z a⟩ : TangentBundle I M))
      (fun t ↦ ⟨γ t, ψ t a⟩) l)
    {V : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hV : Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), V z⟩ : TangentBundle I M))
      (l ×ˢ ⊤) (𝓝ˢ (Set.range (Bundle.zeroSection E (TangentSpace I)))))
    (hper : ∀ z : ℝ × ℝ,
      (Φ.toEquiv (z.1, z.2 + 1)).symm (V (z.1, z.2 + 1)) = (Φ.toEquiv z).symm (V z)) :
    Tendsto (fun z ↦ (Φ.toEquiv z).symm (V z)) (l ×ˢ ⊤) (𝓝 0) := by
  refine Function.Periodic.tendsto_prod_top_of_forall_mem_Icc one_pos hper fun t₀ _ ↦
    Φ.tendsto_toEquiv_symm_apply hψ hl ?_
  -- The base points tend to `γ t₀`, as those of the vectors `Φ z 0`.
  have hb : Tendsto (fun z ↦ x.u (x.domain.cylinderPoint i z)) (l ×ˢ 𝓝 t₀) (𝓝 (γ t₀)) :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.tendsto.comp
      ((hl 0).tendsto (hψ.continuous 0).continuousAt)
  rw [map_zero]
  exact (tendsto_inf.2 ⟨hV.mono_left (prod_mono le_rfl le_top),
    (tendsto_comap_iff (g := Bundle.TotalSpace.proj)).2 hb⟩).mono_right
    (nhdsSet_range_inf_comap_nhds_le (FiberBundle.continuous_proj E (TangentSpace I))
      (Bundle.Trivialization.continuous_zeroSection ℝ)
      (Bundle.zeroSection_proj E (TangentSpace I)) (γ t₀))

/-- **Coordinates in a frame of a field that tends to the zero section at both ends.** If a vector
field `V` along the cylinder tends to the zero section of `TM` as `|s| → ∞`, and its coordinates
in the frame have period one in `t`, then these coordinates tend to `0` as `|s| → ∞`, uniformly
in `t`. -/
theorem tendsto_toEquiv_symm_apply_zero
    {V : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hV : Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), V z⟩ : TangentBundle I M))
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop)
      (𝓝ˢ (Set.range (Bundle.zeroSection E (TangentSpace I)))))
    (hper : ∀ z : ℝ × ℝ,
      (Φ.toEquiv (z.1, z.2 + 1)).symm (V (z.1, z.2 + 1)) = (Φ.toEquiv z).symm (V z)) :
    Tendsto (fun z ↦ (Φ.toEquiv z).symm (V z)) (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝 0) := by
  rw [comap_abs_fst_atTop] at hV ⊢
  exact (Φ.tendsto_toEquiv_symm_apply_prod_top Φ.isUnitaryLoopFrame_limitFrameAtBot
      Φ.tendstoLoopC1_limitFrameAtBot (hV.mono_left le_sup_left) hper).sup
    (Φ.tendsto_toEquiv_symm_apply_prod_top Φ.isUnitaryLoopFrame_limitFrameAtTop
      Φ.tendstoLoopC1_limitFrameAtTop (hV.mono_left le_sup_right) hper)

/-- **A field with coordinates tending to zero tends to the zero section.** Let the frame `Φ` tend
in `C¹`, along a filter `l` on `s` and on each vector, to a loop of unitary frames `ψ` along a
loop `γ`. If `v : ℝ × ℝ → F` has period one in `t` and tends to `0` along `l ×ˢ ⊤`, then the
vector field `z ↦ Φ z (v z)` along the cylinder tends to the zero section of `TM` along
`l ×ˢ ⊤`. This is the converse of `CylinderFrame.tendsto_toEquiv_symm_apply_prod_top`. -/
theorem tendsto_totalSpace_mk_apply_prod_top {l : Filter ℝ}
    {J : SmoothAlmostComplexStructure I M} {γ : ℝ → M} {ψ : ℝ → F →L[ℝ] E}
    (hψ : IsUnitaryLoopFrame ω J γ ψ)
    (hl : ∀ a, TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z a⟩ : TangentBundle I M))
      (fun t ↦ ⟨γ t, ψ t a⟩) l)
    {v : ℝ × ℝ → F} (hv : Tendsto v (l ×ˢ ⊤) (𝓝 0))
    (hper : ∀ z : ℝ × ℝ, v (z.1, z.2 + 1) = v z) :
    Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z (v z)⟩ : TangentBundle I M))
      (l ×ˢ ⊤) (𝓝ˢ (Set.range (Bundle.zeroSection E (TangentSpace I)))) := by
  have := Φ.finiteDimensional
  refine Function.Periodic.tendsto_prod_top_of_forall_mem_Icc one_pos (fun z ↦ ?_)
    fun t₀ _ ↦ ?_
  · simp only [apply_add_one, hper]
    exact Bundle.TotalSpace.ext (congrArg x.u (x.domain.cylinderPoint_add_one i z.1 z.2)) HEq.rfl
  -- Near `(s, t₀)`, the vectors `Φ z w` tend to `ψ t₀ w` jointly in `w` and `z`.
  have h := (Bundle.tendsto_prod_mk_apply_of_forall_tendsto (F := E) (E := TangentSpace I)
    (b := fun z : ℝ × ℝ ↦ x.u (x.domain.cylinderPoint i z)) (A := fun z ↦ Φ z) (A₀ := ψ t₀)
    (fun a ↦ (hl a).tendsto (t₀ := t₀) (hψ.continuous a).continuousAt) 0).comp
    ((hv.mono_left (prod_mono le_rfl le_top)).prodMk tendsto_id)
  exact h.mono_right (nhds_le_nhdsSet
    ⟨γ t₀, congrArg (Bundle.TotalSpace.mk' E (γ t₀)) (ψ t₀).map_zero.symm⟩)

/-- **A field with coordinates tending to zero at both ends tends to the zero section.** If
`v : ℝ × ℝ → F` has period one in `t` and tends to `0` as `|s| → ∞`, then the vector field
`z ↦ Φ z (v z)` along the cylinder tends to the zero section of `TM` as `|s| → ∞`. This is the
converse of `CylinderFrame.tendsto_toEquiv_symm_apply_zero`. -/
theorem tendsto_totalSpace_mk_apply_zero {v : ℝ × ℝ → F}
    (hv : Tendsto v (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝 0))
    (hper : ∀ z : ℝ × ℝ, v (z.1, z.2 + 1) = v z) :
    Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z (v z)⟩ : TangentBundle I M))
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop)
      (𝓝ˢ (Set.range (Bundle.zeroSection E (TangentSpace I)))) := by
  rw [comap_abs_fst_atTop] at hv ⊢
  exact (Φ.tendsto_totalSpace_mk_apply_prod_top Φ.isUnitaryLoopFrame_limitFrameAtBot
      Φ.tendstoLoopC1_limitFrameAtBot (hv.mono_left le_sup_left) hper).sup
    (Φ.tendsto_totalSpace_mk_apply_prod_top Φ.isUnitaryLoopFrame_limitFrameAtTop
      Φ.tendstoLoopC1_limitFrameAtTop (hv.mono_left le_sup_right) hper)

/-! ### The coefficient of order zero -/

variable (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
  [ContMDiffCovariantDerivative cov 0]

/-- **The coefficient of order zero of a frame that tends to a loop of frames.** Let `v` be a
vertex of the simplex, and let the frame `Φ` tend in `C¹`, along a filter `l` on `s` and on each
vector, to a loop of unitary frames `ψ` along a loop `γ`, for the structure `σ.vertexJ v`.
Suppose that for `s` far out along `l` the coefficient of order zero of `Φ` is the reading in `Φ`
of the covariant linearization for the data `(σ.vertexJ v, -σ.vertexH v)` of the vertex, and that
this linearization at the stationary cylinder over `γ`, applied to `(s, t) ↦ ψ t a`, is
`ψ t₀ (-(i • T a))` at `(0, t₀)`. Then the coefficient of order zero of `Φ` tends, in the
operator norm, jointly as `s` runs along `l` and `t → t₀`, to `a ↦ -(i • T a)`. -/
theorem tendsto_zeroOrderCoeff {l : Filter ℝ} {v : Fin (n + 1)} {γ : ℝ → M}
    {ψ : ℝ → F →L[ℝ] E} (hψ : IsUnitaryLoopFrame ω (σ.vertexJ v) γ ψ)
    (hl : ∀ a, TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z a⟩ : TangentBundle I M))
      (fun t ↦ ⟨γ t, ψ t a⟩) l)
    (heq : ∀ᶠ s in l, ∀ t a, Φ.zeroOrderCoeff cov (s, t) a =
      (Φ.toEquiv (s, t)).symm
        (ω.floerLinearization cov (fun _ y ↦ (σ.vertexJ v).toEndomorphism y) (fun _ _ ↦ 0)
          (fun w ↦ -σ.vertexH v w.2) (x.cylinderMap i)
          (fun w ↦ Φ w a) (s, t)))
    {t₀ : ℝ} {T : F →L[ℝ] F}
    (hstat : ∀ a, ω.floerLinearization cov (fun _ y ↦ (σ.vertexJ v).toEndomorphism y)
        (fun _ _ ↦ 0) (fun w ↦ -σ.vertexH v w.2) (fun w ↦ γ w.2) (fun w ↦ ψ w.2 a) (0, t₀) =
      ψ t₀ (-(Complex.I • T a))) :
    Tendsto (Φ.zeroOrderCoeff cov) (l ×ˢ 𝓝 t₀)
      (𝓝 (-(Complex.I • ContinuousLinearMap.id ℝ F) ∘L T)) := by
  have := Φ.finiteDimensional
  have hD (a : F) := (hl a).tendsto_floerLinearization ω cov (t₀ := t₀)
    (J := fun _ y ↦ (σ.vertexJ v).toEndomorphism y)
    (J' := fun _ y ↦ (σ.vertexJ v).toEndomorphism y)
    (Ks := fun _ _ ↦ 0) (Ks' := fun _ _ ↦ 0)
    (Kt := fun w ↦ -σ.vertexH v w.2) (Kt' := fun t ↦ -σ.vertexH v t)
    ((Φ.contMDiff a).of_le (m := 1) (by simp)) ((hψ.contMDiff a).of_le (by simp))
    (((σ.vertexJ v).toEndomorphism.contMDiff.of_le (by exact_mod_cast le_top)).comp
      contMDiff_snd)
    ((ω.contMDiff_hamiltonianVectorField_const 0).comp contMDiff_snd)
    ((σ.contMDiff_hamiltonianVectorField_neg_vertexH _).of_le (by simp))
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  have hC := SmoothTwoForm.tendsto_floerFrameCoeff_of_tendsto_floerLinearization ω cov
    (fun _ y ↦ (σ.vertexJ v).toEndomorphism y) (fun _ _ ↦ 0) (fun w ↦ -σ.vertexH v w.2)
    (x.cylinderMap i) (Φ := fun w ↦ Φ w) (hψ.isInvertible t₀)
    (fun a ↦ (hl a).tendsto (hψ.continuous a).continuousAt)
    (C₀ := -(Complex.I • ContinuousLinearMap.id ℝ F) ∘L T) fun a ↦ by
      have he : (-(Complex.I • ContinuousLinearMap.id ℝ F) ∘L T) a = -(Complex.I • T a) := by
        simp
      have h := hD a
      rw [hstat a, ← he] at h
      exact h
  refine hC.congr' ?_
  filter_upwards [heq.prod_inl (𝓝 t₀)] with z hz
  refine ContinuousLinearMap.ext fun a ↦ ((hz z.2 a).trans ?_).symm
  -- The coefficient on `a` is the reading in the frame of the linearization on `w ↦ Φ w a`.
  exact (Φ.toEquiv z).symm_apply_eq.2 ((SmoothTwoForm.apply_floerFrameCoeff ω cov _ _ _ _
    (Φ.isInvertible z) (Φ.differentiableAt_sectionCoord_fst · z)
    (Φ.differentiableAt_sectionCoord_snd · z) a).symm.trans (Φ.toEquiv_apply z _).symm)

/-- **The coefficient of order zero of a frame at `-∞`.** For a continuous torsion-free connection
`cov`, the coefficient of order zero of `Φ` tends, in the operator norm, jointly as `s → -∞` and
`t → t₀`, to the term of order zero `a ↦ -(i • T_t₀ a)` of the stationary operator
`∂ₛ + i (∂ₜ - T_t)` of the limit loop `T = Φ.limitLoopAtBot`. -/
theorem tendsto_zeroOrderCoeff_atBot (htor : cov.IsTorsionFree) (t₀ : ℝ) :
    Tendsto (Φ.zeroOrderCoeff cov) (atBot ×ˢ 𝓝 t₀)
      (𝓝 (-(Complex.I • ContinuousLinearMap.id ℝ F) ∘L Φ.limitLoopAtBot t₀)) :=
  Φ.tendsto_zeroOrderCoeff cov Φ.isUnitaryLoopFrame_limitFrameAtBot
    Φ.tendstoLoopC1_limitFrameAtBot (Φ.eventually_zeroOrderCoeff_eq_atBot cov)
    fun a ↦ Φ.floerLinearization_limitFrameAtBot cov htor (0, t₀) a

/-- **The coefficient of order zero of a frame at `+∞`.** For a continuous torsion-free connection
`cov`, the coefficient of order zero of `Φ` tends, in the operator norm, jointly as `s → +∞` and
`t → t₀`, to the term of order zero `a ↦ -(i • T_t₀ a)` of the stationary operator
`∂ₛ + i (∂ₜ - T_t)` of the limit loop `T = Φ.limitLoopAtTop`. -/
theorem tendsto_zeroOrderCoeff_atTop (htor : cov.IsTorsionFree) (t₀ : ℝ) :
    Tendsto (Φ.zeroOrderCoeff cov) (atTop ×ˢ 𝓝 t₀)
      (𝓝 (-(Complex.I • ContinuousLinearMap.id ℝ F) ∘L Φ.limitLoopAtTop t₀)) :=
  Φ.tendsto_zeroOrderCoeff cov Φ.isUnitaryLoopFrame_limitFrameAtTop
    Φ.tendstoLoopC1_limitFrameAtTop (Φ.eventually_zeroOrderCoeff_eq_atTop cov)
    fun a ↦ Φ.floerLinearization_limitFrameAtTop cov htor (0, t₀) a
/-! ### The coefficient field -/

/-- **The coefficient field of a frame at `-∞`.** For a continuous torsion-free connection `cov`,
the coefficient field of `Φ` tends, jointly as `s → -∞` and `t → t₀`, to Tau Ceti's field of the
stationary operator `∂ₛ + i (∂ₜ - T_t)` at time `t₀`, for multiplication by `i` on `F` and the
limit loop `T = Φ.limitLoopAtBot`. The instance `FiniteDimensional ℝ F`, which Tau Ceti's field
asks for, always holds (`CylinderFrame.finiteDimensional`). -/
theorem tendsto_frameCoeffOf_atBot [FiniteDimensional ℝ F] (htor : cov.IsTorsionFree) (t₀ : ℝ) :
    Tendsto (Φ.frameCoeffOf cov) (atBot ×ˢ 𝓝 t₀)
      (𝓝 (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtBot t) (0, t₀))) := by
  rw [Floer.stationaryJetCoeff_ofComplexModule]
  simp only [funext (Φ.frameCoeffOf_def cov)]
  exact (continuousAt_firstOrderJetCoeff continuousAt_const continuousAt_id).tendsto.comp
    (Φ.tendsto_zeroOrderCoeff_atBot cov htor t₀)

/-- **The coefficient field of a frame at `-∞`**, for the connection that it is built on
(`CylinderFrame.tendsto_frameCoeffOf_atBot`). -/
theorem tendsto_frameCoeff_atBot [FiniteDimensional ℝ F] (t₀ : ℝ) :
    Tendsto Φ.frameCoeff (atBot ×ˢ 𝓝 t₀)
      (𝓝 (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtBot t) (0, t₀))) := by
  have : ContMDiffCovariantDerivative (torsionFreeConnection I M) 0 :=
    contMDiffCovariantDerivative_torsionFreeConnection.of_le (by simp)
  rw [frameCoeff_def]
  exact Φ.tendsto_frameCoeffOf_atBot _ isTorsionFree_torsionFreeConnection t₀

/-- **The coefficient field of a frame at `+∞`.** For a continuous torsion-free connection `cov`,
the coefficient field of `Φ` tends, jointly as `s → +∞` and `t → t₀`, to Tau Ceti's field of the
stationary operator `∂ₛ + i (∂ₜ - T_t)` at time `t₀`, for multiplication by `i` on `F` and the
limit loop `T = Φ.limitLoopAtTop`. The instance `FiniteDimensional ℝ F`, which Tau Ceti's field
asks for, always holds (`CylinderFrame.finiteDimensional`). -/
theorem tendsto_frameCoeffOf_atTop [FiniteDimensional ℝ F] (htor : cov.IsTorsionFree) (t₀ : ℝ) :
    Tendsto (Φ.frameCoeffOf cov) (atTop ×ˢ 𝓝 t₀)
      (𝓝 (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtTop t) (0, t₀))) := by
  rw [Floer.stationaryJetCoeff_ofComplexModule]
  simp only [funext (Φ.frameCoeffOf_def cov)]
  exact (continuousAt_firstOrderJetCoeff continuousAt_const continuousAt_id).tendsto.comp
    (Φ.tendsto_zeroOrderCoeff_atTop cov htor t₀)

/-- **The coefficient field of a frame at `+∞`**, for the connection that it is built on
(`CylinderFrame.tendsto_frameCoeffOf_atTop`). -/
theorem tendsto_frameCoeff_atTop [FiniteDimensional ℝ F] (t₀ : ℝ) :
    Tendsto Φ.frameCoeff (atTop ×ˢ 𝓝 t₀)
      (𝓝 (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtTop t) (0, t₀))) := by
  have : ContMDiffCovariantDerivative (torsionFreeConnection I M) 0 :=
    contMDiffCovariantDerivative_torsionFreeConnection.of_le (by simp)
  rw [frameCoeff_def]
  exact Φ.tendsto_frameCoeffOf_atTop _ isTorsionFree_torsionFreeConnection t₀

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
