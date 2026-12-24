/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MovingPullback.FirstOrder
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.SimplexCoordDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SimplexCoordDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereFrozenTerm
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The finite term of the sphere derivative at a frozen structure

On a sphere `a` of a thickened Floer trajectory `x`, freeze the structure at
`J_a = σ.J ((x.flowLine (x.domain.attachedIndex a)).curve s₀)`, as in
`Sobolev/SphereFrozenTerm.lean`. Along a variation, the derivative of the thickened operator on
`a` is the linearized operator of the frozen inhomogeneous term plus a term of finite rank, which
depends on the variation only through its values at the extra marks of the data, the velocity of
the starting points of the flow lines and the velocity of the vectors of the obstruction spaces.
This file defines that term; it is the Floer counterpart of `StableMap.ThickenedMap.extraMarks`,
`StableMap.ThickenedMap.markVelocity` and `StableMap.ThickenedMap.splittingTerm`, whose
definitions and proofs it follows.

## Main definitions and results

* `Floer.ThickenedTrajectory.extraMarks x`: the finite set of the extra marks
  `x.extraMarkPoint α k` of all the data, as points of the punctured domain.
* `Floer.ThickenedTrajectory.markVelocity x α`: the linear map that sends tangent vectors `vs` of
  `M` at the values of `x.u` at the extra marks and directions `ċ` of the starting points of the
  flow lines to the tuple whose `k`-th entry is `x.markDirectionL α k` of the vector at the `k`-th
  extra mark and of `x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0)` of `ċ` at that mark.
* `Floer.ThickenedTrajectory.Variation.pi_markDirectionL_comp_fderiv_displacement_apply_one`:
  along a variation `v`, the velocity of the motion of the extra marks that
  `Variation.hasMFDerivAt_markDirection` computes is `markVelocity` of the variation of `v.u` at
  the extra marks and of `deriv v.c 0`.
* `Floer.ThickenedTrajectory.contMDiff_markTermIn_tangentBundle`: on each component of the
  segment of a datum, the mark term in a direction (`ThickenedTrajectory.markTermIn`) is smooth
  jointly in the point and in the target point.
* `Floer.ThickenedTrajectory.sphereFiniteTerm x w ha z`: the term of finite rank at the point `z`
  of the sphere `a`, linear in `((vs, ċ), ė)`: the antilinear part, for the structure of the
  Riemann sphere and for `J_a`, of the sum over the data `α` of the perturbation term of `ė α` at
  `x.u` (`ThickeningDatum.spherePerturbation`) and of the reading on `a` of the mark term of
  `x.e α` in the direction `markVelocity x α (vs, ċ)`; its smoothness on the sphere
  (`contMDiff_sphereFiniteTerm`) and the complex antilinearity of its values
  (`isComplexAntilinear_sphereFiniteTerm`).

The proof of `contMDiff_markTermIn_tangentBundle` adapts that of
`StableMap.ThickenedMap.contMDiff_markTermIn_tangentBundle`: the Floer mark term has no
antilinear part, so the last step of that proof is not needed.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set Bundle TauCeti TauCeti.NodalGluing
open scoped Manifold Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-! ### The extra marks and their velocity -/

open Classical in
/-- **The extra marks** of a thickened trajectory `x`: the finite set of the points
`x.extraMarkPoint α k` of the punctured domain, over all data `α` and all indices `k`. -/
def extraMarks : Finset x.domain.punctured :=
  Finset.univ.biUnion fun α : A ↦ Finset.univ.image fun k ↦ x.extraMarkPoint α k

/-- A point lies in the extra marks of `x` exactly when it is the `k`-th extra mark of some datum
`α`. -/
@[simp]
theorem mem_extraMarks_iff (z : x.domain.punctured) :
    z ∈ x.extraMarks ↔ ∃ (α : A) (k : Fin α.val.2.r), x.extraMarkPoint α k = z := by
  classical
  simp [extraMarks]

/-- The `k`-th extra mark of a datum lies in the extra marks of `x`. -/
theorem extraMarkPoint_mem_extraMarks (α : A) (k : Fin α.val.2.r) :
    x.extraMarkPoint α k ∈ x.extraMarks :=
  (x.mem_extraMarks_iff _).2 ⟨α, k, rfl⟩

/-- **The velocity of the auxiliary marks of a datum**, from tangent vectors `vs` of `M` at the
values of `x.u` at the extra marks and directions `ċ` of the starting points of the flow lines:
the tuple whose `k`-th entry is `ThickenedTrajectory.markDirectionL α k` applied to the vector of
`vs` at the `k`-th extra mark and to the derivative of the simplex coordinate in the starting
points (`TrajectoryDomain.simplexCoordDeriv`), at that mark, applied to `ċ`. Along a variation,
this is the velocity of the motion of the extra marks
(`Variation.pi_markDirectionL_comp_fderiv_displacement_apply_one`). -/
def markVelocity (α : A) :
    ((∀ z : x.extraMarks, TangentSpace I (x.u z)) × (Fin (x.domain.length + 1) → Fin n → ℝ))
      →ₗ[ℝ] Fin α.val.2.r → ℂ :=
  LinearMap.pi fun k ↦ (x.markDirectionL α k).toLinearMap ∘ₗ
    ((LinearMap.proj (R := ℝ) (φ := fun z : x.extraMarks ↦ TangentSpace I (x.u z))
        ⟨_, x.extraMarkPoint_mem_extraMarks α k⟩ ∘ₗ LinearMap.fst ℝ _ _).prod
      ((x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) (x.extraMarkPoint α k)).toLinearMap ∘ₗ
        LinearMap.snd ℝ _ _))

@[simp]
theorem markVelocity_apply (α : A)
    (vs : ∀ z : x.extraMarks, TangentSpace I (x.u z))
    (ċ : Fin (x.domain.length + 1) → Fin n → ℝ) (k : Fin α.val.2.r) :
    x.markVelocity α (vs, ċ) k = x.markDirectionL α k
      (vs ⟨_, x.extraMarkPoint_mem_extraMarks α k⟩,
        x.domain.simplexCoordDeriv (fun i ↦ x.flowLine i 0) (x.extraMarkPoint α k) ċ) :=
  (rfl)

variable {x} in
/-- **The velocity of the marks along a variation.** Along a variation `v` of `x`, the velocity at
`0` of the motion of the extra marks of a datum `α` (`Variation.hasMFDerivAt_markDirection`) is
`markVelocity x α` of the variation of `v.u` at the extra marks and of `deriv v.c 0`. -/
theorem Variation.pi_markDirectionL_comp_fderiv_displacement_apply_one (v : x.Variation)
    (α : A) :
    ContinuousLinearMap.pi (fun j ↦ x.markDirectionL α j ∘L
        fderiv ℝ (v.displacement (x.extraMarkPoint α j)) 0) 1 =
      x.markVelocity α (fun z ↦ (mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 : ℝ →L[ℝ] E) 1,
        deriv v.c 0) := by
  funext k
  rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv,
    (v.hasDerivAt_displacement_simplexCoordDeriv _).deriv]
  exact (x.markVelocity_apply α (fun z ↦ (mfderiv 𝓘(ℝ) I (fun τ ↦ v.u τ z) 0 : ℝ →L[ℝ] E) 1)
    (deriv v.c 0) k).symm

/-! ### Smoothness of the mark term in the point of the segment -/

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (α : A)

/-- **The mark terms are smooth jointly in the point of the segment and the target point.** Let
`w α` be unfoldings of the charts of the data of `x` at the points `x.b α`, `α` a datum, `e` a
vector of its obstruction space and `d` a direction of the auxiliary marks. On each component `c`
of the segment of `α`, the map that sends a tangent vector `v` at `z` and a point `q` of `M` to
the value on `v` of `ThickenedTrajectory.markTermIn x w α e ⟨c, z⟩ q d`, as a tangent vector at
`q`, is smooth from `T(OnePoint ℂ) × M` to `TM`. -/
theorem contMDiff_markTermIn_tangentBundle (e : α.val.2.E) (d : Fin α.val.2.r → ℂ)
    (c : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, x.markTermIn w α e ⟨c, p.1.proj⟩ p.2 d p.1.snd⟩ : TangentBundle I M) := by
  rintro ⟨v₀, q₀⟩
  set z₀ : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ :=
    ⟨c, v₀.proj⟩
  set Tz := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  set Tw := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (x.φ α z₀)
  set T := trivializationAt E (TangentSpace I) q₀
  set zf : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M →
      Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ :=
    fun p ↦ ⟨c, p.1.proj⟩
  have hzf : ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) zf :=
    (contMDiff_sigmaMk c).comp ((contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ))).comp contMDiff_fst)
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (x.φ α) := (x.φ α).contMDiff_real
  -- The derivative of the pullback at `x.φ α z`, read through `Tw` on the source.
  have h1 : ContMDiffAt (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ →L[ℝ] E) (⊤ : ℕ∞)
      (fun p ↦ T.continuousLinearMapAt ℝ p.2 ∘L
        α.val.2.chart.pullbackIsoDeriv (α.val.2.perturbation e).val (w α) (x.φ α (zf p)) p.2 d ∘L
          Tw.symmL ℝ (x.φ α (zf p)))
      (v₀, q₀) := by
    refine (((α.val.2.chart.contMDiffAt_continuousLinearMapAt_comp_pullbackIsoDeriv_comp (w α)
      (α.val.2.chart.perturbationForms_le_smoothRelativeForms (α.val.2.perturbation e).property)
      (α.val.2.chart.perturbationForms_le_relativeFormsVanishingNear_nodes
        (α.val.2.perturbation e).property)
      (x.φ α z₀) (mem_chart_source E q₀)).clm_apply (contMDiffAt_const (c := d))).comp (v₀, q₀)
      (((hφ.comp hzf) (v₀, q₀)).prodMk contMDiffAt_snd)).congr_of_eventuallyEq
      (.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
    -- `flip_apply` and `compL_apply` do not fire on the semilinear forms here; both sides agree
    -- by unfolding `compL` and `flip`.
    rfl
  -- The differential of `x.φ α`, read through `Tz` on the source and `Tw` on the target.
  have h2 := ContMDiffAt.mfderiv (x₀ := (v₀, q₀)) (fun _ ↦ x.φ α) zf
    (hφ.comp contMDiff_snd).contMDiffAt (hzf _) (by simp)
  simp +unfoldPartialApp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates] at h2
  -- Their product is the mark term read through `Tz` on the source and `T` on the target.
  have hL : ContMDiffAt (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ →L[ℝ] E) (⊤ : ℕ∞)
      (fun p ↦ T.continuousLinearMapAt ℝ p.2 ∘L (x.markTermIn w α e (zf p) p.2 d : ℂ →L[ℝ] E) ∘L
        Tz.symmL ℝ (zf p)) (v₀, q₀) := by
    refine (h1.clm_comp h2).congr_of_eventuallyEq ?_
    filter_upwards [((hφ.comp hzf).continuous.continuousAt (x := (v₀, q₀))).preimage_mem_nhds
      (Tw.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))] with p hp
    ext v
    -- Both sides are `T` applied to the derivative on `dφ (Tz.symmL v)`, once `Tw.symmL` undoes
    -- `Tw`; the composites have middle spaces that are `ℂ` only by definition.
    refine congrArg (T.continuousLinearMapAt ℝ p.2) ?_
    simp only [markTermIn_apply]
    exact congrArg
      (α.val.2.chart.pullbackIsoDeriv (α.val.2.perturbation e).val (w α) (x.φ α (zf p)) p.2 d)
      (Tw.symmL_continuousLinearMapAt (R := ℝ) hp _).symm
  -- The coordinate of the tangent vector in `Tz`.
  have hv := ((contMDiffAt_totalSpace_iff (IM := 𝓘(ℝ, ℂ).tangent.prod I) (IB := 𝓘(ℝ, ℂ))
    (F := ℂ) (E := TangentSpace 𝓘(ℝ, ℂ))).1
    (((contMDiff_sigmaMk_tangentBundle
      (M := fun _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V ↦ OnePoint ℂ)
      (m := (⊤ : ℕ∞)) c).comp contMDiff_fst) (v₀, q₀))).2
  refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd, (hL.clm_apply hv).congr_of_eventuallyEq ?_⟩
  filter_upwards [(hzf _).continuousAt.preimage_mem_nhds
      (Tz.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀)),
    continuousAt_snd.preimage_mem_nhds (T.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' q₀))] with p hz hq
  have hv' (v : TangentSpace 𝓘(ℝ, ℂ) (zf p)) : Tz.symmL ℝ (zf p) ((Tz ⟨zf p, v⟩).2) = v := by
    rw [← Tz.continuousLinearMapAt_apply_of_mem (R := ℝ) hz, Tz.symmL_continuousLinearMapAt hz]
  rw [← T.continuousLinearMapAt_apply_of_mem (R := ℝ) hq]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  -- The tangent spaces at `p.1.proj` and at `zf p` are both `ℂ`, but only by definition.
  exact congrArg (T.continuousLinearMapAt ℝ p.2)
    (congrArg (x.markTermIn w α e (zf p) p.2 d) (hv' p.1.snd).symm)

/-- **The reading of a mark term on a sphere is smooth in the point and the target point.** On a
component `a` of the domain of `x`, the map that sends a tangent vector `v` at `z` and a point
`q` of `M` to the value on `v` of the reading on `a` (`TrajectoryDomain.segmentSphereTerm`) of
the mark terms `ThickenedTrajectory.markTermIn x w α e · q d` is smooth from `T(OnePoint ℂ) × M`
to `TM`. -/
theorem contMDiff_segmentSphereTerm_markTermIn_tangentBundle (e : α.val.2.E)
    (d : Fin α.val.2.r → ℂ) (a : x.domain.V) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, x.domain.segmentSphereTerm (x.start_lt_stop α)
          (fun z' ↦ (x.markTermIn w α e z' p.2 d).toLinearMap) a p.1.proj p.1.snd⟩ :
            TangentBundle I M) := by
  by_cases hvs : a ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · refine (x.contMDiff_markTermIn_tangentBundle w α e d ⟨a, hvs⟩).congr fun p ↦ ?_
    rw [TrajectoryDomain.segmentSphereTerm_of_mem _ hvs, ContinuousLinearMap.coe_coe]
  · refine ((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd).congr fun p ↦ ?_
    rw [TrajectoryDomain.segmentSphereTerm_of_notMem _ hvs]
    simp only [Function.comp_apply, zeroSection, LinearMap.zero_apply]

/-! ### The finite term on a sphere -/

variable {a : x.domain.V} (ha : a ∉ range x.domain.cylinders)

/-- **The term of finite rank of the sphere derivative at a frozen structure**, on the sphere `a`
at the point `z`: on tangent vectors `vs` of `M` at the values of `x.u` at the extra marks,
directions `ċ` of the starting points of the flow lines and directions `ė` of the vectors of the
obstruction spaces, the antilinear part, for the structure of the Riemann sphere at `z` and for
`J_a` at `x.u (spherePoint ha z)`, of the sum over the data `α` of the perturbation term of `ė α`
at `x.u` (`ThickeningDatum.spherePerturbation`) and of the reading on `a`
(`TrajectoryDomain.segmentSphereTerm`) of the mark term of `x.e α` in the direction
`markVelocity x α (vs, ċ)` (`ThickenedTrajectory.markTermIn`). -/
def sphereFiniteTerm (z : OnePoint ℂ) :
    (((∀ z : x.extraMarks, TangentSpace I (x.u z)) × (Fin (x.domain.length + 1) → Fin n → ℝ)) ×
      (∀ α : A, α.val.2.E)) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint ha z)) where
  toFun Q := LinearMap.toContinuousLinearMap (complexAntilinearPart
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
      z).toLinearMap
    ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
        (x.u (x.domain.spherePoint ha z))).toLinearMap
    (∑ α : A, (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (Q.2 α) (x.φ α) x.u
      ha z + x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
        (x.markTermIn w α (x.e α) z' (x.u (x.domain.spherePoint ha z))
          (x.markVelocity α Q.1)).toLinearMap) a z)))
  map_add' Q Q' := by
    rw [← map_add, ← map_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Prod.snd_add, Pi.add_apply, ThickeningDatum.spherePerturbation_add, Prod.fst_add,
      map_add, add_add_add_comm, ← TrajectoryDomain.segmentSphereTerm_add]
    simp only [map_add, ContinuousLinearMap.toLinearMap_add]
  map_smul' t Q := by
    rw [RingHom.id_apply, ← map_smul, ← map_smul, Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Prod.smul_snd, Pi.smul_apply, ThickeningDatum.spherePerturbation_smul, Prod.smul_fst,
      map_smul, smul_add, ← TrajectoryDomain.segmentSphereTerm_smul]
    simp only [map_smul, ContinuousLinearMap.toLinearMap_smul]

/-- The value of the finite term on a sphere: the antilinear part, for the structure of the
Riemann sphere at `z` and for `J_a` at `x.u (spherePoint ha z)`, of the sum over the data of the
perturbation terms of `ė α` at `x.u` and of the readings on `a` of the mark terms of `x.e α` in
the directions `markVelocity x α (vs, ċ)`. -/
theorem sphereFiniteTerm_apply (z : OnePoint ℂ)
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    x.sphereFiniteTerm w ha z Q = LinearMap.toContinuousLinearMap (complexAntilinearPart
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
        z).toLinearMap
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
          (x.u (x.domain.spherePoint ha z))).toLinearMap
      (∑ α : A, (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (Q.2 α) (x.φ α) x.u
        ha z + x.domain.segmentSphereTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.spherePoint ha z))
            (x.markVelocity α Q.1)).toLinearMap) a z))) :=
  (rfl)

/-- **The finite term is smooth on the sphere.** For fixed `Q = ((vs, ċ), ė)`, the map
`v ↦ (x.u (spherePoint ha z), sphereFiniteTerm x w ha z Q v)` from the tangent bundle of the
Riemann sphere to that of `M`, with `z` the base point of `v`, is smooth. -/
theorem contMDiff_sphereFiniteTerm
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent (⊤ : ℕ∞) fun v : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
      (⟨x.u (x.domain.spherePoint ha v.proj), x.sphereFiniteTerm w ha v.proj Q v.snd⟩ :
        TangentBundle I M) := by
  -- The sum over the data, jointly in the point and the target point.
  have hT : ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent (⊤ : ℕ∞)
      fun p : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) × M ↦
        (⟨p.2, (∑ α : A, (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (Q.2 α)
          (x.φ α) (fun _ ↦ p.2) ha p.1.proj + x.domain.segmentSphereTerm (x.start_lt_stop α)
            (fun z' ↦ (x.markTermIn w α (x.e α) z' p.2 (x.markVelocity α Q.1)).toLinearMap) a
              p.1.proj)) p.1.snd⟩ : TangentBundle I M) := by
    refine (ContMDiff.sum_sectionAlong Finset.univ _ contMDiff_snd fun (α : A) _ ↦
      (α.val.2.contMDiff_spherePerturbation_tangentBundle (x.start_lt_stop α) (x.marking α)
        (Q.2 α) (x.φ α) ha).add_sectionAlong
      (x.contMDiff_segmentSphereTerm_markTermIn_tangentBundle w α (x.e α)
        (x.markVelocity α Q.1) a)).congr fun p ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.add_apply]
  refine ((contMDiff_complexAntilinearPart_tangentBundle
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
    (σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1))
    (fun z q ↦ ∑ α : A, (α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) (Q.2 α)
      (x.φ α) (fun _ ↦ q) ha z + x.domain.segmentSphereTerm (x.start_lt_stop α)
        (fun z' ↦ (x.markTermIn w α (x.e α) z' q (x.markVelocity α Q.1)).toLinearMap) a z))
    hT).comp
    (contMDiff_id.prodMk ((x.contMDiff_sphereMap ha).comp
      (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ)))))).congr fun v ↦ ?_
  simp only [Function.comp_apply, id_eq, PreTrajectory.sphereMap_apply, sphereFiniteTerm_apply,
    LinearMap.coe_toContinuousLinearMap', ← ThickeningDatum.spherePerturbation_eq_const _ _ _ _ x.u]

/-- **The values of the finite term are complex antilinear**, for the structure of the Riemann
sphere at `z` and for `J_a` at `x.u (spherePoint ha z)`. -/
theorem isComplexAntilinear_sphereFiniteTerm (z : OnePoint ℂ)
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
        z).toLinearMap
      ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
        (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
          (x.u (x.domain.spherePoint ha z))).toLinearMap
      (x.sphereFiniteTerm w ha z Q).toLinearMap := by
  rw [sphereFiniteTerm_apply, LinearMap.coe_toContinuousLinearMap]
  exact isComplexAntilinear_complexAntilinearPart (AlmostComplexStructure.square_neg _)
    (AlmostComplexStructure.square_neg _) _

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
