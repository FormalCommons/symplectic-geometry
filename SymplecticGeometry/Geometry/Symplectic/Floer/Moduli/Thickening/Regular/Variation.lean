/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineVariation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation

/-!
# Variations of a thickened Floer trajectory

The regular locus of the thickened spaces of Floer trajectories ([Pardon2016], §10 and
Appendix C) asks that the linearized thickened operator be onto, the curve being fixed while the
map `u`, the flow lines `ℓ` and the vectors `e α` vary. This file gives the smooth families along
which the linearization is taken: the variations of a thickened trajectory `x`.

A variation (`Floer.ThickenedTrajectory.Variation x`) is a family, indexed by `τ : ℝ`, of

* maps `u τ` on the punctured domain of `x`, jointly smooth in `(τ, z)` on each cylinder and on
  each sphere, the latter as a smooth family of maps on the sphere components
  (`StableMap.IsSmoothFamily`);
* vectors `e τ` of the obstruction spaces, smooth in `τ`;
* points `c τ i` of the simplex, smooth in `τ`, whose flow lines
  `Floer.SimplexFlowLine.through (c τ i) _` have the start and end vertices of the flow line of
  the cylinder `i` of `x`, so that the breaking and the orbits at the ends stay fixed;

all equal to those of `x` at `τ = 0`, such that on each cylinder the variation of `u` at `τ = 0`
(`Floer.ThickenedTrajectory.Variation.cylinderVariation`, Tau Ceti's
`TauCeti.familyVariationField`) tends to the zero section of the tangent bundle of `M` at both
ends of the cylinder. The condition uses only the topology of the tangent bundle, whose zero
section is compact as `M` is, and no metric. Pardon's variations lie in Sobolev spaces with an
exponential weight at the ends; the library asks instead for smooth variations that decay, as
`ERRATA.md` records.

## Main definitions and results

* `Floer.ThickenedTrajectory.Variation x`: the variations of a thickened trajectory.
* `Floer.ThickenedTrajectory.Variation.flowLine v τ i`: the flow line of the cylinder `i` at the
  parameter `τ`, which is that of `x` at `τ = 0` (`Variation.flowLine_zero`); its derivative in
  the parameter at `τ = 0` decays at both ends (`Variation.tendsto_deriv_flowLine_atTop`,
  `Variation.tendsto_deriv_flowLine_atBot`).
* `Floer.ThickenedTrajectory.Variation.continuous_uncurry_u` and
  `Floer.ThickenedTrajectory.Variation.continuous_uncurry_simplexCoord_flowLine`: the maps `u τ`
  and the simplex coordinates of the flow lines at `τ` are jointly continuous in `τ` and the
  point of the punctured domain, although a variation asks for smoothness only on each cylinder
  and on the sphere components.
* `Floer.ThickenedTrajectory.Variation.cylinderVariation v i z`: the variation of `u` at the point
  `(s, t)` of the cylinder `i`, a tangent vector at `x.u` of that point, and its decay
  (`Variation.tendsto_cylinderVariation`).
* `Floer.ThickenedTrajectory.Variation.cylinderFaceMap v e i`: the family read through the face `e`
  of the simplex on the cylinder `i`, the triple of `u τ`, the circle coordinate and the flow line
  at `τ` read in the face, as a map of `(τ, (s, t))`; it is jointly smooth
  (`Variation.contMDiff_cylinderFaceMap`), lies in `M × S¹ × Δᵏ` for an injective `e`, and is the
  map of `x` read through the face at `τ = 0` (`Variation.cylinderFaceMap_zero`).
* `Floer.ThickenedTrajectory.Variation.const x`: the constant variation, whose variation of `u`
  vanishes (`Variation.cylinderVariation_const`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, the regular loci of thickened moduli spaces of
  Floer trajectories, and Appendix C, the regular locus of the setup for gluing.
-/

public noncomputable section

open AlgebraicTopology Bundle Filter HomotopyGroup Set TauCeti
open scoped Manifold Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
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
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-- **A variation of a thickened trajectory** `x` ([Pardon2016], §10 and Appendix C), the curve
being fixed: a family, indexed by `τ : ℝ`, of maps `u τ` on the punctured domain of `x`, vectors
`e τ` of the obstruction spaces and points `c τ i` of the simplex, equal to `x.u`, `x.e` and the
points at time `0` of the flow lines of `x` at `τ = 0`, such that

* `(τ, z) ↦ u τ z` is smooth on each cylinder, through `cylinderPoint i`, and on the sphere
  components, through `spherePoint`, as a smooth family of maps on them
  (`StableMap.IsSmoothFamily`); as `u τ` is a map on the glued punctured curve, it matches at the
  nodes with no further condition;
* `e` and `c` are smooth;
* the flow line `SimplexFlowLine.through (c τ i) _` of each cylinder has the start and end vertex
  of the flow line of `x` there, so that the breaking and the orbits at the ends do not move;
* on each cylinder, the variation of `u` at `τ = 0`, a tangent vector of `M` at the point of
  `x.u` (Tau Ceti's `familyVariationField`), tends to the zero section of the tangent bundle as
  `|s| → ∞`. -/
@[ext]
structure Variation (x : ThickenedTrajectory σ p q h 𝔰 A) where
  /-- The maps of the family. -/
  u : ℝ → x.domain.punctured → M
  u_zero : u 0 = x.u
  /-- The family is jointly smooth on each cylinder. -/
  contMDiff_cylinder (i : Fin (x.domain.length + 1)) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I (⊤ : ℕ∞)
      fun p : ℝ × (ℝ × ℝ) ↦ u p.1 (x.domain.cylinderPoint i p.2)
  /-- The family is jointly smooth on the sphere components. -/
  isSmoothFamily_sphere : StableMap.IsSmoothFamily I
    fun τ (z : Σ _ : {v // v ∉ range x.domain.cylinders}, OnePoint ℂ) ↦
      u τ (x.domain.spherePoint z.fst.prop z.snd)
  /-- The vectors of the obstruction spaces along the family. -/
  e : ℝ → ∀ α : A, α.val.2.E
  contDiff_e : ContDiff ℝ (⊤ : ℕ∞) e
  e_zero : e 0 = x.e
  /-- The points at time `0` of the flow lines of the cylinders along the family. -/
  c : ℝ → Fin (x.domain.length + 1) → Fin n → ℝ
  contDiff_c : ContDiff ℝ (⊤ : ℕ∞) c
  c_zero : c 0 = fun i ↦ x.flowLine i 0
  mem_orderPolytope (τ : ℝ) (i : Fin (x.domain.length + 1)) : c τ i ∈ orderPolytope (Fin n)
  /-- The flow lines of the family start at the vertices of those of `x`. -/
  startVertex_through (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    (SimplexFlowLine.through (c τ i) (mem_orderPolytope τ i)).startVertex =
      (x.flowLine i).startVertex
  /-- The flow lines of the family end at the vertices of those of `x`. -/
  endVertex_through (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    (SimplexFlowLine.through (c τ i) (mem_orderPolytope τ i)).endVertex =
      (x.flowLine i).endVertex
  /-- On each cylinder, the variation of `u` tends to the zero section at both ends. -/
  tendsto_cylinder (i : Fin (x.domain.length + 1)) :
    Tendsto (fun z : ℝ × ℝ ↦ (⟨x.u (x.domain.cylinderPoint i z),
        familyVariationField I (fun τ z ↦ u τ (x.domain.cylinderPoint i z)) 0 z⟩ :
          TangentBundle I M))
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝ˢ (range (zeroSection E (TangentSpace I))))

namespace Variation

attribute [simp] u_zero e_zero c_zero

variable {x : ThickenedTrajectory σ p q h 𝔰 A} (v : x.Variation)

/-! ### The flow lines of a variation -/

/-- The flow line of the cylinder `i` at the parameter `τ` of a variation: the flow line through
the point `c τ i` of the simplex. -/
def flowLine (τ : ℝ) (i : Fin (x.domain.length + 1)) : SimplexFlowLine n :=
  SimplexFlowLine.through (v.c τ i) (v.mem_orderPolytope τ i)

theorem flowLine_def (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    v.flowLine τ i = SimplexFlowLine.through (v.c τ i) (v.mem_orderPolytope τ i) :=
  (rfl)

/-- The point at time `0` of the flow line of a variation at `τ` is `c τ i`. -/
@[simp]
theorem flowLine_apply_zero (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    v.flowLine τ i 0 = v.c τ i := by
  rw [flowLine_def, SimplexFlowLine.through_apply_zero]

/-- At `τ = 0` the flow lines of a variation are those of `x`. -/
@[simp]
theorem flowLine_zero : v.flowLine 0 = x.flowLine := by
  funext i
  rw [SimplexFlowLine.ext_apply_zero_iff, flowLine_apply_zero, v.c_zero]

/-- The flow lines of a variation start at the vertices of those of `x`. -/
@[simp]
theorem startVertex_flowLine (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    (v.flowLine τ i).startVertex = (x.flowLine i).startVertex :=
  v.startVertex_through τ i

/-- The flow lines of a variation end at the vertices of those of `x`. -/
@[simp]
theorem endVertex_flowLine (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    (v.flowLine τ i).endVertex = (x.flowLine i).endVertex :=
  v.endVertex_through τ i

/-- The point at time `0` of the flow line of each cylinder is smooth in the parameter. -/
theorem contDiff_flowLine_apply_zero (i : Fin (x.domain.length + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) fun τ ↦ v.flowLine τ i 0 := by
  simpa only [flowLine_apply_zero] using contDiff_pi.1 v.contDiff_c i

/-- The point at time `s` of the flow line of each cylinder is jointly smooth in the parameter
`τ` and the time `s`. -/
theorem contDiff_flowLine_apply (i : Fin (x.domain.length + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦ v.flowLine p.1 i p.2 :=
  contDiffOn_univ.1 ((contDiffOn_simplexFlow_comp contDiff_snd.contDiffOn
    ((v.contDiff_flowLine_apply_zero i).comp contDiff_fst).contDiffOn
    fun p _ ↦ (v.flowLine p.1 i).apply_mem_orderPolytope 0).congr fun _ _ ↦
      SimplexFlowLine.apply_eq_simplexFlow _ _)

/-- The derivative in the parameter at `τ = 0` of the point at time `s` of the flow line of a
cylinder tends to `0` as `s → ∞`. -/
theorem tendsto_deriv_flowLine_atTop (i : Fin (x.domain.length + 1)) :
    Tendsto (fun s ↦ deriv (fun τ ↦ v.flowLine τ i s) 0) atTop (𝓝 0) :=
  SimplexFlowLine.tendsto_deriv_apply_atTop
    ((v.contDiff_flowLine_apply_zero i).differentiable (by simp)).differentiableAt
    (Eventually.of_forall fun τ ↦ by rw [endVertex_flowLine, endVertex_flowLine])

/-- The derivative in the parameter at `τ = 0` of the point at time `s` of the flow line of a
cylinder tends to `0` as `s → -∞`. -/
theorem tendsto_deriv_flowLine_atBot (i : Fin (x.domain.length + 1)) :
    Tendsto (fun s ↦ deriv (fun τ ↦ v.flowLine τ i s) 0) atBot (𝓝 0) :=
  SimplexFlowLine.tendsto_deriv_apply_atBot
    ((v.contDiff_flowLine_apply_zero i).differentiable (by simp)).differentiableAt
    (Eventually.of_forall fun τ ↦ by rw [startVertex_flowLine, startVertex_flowLine])
    (Eventually.of_forall fun τ ↦ by rw [endVertex_flowLine, endVertex_flowLine])

/-! ### Joint continuity on the punctured domain -/

/-- **A variation is jointly continuous on the punctured domain**: `(τ, z) ↦ u τ z` is continuous
on `ℝ × C°`. On a cylinder it is smooth in `(τ, s, t)` and `1`-periodic in `t`, so continuous
in `τ` and the point of `ℂˣ`; on a component that is not a cylinder it is smooth; and these
pieces glue over the nodes of the punctured domain. -/
theorem continuous_uncurry_u : Continuous fun p : ℝ × x.domain.punctured ↦ v.u p.1 p.2 := by
  refine x.domain.continuous_prod_punctured_of_continuousAt
    (fun p ↦ x.domain.normalizationMap (v.u p.1) (v.u p.1 (x.domain.cylinderPoint 0 0)) p.2)
    (fun τ z hz ↦ (x.domain.normalizationMap_of_mem _ _ hz).symm) fun τ w z hz ↦ ?_
  by_cases hw : w ∈ range x.domain.cylinders
  · obtain ⟨i, rfl⟩ := hw
    have hz' := x.domain.mk_mem_punctured_iff.1 hz i
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h ↦ hz'.2 (h ▸ rfl)
    have hw0 : w ≠ 0 := fun h ↦ hz'.1 (h ▸ rfl)
    -- The family on the cylinder `i`, in the cylindrical coordinates `(s, t) ∈ ℝ × S¹`.
    let H : ℝ × (ℝ × AddCircle (1 : ℝ)) → M := fun q ↦
      v.u q.1 ⟨Quotient.mk _ ⟨x.domain.cylinders i, ((Complex.cylinderExp q.2 : ℂ) : OnePoint ℂ)⟩,
        x.domain.mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _)⟩
    have hH : Continuous H := by
      refine (IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap
        (QuotientAddGroup.isOpenQuotientMap_mk
          (N := AddSubgroup.zmultiples (1 : ℝ))))).continuous_comp_iff.1 ?_
      have he : H ∘ Prod.map id (Prod.map id QuotientAddGroup.mk) =
          fun p ↦ v.u p.1 (x.domain.cylinderPoint i p.2) :=
        funext fun p ↦ congrArg (v.u p.1) (Subtype.ext (x.domain.coe_cylinderPoint i p.2).symm)
      rw [he]
      exact (v.contMDiff_cylinder i).continuous
    refine ((Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (x := (τ, w))).1 ?_
    refine (hH.continuousAt.comp (continuousAt_fst.prodMk
      ((Complex.continuousAt_cylinderCoord hw0).comp continuousAt_snd))).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hw0)]
      with q hq
    refine (x.domain.normalizationMap_eq_of_mk_eq _ _ ?_).symm
    simp only [Function.comp_apply, Prod.map_snd]
    rw [Complex.cylinderExp_cylinderCoord hq]
  · refine ((StableMap.isSmoothFamily_iff.1 v.isSmoothFamily_sphere ⟨w, hw⟩).continuous
      |>.continuousAt).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    exact (x.domain.normalizationMap_eq_of_mk_eq _ _ (x.domain.coe_spherePoint hw q.2).symm).symm

/-- **The simplex coordinate along a variation is jointly continuous**: the simplex coordinate
given by the flow lines of the variation at `τ`, `(τ, z) ↦ simplexCoord (flowLine v τ) z`, is
continuous on `ℝ × C°`. -/
theorem continuous_uncurry_simplexCoord_flowLine :
    Continuous fun p : ℝ × x.domain.punctured ↦ x.domain.simplexCoord (v.flowLine p.1) p.2 :=
  x.domain.continuous_prod_simplexCoord fun i ↦ (v.contDiff_flowLine_apply i).continuous

/-! ### The variation of the map on the cylinders -/

/-- **The variation of the map on a cylinder**: at the point `(s, t)` of the cylinder `i`, the
derivative at `τ = 0` of `τ ↦ u τ (cylinderPoint i (s, t))`, Tau Ceti's variation field of the
family on the cylinder, a tangent vector of `M` at the point of `x.u`. -/
def cylinderVariation (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    TangentSpace I (x.u (x.domain.cylinderPoint i z)) :=
  familyVariationField I (fun τ z ↦ v.u τ (x.domain.cylinderPoint i z)) 0 z

theorem cylinderVariation_def (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    v.cylinderVariation i z =
      familyVariationField I (fun τ z ↦ v.u τ (x.domain.cylinderPoint i z)) 0 z :=
  (rfl)

/-- The variation of the map at a point of a cylinder is the velocity at `0` of the curve of its
values there. -/
theorem cylinderVariation_apply (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    v.cylinderVariation i z =
      Manifold.curveVelocity I (fun τ ↦ v.u τ (x.domain.cylinderPoint i z)) 0 := by
  rw [cylinderVariation_def, familyVariationField_apply]

/-- **Decay of a variation.** On each cylinder, the variation of the map tends to the zero
section of the tangent bundle of `M` as `|s| → ∞`. -/
theorem tendsto_cylinderVariation (i : Fin (x.domain.length + 1)) :
    Tendsto (fun z : ℝ × ℝ ↦
        (⟨x.u (x.domain.cylinderPoint i z), v.cylinderVariation i z⟩ : TangentBundle I M))
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝ˢ (range (zeroSection E (TangentSpace I)))) :=
  v.tendsto_cylinder i

/-! ### The family read through a face on a cylinder -/

/-- **The family of a variation read through a face on a cylinder**: at the parameter `τ` and the
point `y = (s, t)` of the cylinder `i`, the triple of `u τ` there, the circle coordinate `t` and
the point at time `s` of the flow line of the cylinder at `τ`, read in the coordinates of the face
`e` of the simplex by `simplexFaceRetract e`. At `τ = 0` it is the map of `x` read through the
face on that cylinder (`Variation.cylinderFaceMap_zero`). -/
def cylinderFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) (i : Fin (x.domain.length + 1))
    (p : ℝ × (ℝ × ℝ)) : M × AddCircle (1 : ℝ) × (Fin k → ℝ) :=
  (v.u p.1 (x.domain.cylinderPoint i p.2), (p.2.2 : AddCircle (1 : ℝ)),
    simplexFaceRetract e (v.flowLine p.1 i p.2.1))

theorem cylinderFaceMap_def {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (p : ℝ × (ℝ × ℝ)) :
    v.cylinderFaceMap e i p =
      (v.u p.1 (x.domain.cylinderPoint i p.2), (p.2.2 : AddCircle (1 : ℝ)),
        simplexFaceRetract e (v.flowLine p.1 i p.2.1)) :=
  (rfl)

@[simp]
theorem fst_cylinderFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (p : ℝ × (ℝ × ℝ)) :
    (v.cylinderFaceMap e i p).1 = v.u p.1 (x.domain.cylinderPoint i p.2) :=
  (rfl)

@[simp]
theorem fst_snd_cylinderFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (p : ℝ × (ℝ × ℝ)) :
    (v.cylinderFaceMap e i p).2.1 = (p.2.2 : AddCircle (1 : ℝ)) :=
  (rfl)

@[simp]
theorem snd_snd_cylinderFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (p : ℝ × (ℝ × ℝ)) :
    (v.cylinderFaceMap e i p).2.2 = simplexFaceRetract e (v.flowLine p.1 i p.2.1) :=
  (rfl)

/-- The family read through a face on a cylinder is jointly smooth in the parameter and the
point `(s, t)` of the cylinder. -/
theorem contMDiff_cylinderFaceMap {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin k → ℝ))) (⊤ : ℕ∞)
      (v.cylinderFaceMap e i) := by
  have hℓ : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦ simplexFaceRetract e (v.flowLine p.1 i p.2) :=
    (contDiff_simplexFaceRetract e).comp (v.contDiff_flowLine_apply i)
  have hr : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin k → ℝ) (⊤ : ℕ∞)
      fun p : ℝ × ℝ ↦ simplexFaceRetract e (v.flowLine p.1 i p.2) := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hℓ
    exact hℓ
  exact (v.contMDiff_cylinder i).prodMk
    (((AddCircle.contMDiff_coe 1 _).comp (contDiff_snd.contMDiff.comp contMDiff_snd)).prodMk
      (hr.comp (contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd))))

/-- For an injective `e`, the family read through the face `e` on a cylinder takes its values in
`M × S¹ × Δᵏ`. -/
theorem cylinderFaceMap_mem_range_simplexIncl {k : ℕ} {e : Fin (k + 1) → Fin (n + 1)}
    (he : Function.Injective e) (i : Fin (x.domain.length + 1)) (p : ℝ × (ℝ × ℝ)) :
    v.cylinderFaceMap e i p ∈ range (simplexIncl M k) := by
  rw [range_simplexIncl, cylinderFaceMap_def]
  exact ⟨mem_univ _, mem_univ _,
    mapsTo_simplexFaceRetract he ((v.flowLine p.1 i).apply_mem_orderPolytope p.2.1)⟩

/-- At `τ = 0` the family read through a face on a cylinder is the map of `x` read through that
face on the cylinder. -/
theorem cylinderFaceMap_zero {k : ℕ} (e : Fin (k + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (y : ℝ × ℝ) :
    v.cylinderFaceMap e i (0, y) = x.faceMap e (x.domain.cylinderPoint i y) := by
  simp [cylinderFaceMap_def, PreTrajectory.faceMap_def]

/-! ### The constant variation -/

variable (x) in
/-- **The constant variation** of a thickened trajectory: `u τ = x.u`, `e τ = x.e`, and the
points at time `0` of the flow lines of `x`, for every `τ`. -/
def const : x.Variation where
  u _ := x.u
  u_zero := rfl
  contMDiff_cylinder i := (x.contMDiff_cylinder i).comp contMDiff_snd
  isSmoothFamily_sphere := StableMap.isSmoothFamily_const fun w ↦ x.contMDiff_sphere w.val w.prop
  e _ := x.e
  contDiff_e := contDiff_const
  e_zero := rfl
  c _ i := x.flowLine i 0
  contDiff_c := contDiff_const
  c_zero := rfl
  mem_orderPolytope _ i := (x.flowLine i).apply_mem_orderPolytope 0
  startVertex_through _ i := by rw [SimplexFlowLine.through_apply_zero_self]
  endVertex_through _ i := by rw [SimplexFlowLine.through_apply_zero_self]
  tendsto_cylinder i := by
    refine (tendsto_principal.2 (Eventually.of_forall fun z ↦ ?_)).mono_right principal_le_nhdsSet
    rw [familyVariationField_eq_zero (Eventually.of_forall fun _ ↦ rfl)]
    exact mem_range_self (f := zeroSection E (TangentSpace I)) _

@[simp]
theorem const_u (τ : ℝ) : (const x).u τ = x.u :=
  (rfl)

@[simp]
theorem const_e (τ : ℝ) : (const x).e τ = x.e :=
  (rfl)

@[simp]
theorem const_c (τ : ℝ) (i : Fin (x.domain.length + 1)) : (const x).c τ i = x.flowLine i 0 :=
  (rfl)

/-- The flow lines of the constant variation are those of `x`. -/
@[simp]
theorem flowLine_const (τ : ℝ) : (const x).flowLine τ = x.flowLine := by
  funext i
  rw [SimplexFlowLine.ext_apply_zero_iff, flowLine_apply_zero, const_c]

/-- The variation of the map of the constant variation vanishes. -/
@[simp]
theorem cylinderVariation_const (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    (const x).cylinderVariation i z = 0 :=
  familyVariationField_eq_zero (Eventually.of_forall fun _ ↦ rfl)

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
