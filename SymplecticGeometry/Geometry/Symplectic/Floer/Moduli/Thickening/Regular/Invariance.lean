/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Hom.Linearization

/-!
# Regularity of thickened Floer trajectories is invariant under isomorphisms

Let `f : x ⟶ y` be an isomorphism of thickened Floer trajectories and `w` a family of unfoldings
at the points `y.b α`, carried to the points `x.b α` along `ThickenedTrajectory.Iso.b_eq`. This
file shows that `x` is regular (`Floer.ThickenedTrajectory.IsRegularAt`) for the carried family
exactly when `y` is regular for `w`, so that the regular locus of the thickened spaces is well
defined on isomorphism classes ([Pardon2016], §10 and Appendix C).

The proof pulls a pair of targets of `y` back along `f`: on the cylinder `i` the target is
translated by `PreTrajectory.Iso.cylinderShift f.val.hom i` in `s`, which keeps its smoothness,
its period in `t` and its vanishing for `|s|` large; on a sphere component `a` it is composed
with the real differential of the biholomorphism `ε.toIso.componentDiffeomorph a`, which keeps
its smoothness, through the tangent map, and its antilinearity, the differential being complex
linear. A variation of `x` reaching the pulled-back targets is carried to `y` by
`ThickenedTrajectory.Variation.map`, and its linearizations are those of the variation of `x`,
moved by `f` (`cylinderLinearization_map`, `sphereLinearization_map`), so they reach the targets
of `y`. The other direction is the same statement for the inverse of `f`.

This follows `SymplecticGeometry.StableMap.ThickenedMap.isRegularAt_regPerturbation_iff_of_hom`
and `SymplecticGeometry.StableMap.ThickenedMap.exists_isRegularAt_regPerturbation_iff_of_hom`,
the same statements for thickened maps, whose curves are compact and whose structure is fixed.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.isRegularAt_of_hom`: if `x` is regular for the
  unfoldings carried from `w` along `f`, then `y` is regular for `w`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.isRegularAt_iff_of_hom`: `x` is regular for the
  carried unfoldings exactly when `y` is regular for `w`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.exists_isRegularAt_iff_of_hom`: `x` is regular for
  some family of unfoldings exactly when `y` is; this is the form in which the regular locus
  descends to isomorphism classes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, the regular loci of thickened moduli spaces of
  Floer trajectories, and Appendix C, the regular locus of the setup for gluing.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory HomotopyGroup Set TauCeti
open scoped Manifold Topology TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer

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
  {x y : ThickenedTrajectory σ p q h 𝔰 A}

/-- A target of `y` on the sphere component `ε.toIso.vertexEquiv a`, composed with the real
differential of `ε.toIso.componentDiffeomorph a`, is a target of `x` on the component `a`: it is
smooth, and antilinear for the structure of the flow line of `x` at the point of attachment. A
step of `isRegularAt_of_hom`. -/
private theorem sphereTarget_comp_mfderiv (f : x ⟶ y) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders)
    (ζ : ∀ z : OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I
      (y.u (y.domain.spherePoint ((TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff
        f.val.hom.domainIso).not.2 ha) z)))
    (hs : ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent (⊤ : ℕ∞)
      fun V : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦ (⟨y.u (y.domain.spherePoint
        ((TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff f.val.hom.domainIso).not.2 ha)
          V.proj), ζ V.proj V.snd⟩ : TangentBundle I M))
    (hl : ∀ z, IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
        z).toLinearMap
      ((σ.J ((y.flowLine (y.domain.attachedIndex (f.val.hom.domainIso.toIso.vertexEquiv a))).curve
        (OnePoint.cylinderCoord (y.domain.attachmentPoint
          (f.val.hom.domainIso.toIso.vertexEquiv a))).1)).almostComplexStructureAt
        (y.u (y.domain.spherePoint ((TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff
          f.val.hom.domainIso).not.2 ha) z))).toLinearMap
      (ζ z).toLinearMap) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent (⊤ : ℕ∞)
      (fun V : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦ (⟨x.u (x.domain.spherePoint ha V.proj),
        ((ζ (f.val.hom.domainIso.toIso.componentDiffeomorph a V.proj)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.val.hom.domainIso.toIso.componentDiffeomorph a) V.proj))
          V.snd⟩ : TangentBundle I M)) ∧
      ∀ z, IsComplexAntilinear
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).almostComplexStructureAt
          z).toLinearMap
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).almostComplexStructureAt
            (x.u (x.domain.spherePoint ha z))).toLinearMap
        ((ζ (f.val.hom.domainIso.toIso.componentDiffeomorph a z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.val.hom.domainIso.toIso.componentDiffeomorph a)
            z)).toLinearMap := by
  set ε := f.val.hom.domainIso
  set φ := ε.toIso.componentDiffeomorph a
  set j := SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)
  have hpt (z : OnePoint ℂ) : x.u (x.domain.spherePoint ha z) =
      y.u (y.domain.spherePoint ((TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff ε).not.2
        ha) (φ z)) := by
    rw [← PreTrajectory.Iso.u_puncturedHomeomorph f.val.hom,
      TrajectoryDomain.puncturedHomeomorph_spherePoint]
  refine ⟨?_, fun z ↦ ?_⟩
  · have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) φ := by
      have h := (φ.restrictScalars' ℝ).contMDiff
      rwa [Diffeomorph.coe_restrictScalars'] at h
    refine (hs.comp (hφ.contMDiff_tangentMap (by simp))).congr fun V ↦ ?_
    exact congrArg (fun p ↦ (⟨p, _⟩ : TangentBundle I M)) (hpt V.proj)
  · have hlin : IsComplexLinear (j.almostComplexStructureAt z).toLinearMap
        (j.almostComplexStructureAt (φ z)).toLinearMap
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z).toLinearMap :=
      (isComplexLinearMap_iff_isComplexLinear _ _ _).1
        (isPseudoholomorphicAt_ofComplexManifold_iff.2
          (φ.mdifferentiable (by simp) z)).mfderiv_isComplexLinear
    have hJ : (x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1 =
        (y.flowLine (y.domain.attachedIndex (ε.toIso.vertexEquiv a))).curve
          (OnePoint.cylinderCoord (y.domain.attachmentPoint (ε.toIso.vertexEquiv a))).1 := by
      rw [TrajectoryDomain.cylinderCoord_attachmentPoint_vertexEquiv _ ha,
        PreTrajectory.Iso.cylinderCoord_cylinderScaling, Prod.fst_add,
        TrajectoryDomain.attachedIndex_vertexEquiv, ← SimplexFlowLine.curve_vadd,
        PreTrajectory.Iso.cylinderShift_vadd_flowLine]
    have h := (hl (φ z)).comp_isComplexLinear hlin
    rw [hJ, hpt z]
    exact h

/-- **Regularity is carried along an isomorphism of thickened trajectories.** For an isomorphism
`f : x ⟶ y` and a family `w` of unfoldings at the points `y.b α`, if `x` is regular for the family
carried along `Iso.b_eq` to the points `x.b α`, then `y` is regular for `w`. -/
theorem isRegularAt_of_hom (f : x ⟶ y) (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α))
    (hx : x.IsRegularAt fun α ↦ Iso.b_eq f α ▸ w α) : y.IsRegularAt w := by
  set ε := f.val.hom.domainIso
  set hlen := congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso ε)
  set c := f.val.hom.cylinderShift
  rw [isRegularAt_iff] at hx ⊢
  intro η ζ hηs hηp hηc hζs hζa
  -- the points of the cylinders of `x` under `f`
  have hcyl (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
      x.u (x.domain.cylinderPoint i z) = y.u (y.domain.cylinderPoint (Fin.cast hlen i)
        (z.1 + c i, z.2)) := by
    rw [← PreTrajectory.Iso.u_puncturedHomeomorph f.val.hom,
      PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint]
  -- the targets of `y`, pulled back to `x`
  let η' : ∀ (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ),
      TangentSpace I (x.u (x.domain.cylinderPoint i z)) := fun i z ↦
    η (Fin.cast hlen i) (z.1 + c i, z.2)
  let ζ' : ∀ (a : {a // a ∉ range x.domain.cylinders}) (z : OnePoint ℂ),
      TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace I (x.u (x.domain.spherePoint a.prop z)) :=
    fun a z ↦ (ζ ⟨ε.toIso.vertexEquiv a.val,
        (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff ε).not.2 a.prop⟩
      (ε.toIso.componentDiffeomorph a.val z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ε.toIso.componentDiffeomorph a.val) z)
  have hζ' (a : {a // a ∉ range x.domain.cylinders}) :=
    let a' : {a // a ∉ range y.domain.cylinders} :=
      ⟨ε.toIso.vertexEquiv a.val, (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff ε).not.2
        a.prop⟩
    sphereTarget_comp_mfderiv f a.prop (ζ a') (hζs a') (hζa a')
  obtain ⟨v, hvc, hvs⟩ := hx η' ζ'
    (fun i ↦ by
      refine ((hηs (Fin.cast hlen i)).comp (((contDiff_fst.add
        (contDiff_const (c := c i))).prodMk contDiff_snd).contMDiff)).congr fun z ↦ ?_
      exact congrArg (fun p ↦ (⟨p, η' i z⟩ : TangentBundle I M)) (hcyl i z))
    (fun i z ↦ hηp (Fin.cast hlen i) (z.1 + c i, z.2))
    (fun i ↦ by
      obtain ⟨R, hR⟩ := hηc (Fin.cast hlen i)
      refine ⟨R + |c i|, fun z hz ↦ hR _ ?_⟩
      have := abs_add_le z.1 (c i)
      have := abs_sub_abs_le_abs_sub z.1 (-c i)
      simp only [sub_neg_eq_add, abs_neg] at this
      linarith)
    (fun a ↦ (hζ' a).1) (fun a ↦ (hζ' a).2)
  refine ⟨v.map f, fun i' z' ↦ ?_, fun a' z' ↦ ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, Fin.cast hlen i = i' := ⟨Fin.cast hlen.symm i', by simp⟩
    obtain ⟨s, t⟩ := z'
    have hs : s = s - c i + c i := (sub_add_cancel s (c i)).symm
    rw [hs, cylinderLinearization_map f w v i, hvc i]
  · obtain ⟨a', ha'⟩ := a'
    obtain ⟨a, rfl⟩ := ε.toIso.vertexEquiv.surjective a'
    have ha : a ∉ range x.domain.cylinders :=
      (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff ε).not.1 ha'
    obtain ⟨z, rfl⟩ := (ε.toIso.componentDiffeomorph a).surjective z'
    have hB : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ε.toIso.componentDiffeomorph a) z).IsInvertible := by
      have h := ((ε.toIso.componentDiffeomorph a).restrictScalars' ℝ).isInvertible_mfderiv
        (x := z) (by simp)
      rwa [Diffeomorph.coe_restrictScalars'] at h
    obtain ⟨B, hB⟩ := hB
    have key := (sphereLinearization_map f w v ha z).trans (hvs ⟨a, ha⟩ z)
    rw [← hB] at key
    ext V
    simpa [ζ', ← hB] using congrArg (fun T ↦ T (B.symm V)) key

/-- **Regularity under an isomorphism of thickened trajectories.** For an isomorphism `f : x ⟶ y`
and a family `w` of unfoldings at the points `y.b α`, `x` is regular for the family carried along
`Iso.b_eq` to the points `x.b α` exactly when `y` is regular for `w`. -/
theorem isRegularAt_iff_of_hom (f : x ⟶ y) (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α)) :
    (x.IsRegularAt fun α ↦ Iso.b_eq f α ▸ w α) ↔ y.IsRegularAt w := by
  refine ⟨isRegularAt_of_hom f w, fun hy ↦ isRegularAt_of_hom (inv f) _ ?_⟩
  convert hy
  rename_i α
  generalize_proofs h₁ h₂
  revert h₁ h₂
  generalize w α = u
  revert u
  generalize y.b α = b
  intro u h₁ h₂
  subst h₁
  rfl

/-- **Regularity of thickened trajectories is invariant under isomorphisms.** For an isomorphism
`f : x ⟶ y` of thickened trajectories, `x` is regular for some family of unfoldings at the points
`x.b α` exactly when `y` is regular for some family of unfoldings at the points `y.b α`. -/
theorem exists_isRegularAt_iff_of_hom (f : x ⟶ y) :
    (∃ w : ∀ α : A, α.val.2.chart.Unfolding (x.b α), x.IsRegularAt w) ↔
      ∃ w : ∀ α : A, α.val.2.chart.Unfolding (y.b α), y.IsRegularAt w :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨_, (isRegularAt_iff_of_hom (inv f) w).2 hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨_, (isRegularAt_iff_of_hom f w).2 hw⟩⟩

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
