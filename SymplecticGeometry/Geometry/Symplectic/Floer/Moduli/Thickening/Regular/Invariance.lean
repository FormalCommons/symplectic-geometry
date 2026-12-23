/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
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
the same statements for thickened maps, whose curves are compact and whose structure is fixed,
and its steps follow those of `SymplecticGeometry.StableMap.IsRegularAt.comp_iso`. On a sphere
the differential is handled by the lemmas on `TauCeti.NodalGluing.Iso.realMFDeriv`
(`isComplexAntilinear_comp_realMFDeriv`, `comp_realMFDeriv_injective`).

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

/-- A target of `y` on the image of the cylinder `i`, translated by `cylinderShift f i` in `s`, is
a target of `x` on the cylinder `i`: it is smooth, of period `1` in `t`, and vanishes for `|s|`
large. A step of `isRegularAt_of_hom`. -/
private theorem cylinderTarget_comp_add (f : x ⟶ y) (i : Fin (x.domain.length + 1))
    (η : ∀ z : ℝ × ℝ, TangentSpace I (y.u (y.domain.cylinderPoint
      (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i) z)))
    (hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      (⟨y.u (y.domain.cylinderPoint (Fin.cast (congrArg (· + 1)
        (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i) z), η z⟩ : TangentBundle I M))
    (hp : ∀ z : ℝ × ℝ, η (z.1, z.2 + 1) = η z)
    (hc : ∃ R : ℝ, ∀ z : ℝ × ℝ, R ≤ |z.1| → η z = 0) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z), η (z.1 + f.val.hom.cylinderShift i, z.2)⟩ :
        TangentBundle I M)) ∧
      (∀ z : ℝ × ℝ, η (z.1 + f.val.hom.cylinderShift i, z.2 + 1) =
        η (z.1 + f.val.hom.cylinderShift i, z.2)) ∧
      ∃ R : ℝ, ∀ z : ℝ × ℝ, R ≤ |z.1| → η (z.1 + f.val.hom.cylinderShift i, z.2) = 0 := by
  set c := f.val.hom.cylinderShift i
  refine ⟨?_, fun z ↦ hp (z.1 + c, z.2), ?_⟩
  · refine (hs.comp (((contDiff_fst.add (contDiff_const (c := c))).prodMk
      contDiff_snd).contMDiff)).congr fun z ↦ ?_
    have h := PreTrajectory.Iso.cylinderMap_add_cylinderShift f.val.hom i z.1 z.2
    rw [PreTrajectory.cylinderMap_apply, PreTrajectory.cylinderMap_apply] at h
    exact congrArg (fun p ↦ (⟨p, _⟩ : TangentBundle I M)) h.symm
  · obtain ⟨R, hR⟩ := hc
    refine ⟨R + |c|, fun z hz ↦ hR _ ?_⟩
    exact (le_sub_iff_add_le.2 hz).trans (abs_sub_abs_le_abs_add _ _)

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
  refine ⟨?_, fun z ↦ ?_⟩
  · refine (hs.comp ((φ.contMDiff.restrictScalars' ℝ).contMDiff_tangentMap (by simp))).congr
      fun V ↦ ?_
    exact congrArg (fun p ↦ (⟨p, _⟩ : TangentBundle I M))
      (PreTrajectory.Iso.u_spherePoint f.val.hom ha V.proj).symm
  · rw [PreTrajectory.Iso.curve_attachmentPoint_vertexEquiv f.val.hom
        (PreTrajectory.Iso.cylinderShift_vadd_flowLine f.val.hom) ha,
      ← PreTrajectory.Iso.u_spherePoint f.val.hom ha z,
      ← ε.toIso.realMFDeriv_mk a (z : OnePoint ℂ), ← show (ε.toIso ⟨a, z⟩).snd = φ z from
        congrArg Sigma.snd (ε.toIso.mk_componentDiffeomorph_apply a z).symm]
    exact ε.toIso.isComplexAntilinear_comp_realMFDeriv (z := ⟨a, z⟩) (hl _)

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
  have hη' (i : Fin (x.domain.length + 1)) :=
    cylinderTarget_comp_add f i (η (Fin.cast hlen i)) (hηs _) (hηp _) (hηc _)
  obtain ⟨v, hvc, hvs⟩ := hx η' ζ' (fun i ↦ (hη' i).1) (fun i ↦ (hη' i).2.1)
    (fun i ↦ (hη' i).2.2) (fun a ↦ (hζ' a).1) (fun a ↦ (hζ' a).2)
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
    refine ε.toIso.comp_realMFDeriv_injective ⟨a, z⟩ ?_
    beta_reduce
    rw [ε.toIso.realMFDeriv_mk a (z : OnePoint ℂ)]
    exact (sphereLinearization_map f w v ha z).trans (hvs ⟨a, ha⟩ z)

/-- **Regularity under an isomorphism of thickened trajectories.** For an isomorphism `f : x ⟶ y`
and a family `w` of unfoldings at the points `y.b α`, `x` is regular for the family carried along
`Iso.b_eq` to the points `x.b α` exactly when `y` is regular for `w`. -/
theorem isRegularAt_iff_of_hom (f : x ⟶ y) (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α)) :
    (x.IsRegularAt fun α ↦ Iso.b_eq f α ▸ w α) ↔ y.IsRegularAt w := by
  refine ⟨isRegularAt_of_hom f w, fun hy ↦ isRegularAt_of_hom (inv f) _ ?_⟩
  convert hy
  simp only [eqRec_eq_cast, cast_cast, cast_eq]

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
