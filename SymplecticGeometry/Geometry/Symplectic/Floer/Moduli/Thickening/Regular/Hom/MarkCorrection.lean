/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma

/-!
# The extra marks under an isomorphism of thickened Floer trajectories

Let `e : x.Iso y` be an isomorphism of thickened Floer trajectories, and write
`ι = TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso e.val.hom)` for the
homeomorphism of punctured domains that it induces. This file shows that `ι` matches the extra
marks of `x` and of `y` label by label, that the two trajectories take the same values there, and
that the identifications `x.φ α` and `y.φ α` with the fibres of the chart of a datum `α` have
derivatives related by the derivative of the restriction `Iso.markingIso e α` of `e` to the
segment of `α`. These are the first steps towards the invariance of the regular locus of the
thickened spaces of Floer trajectories under isomorphisms ([Pardon2016], §10 and Appendix C).

## Main results

* `Floer.ThickenedTrajectory.Iso.puncturedHomeomorph_extraMarkPoint`: `ι` sends the `k`-th
  extra mark of `x` for `α` to the `k`-th extra mark of `y` for `α`; this is the condition
  `KeepsThickening.domainIso_segmentIncl_marking_point_inr` read on the glued curves.
* `Floer.ThickenedTrajectory.Iso.map_extraMarkPoint`, `Iso.u_extraMarkPoint`,
  `Iso.simplexCoord_extraMarkPoint`, `Iso.faceMap_extraMarkPoint`: the maps `w`, the maps `u`,
  the simplex coordinates and the maps read through a face of `x` and of `y` agree at the two
  marks, by `PreTrajectory.Iso.map_puncturedHomeomorph`.
* `Floer.ThickenedTrajectory.Iso.mfderiv_φ_eq_comp_markingIso`: the real derivative of `x.φ α` at
  a point `z` of the segment is that of `y.φ α` at `Iso.markingIso e α z`, composed with the real
  derivative of `Iso.markingIso e α` at `z`. The proof generalizes the base point `y.b α` and
  substitutes the equality `Iso.sigma_mk_b_trans_φ` of base points and identifications, then
  applies the chain rule `TauCeti.NodalGluing.Iso.realMFDeriv_trans`; it adapts the proof of
  `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_φ_eq_comp_hom` to thickened trajectories,
  where the isomorphism keeps every label, so that no permutation enters.
* `Floer.ThickenedTrajectory.Iso.faceMap_spherePoint_markingIso`: on a component of the segment
  of `α` that is not a cylinder, the map of `y` read through a face, composed with
  `Iso.markingIso e α`, is that of `x`, since `ι` acts there through `Iso.markingIso e α`.
* `Floer.ThickenedTrajectory.Iso.mfderiv_faceMap_spherePoint_markingIso`: the chain rule for the
  maps read through a face on corresponding components that are not cylinders. The derivative of
  `Iso.markingIso e α` at a point of the segment is that of its restriction to the component of
  the point (`TauCeti.mfderiv_sigma`).
* `Floer.ThickenedTrajectory.Iso.mfderiv_markCorrection_of_notMem_range`: when the `k`-th extra
  mark of `x` for `α` lies on a component that is not a cylinder, the real derivative of
  `Iso.markingIso e α` at the mark sends `x.markCorrection α k d` to `y.markCorrection α k d`.
  Both are the corrections `ThickenedTrajectory.sphereMarkCorrection` of the maps read through
  the face of `α` on the components of the two marks; the image of the correction of `x`
  satisfies the condition that characterizes that of `y`
  (`ThickenedTrajectory.eq_sphereMarkCorrection_of_mfderiv_add_mem_ker`) by the chain rule above,
  since the two maps take the same value at the marks and the displacement read through the face
  is the same for `x` and `y`. The map of `y` read through the face is differentiable at the
  mark because it is transverse to the divisor there. The proof adapts that of
  `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_markCorrection` to thickened trajectories,
  where the isomorphism keeps every label and the correction lives on one component.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer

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

namespace Iso

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x y : ThickenedTrajectory σ p q h 𝔰 A}

/-- **An isomorphism of thickened trajectories matches the extra marks**: the homeomorphism of
punctured domains that it induces sends the `k`-th extra mark of `x` for a datum `α` to the
`k`-th extra mark of `y` for `α`. -/
@[simp]
theorem puncturedHomeomorph_extraMarkPoint (e : x.Iso y) (α : A) (k : Fin α.val.2.r) :
    TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso e.val.hom)
        (x.extraMarkPoint α k) = y.extraMarkPoint α k := by
  ext1
  rw [TrajectoryDomain.coe_puncturedHomeomorph_apply, coe_extraMarkPoint, coe_extraMarkPoint,
    NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso,
    e.keepsThickening.domainIso_segmentIncl_marking_point_inr]

/-- **The maps `w` agree at the extra marks**: an isomorphism of thickened trajectories gives the
`k`-th extra mark of `y` for `α` the value of the map `w` of `x` at the `k`-th extra mark of `x`
for `α`. -/
theorem map_extraMarkPoint (e : x.Iso y) (α : A) (k : Fin α.val.2.r) :
    y.map (y.extraMarkPoint α k) = x.map (x.extraMarkPoint α k) := by
  rw [← e.puncturedHomeomorph_extraMarkPoint α k, PreTrajectory.Iso.map_puncturedHomeomorph]

/-- **The maps `u` agree at the extra marks** of two isomorphic thickened trajectories. -/
theorem u_extraMarkPoint (e : x.Iso y) (α : A) (k : Fin α.val.2.r) :
    y.u (y.extraMarkPoint α k) = x.u (x.extraMarkPoint α k) := by
  rw [← e.puncturedHomeomorph_extraMarkPoint α k, PreTrajectory.Iso.u_puncturedHomeomorph]

/-- **The simplex coordinates agree at the extra marks** of two isomorphic thickened
trajectories. -/
theorem simplexCoord_extraMarkPoint (e : x.Iso y) (α : A) (k : Fin α.val.2.r) :
    y.domain.simplexCoord y.flowLine (y.extraMarkPoint α k) =
      x.domain.simplexCoord x.flowLine (x.extraMarkPoint α k) := by
  rw [← PreTrajectory.snd_snd_map, ← PreTrajectory.snd_snd_map, e.map_extraMarkPoint α k]

/-- **The maps read through a face agree at the extra marks** of two isomorphic thickened
trajectories, for every face `e'` of the simplex. -/
theorem faceMap_extraMarkPoint (e : x.Iso y) {m : ℕ} (e' : Fin (m + 1) → Fin (n + 1)) (α : A)
    (k : Fin α.val.2.r) :
    y.faceMap e' (y.extraMarkPoint α k) = x.faceMap e' (x.extraMarkPoint α k) := by
  rw [PreTrajectory.faceMap_def, PreTrajectory.faceMap_def, ← PreTrajectory.fst_map,
    ← PreTrajectory.fst_map, ← PreTrajectory.snd_snd_map, ← PreTrajectory.snd_snd_map,
    e.map_extraMarkPoint α k]

/-- **The derivative of `x.φ α` through an isomorphism of thickened trajectories.** For an
isomorphism `e : x.Iso y`, a datum `α` and a point `z` of the segment of `α`, the real derivative
of `x.φ α` at `z` is that of `y.φ α` at `Iso.markingIso e α z` composed with the real derivative
of `Iso.markingIso e α` at `z`, all three read as maps `ℂ →L[ℝ] ℂ`. -/
theorem mfderiv_φ_eq_comp_markingIso (e : x.Iso y) (α : A)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (y.φ α) (e.markingIso α z)).comp
        ((e.markingIso α).toIso.realMFDeriv z) := by
  -- Generalize the base point `y.b α`, so that the equality of base points can be substituted.
  have key : ∀ {b} (ψ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (y.marking α)
      (α.val.2.chart.fibre b).marking),
      (⟨b, (e.markingIso α).trans ψ⟩ :
        Σ b, AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (α.val.2.chart.fibre b).marking) =
        ⟨x.b α, x.φ α⟩ →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (e.markingIso α z)).comp
          ((e.markingIso α).toIso.realMFDeriv z) := by
    intro b ψ hψ
    obtain ⟨hb, hψ⟩ := Sigma.mk.inj_iff.1 hψ
    subst hb
    rw [← eq_of_heq hψ, ← AuxiliaryIso.coe_toIso, AuxiliaryIso.toIso_trans,
      ← Iso.realMFDeriv_def, ← AuxiliaryIso.coe_toIso ψ, ← Iso.realMFDeriv_def]
    exact Iso.realMFDeriv_trans _ ψ.toIso z
  exact key (y.φ α) (e.sigma_mk_b_trans_φ α)

/-- **The maps read through a face agree on corresponding components that are not cylinders.**
For an isomorphism `e : x.Iso y`, a datum `α` and a point `w` of the segment of `α` in `x`,
whose component `v` of the domain of `x` is not a cylinder, and whose image under
`Iso.markingIso e α` lies on the component `v'` of the domain of `y`, which is not a cylinder
either, the map of `y` read through a face `e'` at the point of `v'` of the position of that
image is the map of `x` read through `e'` at the point of `v` of the position of `w`. -/
theorem faceMap_spherePoint_markingIso (e : x.Iso y) {m : ℕ} (e' : Fin (m + 1) → Fin (n + 1))
    (α : A) (w : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    {v : x.domain.V} (hv : v ∉ Set.range x.domain.cylinders)
    (hw : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) w).1 = v)
    {v' : y.domain.V} (hv' : v' ∉ Set.range y.domain.cylinders)
    (hw' : (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α)
      (e.markingIso α w)).1 = v') :
    y.faceMap e' (y.domain.spherePoint hv'
        (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α) (e.markingIso α w)).2) =
      x.faceMap e' (x.domain.spherePoint hv
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) w).2) := by
  subst hw hw'
  have hpt : y.domain.spherePoint hv'
      (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α) (e.markingIso α w)).2 =
      TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso e.val.hom)
        (x.domain.spherePoint hv
          (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) w).2) := by
    ext1
    rw [TrajectoryDomain.coe_puncturedHomeomorph_apply, TrajectoryDomain.coe_spherePoint,
      TrajectoryDomain.coe_spherePoint, NodalGluing.Iso.gluedCurveHomeomorph_mk,
      AuxiliaryIso.coe_toIso, segmentIncl_markingIso_apply]
  rw [hpt, PreTrajectory.faceMap_def, PreTrajectory.faceMap_def, ← PreTrajectory.fst_map,
    ← PreTrajectory.fst_map, PreTrajectory.Iso.map_puncturedHomeomorph]

/-- **The chain rule on a component that is not a cylinder.** In the situation of
`faceMap_spherePoint_markingIso`, if the map of `y` read through the face `e'` on the component
`v'` is differentiable at the position of the image of `w`, then its derivative there, composed
with the real derivative of `Iso.markingIso e α` at `w`, is the derivative of the map of `x` read
through `e'` on the component `v` at the position of `w`. -/
theorem mfderiv_faceMap_spherePoint_markingIso (e : x.Iso y) {m : ℕ}
    (e' : Fin (m + 1) → Fin (n + 1)) (α : A)
    (w : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    {v : x.domain.V} (hv : v ∉ Set.range x.domain.cylinders)
    (hw : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) w).1 = v)
    {v' : y.domain.V} (hv' : v' ∉ Set.range y.domain.cylinders)
    (hw' : (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α)
      (e.markingIso α w)).1 = v')
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
      (fun ξ ↦ y.faceMap e' (y.domain.spherePoint hv' ξ)) (e.markingIso α w).2)
    (a : TangentSpace 𝓘(ℝ, ℂ) w) :
    mfderiv 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
        (fun ξ ↦ y.faceMap e' (y.domain.spherePoint hv' ξ)) (e.markingIso α w).2
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) w a) =
      mfderiv 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
        (fun ξ ↦ x.faceMap e' (x.domain.spherePoint hv ξ)) w.2 a := by
  obtain ⟨w₁, w₂⟩ := w
  -- the maps of normalizations of the segments keep the component and the position
  have hx (ξ : OnePoint ℂ) := TrajectoryDomain.segmentIncl_mk (x.start_lt_stop α) w₁ ξ
  have hy (W : Σ _ : (y.domain.segment (y.start α) (y.stop α) (y.start_lt_stop α)).V,
      OnePoint ℂ) : (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α) W).2 = W.2 :=
    congrArg Sigma.snd (TrajectoryDomain.segmentIncl_mk _ W.1 W.2)
  have hfst (ξ : OnePoint ℂ) : (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α)
      (e.markingIso α ⟨w₁, ξ⟩)).1 =
        (PreTrajectory.Iso.domainIso e.val.hom).toIso.vertexEquiv w₁.val := by
    rw [segmentIncl_markingIso_apply, hx, ← AuxiliaryIso.coe_toIso, NodalGluing.Iso.fst_apply]
  -- on the component `w₁`, the map of `y` read through the isomorphism is that of `x`
  set G : (Σ _ : (y.domain.segment (y.start α) (y.stop α) (y.start_lt_stop α)).V, OnePoint ℂ) →
      M × AddCircle (1 : ℝ) × (Fin m → ℝ) := fun W ↦ y.faceMap e' (y.domain.spherePoint hv' W.2)
  have hcomp :
      G ∘ e.markingIso α ∘ Sigma.mk w₁ = fun ξ ↦ x.faceMap e' (x.domain.spherePoint hv ξ) :=
    funext fun ξ ↦ by
      have h := e.faceMap_spherePoint_markingIso e' α ⟨w₁, ξ⟩ hv
        ((congrArg Sigma.fst (hx ξ)).trans ((congrArg Sigma.fst (hx w₂)).symm.trans hw)) hv'
        ((hfst ξ).trans ((hfst w₂).symm.trans hw'))
      rwa [hy, hx] at h
  have h1 := mfderiv_sigma (I := 𝓘(ℝ, ℂ)) (I' := I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
    G (i := (e.markingIso α ⟨w₁, w₂⟩).1) (e.markingIso α ⟨w₁, w₂⟩).2
  have h2 := mfderiv_sigma (I := 𝓘(ℝ, ℂ)) (I' := I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
    (G ∘ e.markingIso α) (i := w₁) w₂
  rw [Function.comp_assoc, hcomp] at h2
  have hΨ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) ⟨w₁, w₂⟩ := by
    simpa using (e.markingIso α).toIso.mdifferentiableAt_real ⟨w₁, w₂⟩
  have hG : MDifferentiableAt 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ))) G
      (e.markingIso α ⟨w₁, w₂⟩) :=
    mdifferentiableAt_sigma_iff.2 hd
  have h3 := mfderiv_comp (g := G) _ hG hΨ
  exact ((DFunLike.congr_fun h1 _).symm.trans (DFunLike.congr_fun h3 a).symm).trans
    (DFunLike.congr_fun h2 a)

/-- **The mark correction of a mark on a sphere under an isomorphism of thickened trajectories.**
For an isomorphism `e : x.Iso y`, a datum `α` and a label `k` whose extra mark of `x` lies on a
component that is not a cylinder, the real derivative of the restriction `Iso.markingIso e α` at
the `k`-th extra mark of `x` sends the correction `x.markCorrection α k d` of a displacement `d`
to the correction `y.markCorrection α k d`; the displacement is read at the value of `u` at the
mark, which is the same for `x` and `y` (`Iso.u_extraMarkPoint`). -/
theorem mfderiv_markCorrection_of_notMem_range (e : x.Iso y) (α : A) (k : Fin α.val.2.r)
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∉ Set.range x.domain.cylinders)
    (d : TangentSpace I (y.u (y.extraMarkPoint α k)) × (Fin n → ℝ)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) ((x.marking α).point (.inr k))
        (x.markCorrection α k d) = y.markCorrection α k d := by
  set z := (x.marking α).point (.inr k)
  set z' := (y.marking α).point (.inr k)
  have hz' : e.markingIso α z = z' := markingIso_apply_point e α _
  -- the maps of normalizations of the segments keep the position
  have hsnd : ∀ w, (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α) w).2 = w.2 :=
    fun w ↦ congrArg Sigma.snd (TrajectoryDomain.segmentIncl_mk _ w.1 w.2)
  have hsndx : ∀ w, (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) w).2 =
      w.2 :=
    fun w ↦ congrArg Sigma.snd (TrajectoryDomain.segmentIncl_mk _ w.1 w.2)
  -- the mark of `y` lies on the image of the component of the mark of `x`, not a cylinder either
  have hv' : (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α) z').1 ∉
      Set.range y.domain.cylinders := by
    rw [← hz', segmentIncl_markingIso_apply, ← AuxiliaryIso.coe_toIso, NodalGluing.Iso.fst_apply]
    exact (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff _).not.2 hv
  have hw' : (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α)
      (e.markingIso α z)).1 =
        (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α) z').1 := by
    rw [hz']
  -- `d` is read at `y.u` of the mark of `y`, and `x.markCorrection` takes it at the equal point
  -- `x.u` of the mark of `x`; `rw` does not identify the two tangent spaces, so the equation is
  -- named first
  have hx := x.markCorrection_of_notMem_range α k hv d
  rw [hx, y.markCorrection_of_notMem_range α k hv']
  set Fx := fun ξ ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hv ξ)
  set Fy := fun ξ ↦ y.faceMap α.val.fst.val.e (y.domain.spherePoint hv' ξ)
  have hFz : Fy (e.markingIso α z).2 = Fx z.2 := by
    have h := e.faceMap_spherePoint_markingIso α.val.fst.val.e α z hv rfl hv' hw'
    rwa [hsnd, hsndx] at h
  -- `Fy` is differentiable at the mark of `y`, since it is transverse to the divisor there
  have hFyd : MDifferentiableAt 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ))) Fy
      (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α) z').2 := by
    by_contra hnd
    obtain ⟨p₀, hp₀, hFp₀⟩ := y.faceMap_spherePoint_mem_divisor hv'
    obtain ⟨c⟩ := isDivisorModel_iff.1 α.val.2.isDivisorModel_divisor p₀ hp₀
    refine not_isTransverseAt_of_rank_mfderiv_le_one (f := Fy) ⟨p₀, hp₀, hFp₀⟩ c
      (by simp only [Fy]; exact hFp₀ ▸ c.mem_source) ?_
      (y.isTransverseAt_sphere_extraMark hv')
    rw [mfderiv_zero_of_not_mdifferentiableAt hnd, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.rank_zero]
    exact zero_le_one
  rw [hsnd, ← hz'] at hFyd
  -- a chart of the divisor at the common value of `Fx` and `Fy` at the marks
  obtain ⟨p₀, hp₀, hFp₀⟩ := x.faceMap_spherePoint_mem_divisor hv
  obtain ⟨c⟩ := isDivisorModel_iff.1 α.val.2.isDivisorModel_divisor p₀ hp₀
  have hsrc : x.faceMap α.val.fst.val.e (x.domain.spherePoint hv
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z).2) ∈ c.chart.source :=
    hFp₀ ▸ c.mem_source
  have hsrc' : Fy (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α) z').2 ∈
      c.chart.source := by
    rw [hsnd, ← hz', hFz, ← hsndx]
    exact hsrc
  refine y.eq_sphereMarkCorrection_of_mfderiv_add_mem_ker hv' c hsrc' ?_
  have h0 := x.mfderiv_sphereMarkCorrection_add_mem_ker hv c hsrc d
  rw [hsndx] at h0
  -- the displacement read through the face does not depend on the trajectory or the point
  have hdisp : ∀ (P : y.domain.punctured) (P' : x.domain.punctured) (d' : E × (Fin n → ℝ)),
      y.markDisplacement α P d' = x.markDisplacement α P' d' := fun P P' ⟨v, w⟩ ↦
    (y.markDisplacement_apply α P v w).trans (x.markDisplacement_apply α P' v w).symm
  -- the point `(e.markingIso α z).2` is generalized, so that it can be replaced by the position of
  -- the mark of `y`, on which `hv'` depends
  have key : ∀ q, (e.markingIso α z).2 = q →
      mfderiv 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ))) Fy q
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) z (x.sphereMarkCorrection hv d)) +
        y.markDisplacement α (y.domain.spherePoint hv' q) d ∈ (c.normalDeriv _).ker := by
    rintro _ rfl
    -- the arguments are typed by the tangent spaces at `(x.domain.segmentIncl … z).2` and at
    -- `z.2`, both `ℂ`, which `rw` does not identify
    erw [e.mfderiv_faceMap_spherePoint_markingIso α.val.fst.val.e α z hv rfl hv' hw' hFyd, hFz,
      hdisp]
    exact h0
  refine key _ ?_
  rw [hsnd, hz']

end Iso

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
