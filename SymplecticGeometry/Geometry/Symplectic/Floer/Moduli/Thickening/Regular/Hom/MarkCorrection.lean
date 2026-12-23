/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# Fibre identifications and mark corrections under isomorphisms of thickened Floer trajectories

Let `e : x.Iso y` be an isomorphism of thickened Floer trajectories and `α` a datum. This file
shows that the identifications `x.φ α` and `y.φ α` with the fibres of the chart of `α` have
derivatives related by the derivative of the restriction `Iso.markingIso e α` of `e` to the
segment of `α`. It then shows that the derivative of `Iso.markingIso e α` at an extra mark of
`x` sends the correction `ThickenedTrajectory.markCorrection` of a displacement for `x` to that
for `y`, both when the mark lies on a cylinder and when it lies on a component that is not a
cylinder. With the extra marks under an isomorphism
(`Floer.ThickenedTrajectory.Iso.puncturedHomeomorph_extraMarkPoint` and the value lemmas next to
it, in `Thickening/ExtraMark.lean`), it concludes that the motion of the extra marks
`ThickenedTrajectory.markDirection` of `x`, for a map and a simplex coordinate pulled back from
`y` along `e`, is that of `y`. These are steps towards the invariance of the regular locus
of the thickened spaces of Floer trajectories under isomorphisms ([Pardon2016], §10 and
Appendix C).

## Main results

* `Floer.ThickenedTrajectory.Iso.segmentIncl_marking_point_inr_eq_cylinders`,
  `Iso.cylinderPoint_eq_extraMarkPoint`: if the `k`-th extra mark of `x` lies on the cylinder `i`
  at coordinates `r`, that of `y` lies on the cylinder of `y` of the same index, at the
  coordinates `(r.1 + cylinderShift e i, r.2)` (`PreTrajectory.Iso.cylinderShift`).
* `Floer.ThickenedTrajectory.Iso.faceMap_cylinderPoint`, `Iso.mfderiv_faceMap_cylinderPoint`: on
  a cylinder, the maps of `x` and of `y` read through a face differ by that translation in `s`,
  so their derivatives at corresponding points agree (`TauCeti.mfderiv_comp_add_right`).
* `Floer.ThickenedTrajectory.Iso.mfderiv_φ_eq_comp_markingIso`: the real derivative of `x.φ α` at
  a point `z` of the segment is that of `y.φ α` at `Iso.markingIso e α z`, composed with the real
  derivative of `Iso.markingIso e α` at `z`. The derivative at `z`, as a map `ℂ →L[ℝ] ℂ`,
  depends only on the dependent pair of the base point and the identification, so the equality
  `Iso.sigma_mk_b_trans_φ` of such pairs reduces the claim to the chain rule
  `TauCeti.NodalGluing.AuxiliaryIso.mfderiv_trans`; it adapts the proof of
  `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_φ_eq_comp_hom` to thickened trajectories,
  where the isomorphism keeps every label, so that no permutation enters.
* `Floer.ThickenedTrajectory.Iso.markingIso_mk_cylinderExp`,
  `Floer.ThickenedTrajectory.Iso.mfderiv_markingIso_cylinderExpDeriv`: on a component of the
  segment that is the cylinder `i`, `Iso.markingIso e α` is the translation by
  `PreTrajectory.Iso.cylinderShift` in the coordinate `s`, so its real derivative sends the
  derivative `OnePoint.cylinderExpDeriv r` of the cylinder coordinates at `r` to that at the
  translated point. The proof is the chain rule along `(s, t) ↦ e^{2π(s + i t)}`
  (`OnePoint.hasMFDerivAt_coe_cylinderExp_mk`, `TauCeti.hasMFDerivAt_sigmaMk`), with Tau Ceti's
  `TauCeti.mfderiv_comp_add_right` for the translation.
* `Floer.ThickenedTrajectory.Iso.mfderiv_markCorrection_of_mem_range`: when the `k`-th extra mark
  of `x` lies on a cylinder, the real derivative of `Iso.markingIso e α` at the mark sends the
  correction `x.markCorrection α k d` to `y.markCorrection α k d`. By the items on cylinders, the
  corrections in the coordinates `(s, t)` agree
  (`ThickenedTrajectory.cylinderMarkCorrection_eq_of_mfderiv_eq`), and
  `markCorrection_eq_of_cylinderPoint_eq` with the previous item concludes. This adapts the proof
  of `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_markCorrection`, where the derivative of
  the isomorphism enters through the chain rule for `u` and the uniqueness of the correction, to
  the cylinders of thickened trajectories, where the correction is read in the coordinates
  `(s, t)`.
* `Floer.ThickenedTrajectory.Iso.faceMap_spherePoint_markingIso`: on a component of the segment
  of `α` that is not a cylinder, the map of `y` read through a face, composed with
  `Iso.markingIso e α`, is that of `x`, since `ι` acts there through `Iso.markingIso e α`.
* `Floer.ThickenedTrajectory.Iso.mfderiv_faceMap_spherePoint_markingIso`: the chain rule for the
  maps read through a face on corresponding components that are not cylinders, which are smooth
  there (`PreTrajectory.contMDiff_faceMap_spherePoint`). The derivative of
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
  mark since it is smooth on a sphere (`PreTrajectory.contMDiff_faceMap_spherePoint`). The proof
  adapts that of
  `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_markCorrection` to thickened trajectories,
  where the isomorphism keeps every label and the correction lives on one component.
* `Floer.ThickenedTrajectory.Iso.mfderiv_markCorrection`: the two cases together. For every
  extra mark of `x`, the real derivative of `Iso.markingIso e α` at the mark sends
  `x.markCorrection α k d` to `y.markCorrection α k d`. This is the analogue of
  `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_markCorrection` for thickened trajectories,
  without the permutation of the labels.
* `Floer.ThickenedTrajectory.Iso.markDirection_comp_puncturedHomeomorph`: for a map `u` and a
  simplex coordinate `s` on the punctured domain of `y`, the motion of the extra marks of `x` for
  `u` and `s` composed with the homeomorphism of punctured domains of `e` is that of `y` for `u`
  and `s`. The marks, the values of `x.u` and `y.u` there and the simplex coordinates there
  correspond (`Iso.puncturedHomeomorph_extraMarkPoint`, `Iso.u_extraMarkPoint`,
  `Iso.simplexCoord_extraMarkPoint`), so both displacements are the same; the derivative of
  `x.φ α` factors through `Iso.markingIso e α` (`Iso.mfderiv_φ_eq_comp_markingIso`), whose
  derivative carries the correction of `x` to that of `y` (`Iso.mfderiv_markCorrection`). The
  proof adapts that of `SymplecticGeometry.StableMap.ThickenedMap.markDirection_comp_perm_symm_hom`
  to thickened trajectories, where no permutation enters and the base points of `x` and `y` agree
  (`Iso.b_eq`), so that no identification of fibres appears.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup Set TauCeti TauCeti.NodalGluing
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

/-! #### Marks on cylinders -/

/-- **An isomorphism of thickened trajectories matches the cylinders of the extra marks**: if the
`k`-th extra mark of `x` for `α` lies on the cylinder `i` of `x`, the `k`-th extra mark of `y` for
`α` lies on the cylinder of `y` of the same index. -/
theorem segmentIncl_marking_point_inr_eq_cylinders (e : x.Iso y) {α : A} {k : Fin α.val.2.r}
    {i : Fin (x.domain.length + 1)}
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i) :
    (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α)
      ((y.marking α).point (.inr k))).1 = y.domain.cylinders (Fin.cast (congrArg (· + 1)
        (TrajectoryDomain.length_eq_of_iso (PreTrajectory.Iso.domainIso e.val.hom))) i) := by
  rw [← markingIso_apply_point e α (.inr k), segmentIncl_markingIso_apply,
    ← AuxiliaryIso.coe_toIso, NodalGluing.Iso.fst_apply, hk,
    TrajectoryDomain.vertexEquiv_cylinders]

/-- **An isomorphism of thickened trajectories translates the coordinates of the extra marks on a
cylinder**: if the `k`-th extra mark of `x` for `α` is the point of coordinates `r` of the
cylinder `i` of `x`, the `k`-th extra mark of `y` for `α` is the point of coordinates
`(r.1 + cylinderShift e i, r.2)` of the cylinder of `y` of the same index. -/
theorem cylinderPoint_eq_extraMarkPoint (e : x.Iso y) {α : A} {k : Fin α.val.2.r}
    {i : Fin (x.domain.length + 1)} {r : ℝ × ℝ}
    (hr : x.domain.cylinderPoint i r = x.extraMarkPoint α k) :
    y.domain.cylinderPoint (Fin.cast (congrArg (· + 1)
        (TrajectoryDomain.length_eq_of_iso (PreTrajectory.Iso.domainIso e.val.hom))) i)
        (r.1 + e.val.hom.cylinderShift i, r.2) = y.extraMarkPoint α k := by
  rw [← PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint, hr,
    e.puncturedHomeomorph_extraMarkPoint]

/-- **The maps read through a face agree on the cylinders up to the translation in `s`**: for an
isomorphism `e : x.Iso y` and every face `e'` of the simplex, the map of `y` read through `e'` at
the point of coordinates `(r.1 + cylinderShift e i, r.2)` of the cylinder of `y` of index `i` is
the map of `x` read through `e'` at the point of coordinates `r` of the cylinder `i` of `x`. -/
theorem faceMap_cylinderPoint (e : x.Iso y) {m : ℕ} (e' : Fin (m + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (r : ℝ × ℝ) :
    y.faceMap e' (y.domain.cylinderPoint (Fin.cast (congrArg (· + 1)
        (TrajectoryDomain.length_eq_of_iso (PreTrajectory.Iso.domainIso e.val.hom))) i)
        (r.1 + e.val.hom.cylinderShift i, r.2)) =
      x.faceMap e' (x.domain.cylinderPoint i r) := by
  rw [← PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint,
    PreTrajectory.Iso.faceMap_puncturedHomeomorph]

/-- **The derivatives of the maps read through a face agree on the cylinders**: for an isomorphism
`e : x.Iso y` and every face `e'` of the simplex, the derivative of the map of `x` read through
`e'` on the cylinder `i`, at `r`, is that of the map of `y` read through `e'` on the cylinder of
the same index, at `(r.1 + cylinderShift e i, r.2)`, since the two maps differ by a translation. -/
theorem mfderiv_faceMap_cylinderPoint (e : x.Iso y) {m : ℕ} (e' : Fin (m + 1) → Fin (n + 1))
    (i : Fin (x.domain.length + 1)) (r : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
        (fun p ↦ x.faceMap e' (x.domain.cylinderPoint i p)) r =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
        (fun p ↦ y.faceMap e' (y.domain.cylinderPoint (Fin.cast (congrArg (· + 1)
          (TrajectoryDomain.length_eq_of_iso (PreTrajectory.Iso.domainIso e.val.hom))) i) p))
        (r.1 + e.val.hom.cylinderShift i, r.2) := by
  have hs (p : ℝ × ℝ) : p + (e.val.hom.cylinderShift i, 0) =
      (p.1 + e.val.hom.cylinderShift i, p.2) := Prod.ext rfl (add_zero p.2)
  have hfun : (fun p ↦ x.faceMap e' (x.domain.cylinderPoint i p)) = fun p ↦
      y.faceMap e' (y.domain.cylinderPoint (Fin.cast (congrArg (· + 1)
        (TrajectoryDomain.length_eq_of_iso (PreTrajectory.Iso.domainIso e.val.hom))) i)
        (p + (e.val.hom.cylinderShift i, 0))) :=
    funext fun p ↦ by rw [hs, e.faceMap_cylinderPoint]
  rw [hfun]
  refine (TauCeti.mfderiv_comp_add_right (fun q ↦ y.faceMap e' (y.domain.cylinderPoint
    (Fin.cast (congrArg (· + 1)
      (TrajectoryDomain.length_eq_of_iso (PreTrajectory.Iso.domainIso e.val.hom))) i) q))
    r (e.val.hom.cylinderShift i, 0)).trans ?_
  rw [hs r]

/-- **The derivative of `x.φ α` through an isomorphism of thickened trajectories.** For an
isomorphism `e : x.Iso y`, a datum `α` and a point `z` of the segment of `α`, the real derivative
of `x.φ α` at `z` is that of `y.φ α` at `Iso.markingIso e α z` composed with the real derivative
of `Iso.markingIso e α` at `z`, all three read as maps `ℂ →L[ℝ] ℂ`. -/
theorem mfderiv_φ_eq_comp_markingIso (e : x.Iso y) (α : A)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (y.φ α) (e.markingIso α z)).comp
        ((e.markingIso α).toIso.realMFDeriv z) := by
  -- `x.φ α` is `e.markingIso α` followed by `y.φ α`, over the same point of the base
  -- (`Iso.sigma_mk_b_trans_φ`); the real derivative at `z`, read in `ℂ →L[ℝ] ℂ`, depends only on
  -- the dependent pair. `@id (ℂ →L[ℝ] ℂ)` gives the derivatives of all pairs one type: each is
  -- typed by tangent spaces at points that depend on the pair, which are `ℂ` only once
  -- `TangentSpace` is unfolded, and a type ascription does not do that here.
  refine (congrArg (fun s : Σ b, AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α)
      (α.val.2.chart.fibre b).marking ↦ @id (ℂ →L[ℝ] ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.2 z))
    (e.sigma_mk_b_trans_φ α)).symm.trans ?_
  beta_reduce
  rw [AuxiliaryIso.mfderiv_trans, Iso.realMFDeriv_def]
  -- `rfl`: `Iso.realMFDeriv` types its codomain as the tangent space at the component point
  -- `(e z).2`, while `mfderiv` on the sigma type uses the tangent space at `e z`. Both are `ℂ`,
  -- so the two sides agree only once `TangentSpace` is unfolded.
  rfl

/-! #### On a cylinder, the restriction to a segment is a translation in `s` -/

/-- **On a cylinder, the restriction of an isomorphism to the segment of a datum is a translation
in `s`.** If a component `v` of the segment of `α` is the cylinder `i` of `x`, the restriction
`Iso.markingIso e α` carries the point `e^{2π(s + i t)}` of `v` to the point
`e^{2π(s + cylinderShift e i + i t)}` of the image of `v`. -/
theorem markingIso_mk_cylinderExp (e : x.Iso y) (α : A)
    (v : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V)
    {i : Fin (x.domain.length + 1)} (hv : v.val = x.domain.cylinders i) (r : ℝ × ℝ) :
    e.markingIso α ⟨v, ((Complex.cylinderExp (r.1, (r.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ =
      ⟨(e.markingIso α).toIso.vertexEquiv v,
        ((Complex.cylinderExp (r.1 + e.val.hom.cylinderShift i, (r.2 : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ)⟩ := by
  -- the components of the two segments are typed as subtypes of the components of the domains
  have hx (w : OnePoint ℂ) : x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ⟨v, w⟩ = ⟨v.val, w⟩ := TrajectoryDomain.segmentIncl_mk _ v w
  have hy (w : OnePoint ℂ) : y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α)
      ⟨(e.markingIso α).toIso.vertexEquiv v, w⟩ =
        ⟨(PreTrajectory.Iso.domainIso e.val.hom).toIso.vertexEquiv v.val, w⟩ := by
    rw [toIso_markingIso, ← TrajectoryDomain.coe_vertexEquiv_segmentIso_apply]
    exact TrajectoryDomain.segmentIncl_mk _ _ w
  refine y.domain.injective_segmentIncl (y.start_lt_stop α) ?_
  rw [segmentIncl_markingIso_apply, hx, hy, hv, ← AuxiliaryIso.coe_toIso,
    ← NodalGluing.Iso.mk_componentDiffeomorph_apply,
    PreTrajectory.Iso.componentDiffeomorph_cylinders_cylinderExp]

/-- **The derivative of the restriction of an isomorphism along the cylinder coordinates.** If the
point `z` of the segment of `α` lies on the cylinder `i` of `x`, at the position
`e^{2π(s + i t)}` of `r = (s, t)`, the real derivative of `Iso.markingIso e α` at `z` sends the
derivative `OnePoint.cylinderExpDeriv r u` of the cylinder coordinates at `r` to the derivative
of the cylinder coordinates at `(s + cylinderShift e i, t)`, applied to the same `u`. -/
theorem mfderiv_markingIso_cylinderExpDeriv (e : x.Iso y) (α : A)
    {z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ}
    {i : Fin (x.domain.length + 1)} (hz : z.1.val = x.domain.cylinders i) {r : ℝ × ℝ}
    (hr : z.2 = ((Complex.cylinderExp (r.1, (r.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ))
    (u : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) z (OnePoint.cylinderExpDeriv r u) =
      OnePoint.cylinderExpDeriv (r.1 + e.val.hom.cylinderShift i, r.2) u := by
  obtain ⟨v, w⟩ := z
  obtain rfl : w = _ := hr
  set δ : ℝ × ℝ := (e.val.hom.cylinderShift i, 0)
  have hrδ (p : ℝ × ℝ) : p + δ = (p.1 + e.val.hom.cylinderShift i, p.2) :=
    Prod.ext rfl (add_zero p.2)
  -- the cylinder coordinates, read on a component of a segment
  have hg {V : Type} (v' : V) (p : ℝ × ℝ) :
      HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun p : ℝ × ℝ ↦ (⟨v',
        ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :
          Σ _ : V, OnePoint ℂ)) p (OnePoint.cylinderExpDeriv p) :=
    (hasMFDerivAt_sigmaMk (M := fun _ : V ↦ OnePoint ℂ) v' _).comp p
      (OnePoint.hasMFDerivAt_coe_cylinderExp_mk p)
  have hE := ((e.markingIso α).toIso.mdifferentiableAt_real
    ⟨v, ((Complex.cylinderExp (r.1, (r.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩).hasMFDerivAt
  rw [AuxiliaryIso.coe_toIso] at hE
  have h1 := hE.comp r (hg v r)
  -- `Iso.markingIso e α`, read in the cylinder coordinates, is the translation by `δ`
  have hfun : (e.markingIso α ∘ fun p : ℝ × ℝ ↦ (⟨v,
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :
        Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)) =
      fun p ↦ ⟨(e.markingIso α).toIso.vertexEquiv v,
        ((Complex.cylinderExp ((p + δ).1, ((p + δ).2 : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ)⟩ := by
    funext p
    rw [Function.comp_apply, e.markingIso_mk_cylinderExp α v hz p, hrδ]
  rw [hfun] at h1
  have h := h1.mfderiv.symm.trans ((TauCeti.mfderiv_comp_add_right _ r δ).trans
    (hg ((e.markingIso α).toIso.vertexEquiv v) (r + δ)).mfderiv)
  rw [← hrδ]
  exact (ContinuousLinearMap.comp_apply _ _ _).symm.trans (DFunLike.congr_fun h u)

/-! #### The correction of a mark on a cylinder -/

/-- **The derivative of an isomorphism carries the correction of a mark on a cylinder.** For an
isomorphism `e : x.Iso y` of thickened trajectories, a datum `α` and a label `k` whose extra mark
of `x` lies on a cylinder, the real derivative of the restriction `Iso.markingIso e α` at the
`k`-th extra mark of `x` sends the correction `x.markCorrection α k d` of a displacement `d` to
the correction `y.markCorrection α k d` of the same displacement, read at the `k`-th extra mark
of `y`, where `u` takes the same value (`Iso.u_extraMarkPoint`). -/
theorem mfderiv_markCorrection_of_mem_range (e : x.Iso y) (α : A) (k : Fin α.val.2.r)
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders)
    (d : TangentSpace I (x.u (x.extraMarkPoint α k)) × (Fin n → ℝ)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) ((x.marking α).point (.inr k))
        (x.markCorrection α k d) = y.markCorrection α k d := by
  obtain ⟨i, hk⟩ := hv
  replace hk := hk.symm
  obtain ⟨r, hr⟩ := x.exists_cylinderPoint_eq_extraMarkPoint α k hk
  have hk' := e.segmentIncl_marking_point_inr_eq_cylinders hk
  have hr' := e.cylinderPoint_eq_extraMarkPoint hr
  -- by uniqueness, the corrections of the two marks in the coordinates `(s, t)` agree
  have hC := x.cylinderMarkCorrection_eq_of_mfderiv_eq hk hr hk' hr'
    (e.faceMap_cylinderPoint _ i r).symm (e.mfderiv_faceMap_cylinderPoint _ i r) d
  rw [x.markCorrection_eq_of_cylinderPoint_eq α k hk hr d,
    y.markCorrection_eq_of_cylinderPoint_eq α k hk' hr' d, ← hC]
  exact e.mfderiv_markingIso_cylinderExpDeriv α
    ((TrajectoryDomain.fst_segmentIncl _ _).symm.trans hk)
    (x.snd_marking_point_inr_eq_of_cylinderPoint_eq hk hr) _

/-! #### The correction of a mark on a component that is not a cylinder -/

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
  rw [hpt, PreTrajectory.Iso.faceMap_puncturedHomeomorph]

/-- **The chain rule on a component that is not a cylinder.** In the situation of
`faceMap_spherePoint_markingIso`, the derivative of the map of `y` read through the face `e'` on
the component `v'` at the position of the image of `w`, composed with the real derivative of
`Iso.markingIso e α` at `w`, is the derivative of the map of `x` read through `e'` on the
component `v` at the position of `w`. -/
theorem mfderiv_faceMap_spherePoint_markingIso (e : x.Iso y) {m : ℕ}
    (e' : Fin (m + 1) → Fin (n + 1)) (α : A)
    (w : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    {v : x.domain.V} (hv : v ∉ Set.range x.domain.cylinders)
    (hw : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) w).1 = v)
    {v' : y.domain.V} (hv' : v' ∉ Set.range y.domain.cylinders)
    (hw' : (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α)
      (e.markingIso α w)).1 = v')
    (a : TangentSpace 𝓘(ℝ, ℂ) w) :
    mfderiv 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
        (fun ξ ↦ y.faceMap e' (y.domain.spherePoint hv' ξ)) (e.markingIso α w).2
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) w a) =
      mfderiv 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
        (fun ξ ↦ x.faceMap e' (x.domain.spherePoint hv ξ)) w.2 a := by
  obtain ⟨w₁, w₂⟩ := w
  -- the maps of normalizations of the segments keep the component and the position
  have hx (ξ : OnePoint ℂ) := TrajectoryDomain.segmentIncl_mk (x.start_lt_stop α) w₁ ξ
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
      rwa [TrajectoryDomain.snd_segmentIncl, hx] at h
  have h1 := mfderiv_sigma (I := 𝓘(ℝ, ℂ)) (I' := I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
    G (i := (e.markingIso α ⟨w₁, w₂⟩).1) (e.markingIso α ⟨w₁, w₂⟩).2
  have h2 := mfderiv_sigma (I := 𝓘(ℝ, ℂ)) (I' := I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ)))
    (G ∘ e.markingIso α) (i := w₁) w₂
  rw [Function.comp_assoc, hcomp] at h2
  have hΨ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) ⟨w₁, w₂⟩ := by
    simpa using (e.markingIso α).toIso.mdifferentiableAt_real ⟨w₁, w₂⟩
  have hG : MDifferentiableAt 𝓘(ℝ, ℂ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin m → ℝ))) G
      (e.markingIso α ⟨w₁, w₂⟩) :=
    mdifferentiableAt_sigma_iff.2
      ((y.contMDiff_faceMap_spherePoint e' hv').mdifferentiableAt (by simp))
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
    rwa [TrajectoryDomain.snd_segmentIncl, TrajectoryDomain.snd_segmentIncl] at h
  -- a chart of the divisor at the common value of `Fx` and `Fy` at the marks
  obtain ⟨p₀, hp₀, hFp₀⟩ := x.faceMap_spherePoint_mem_divisor hv
  obtain ⟨c⟩ := isDivisorModel_iff.1 α.val.2.isDivisorModel_divisor p₀ hp₀
  have hsrc : x.faceMap α.val.fst.val.e (x.domain.spherePoint hv
      (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) z).2) ∈ c.chart.source :=
    hFp₀ ▸ c.mem_source
  have hsrc' : Fy (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α) z').2 ∈
      c.chart.source := by
    rw [TrajectoryDomain.snd_segmentIncl, ← hz', hFz, ← TrajectoryDomain.snd_segmentIncl]
    exact hsrc
  refine y.eq_sphereMarkCorrection_of_mfderiv_add_mem_ker hv' c hsrc' ?_
  have h0 := x.mfderiv_sphereMarkCorrection_add_mem_ker hv c hsrc d
  rw [TrajectoryDomain.snd_segmentIncl] at h0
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
    erw [e.mfderiv_faceMap_spherePoint_markingIso α.val.fst.val.e α z hv rfl hv' hw', hFz,
      hdisp]
    exact h0
  refine key _ ?_
  rw [TrajectoryDomain.snd_segmentIncl, hz']

/-! #### The correction of an extra mark -/

/-- **The derivative of an isomorphism carries the mark corrections.** For an isomorphism
`e : x.Iso y` of thickened trajectories, a datum `α` and a label `k`, the real derivative of the
restriction `Iso.markingIso e α` at the `k`-th extra mark of `x` sends the correction
`x.markCorrection α k d` of a displacement `d` to the correction `y.markCorrection α k d` of the
same displacement; `d` is read at the value of `y.u` at the `k`-th extra mark of `y`, which is
that of `x.u` at the `k`-th extra mark of `x` (`Iso.u_extraMarkPoint`). -/
theorem mfderiv_markCorrection (e : x.Iso y) (α : A) (k : Fin α.val.2.r)
    (d : TangentSpace I (y.u (y.extraMarkPoint α k)) × (Fin n → ℝ)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) ((x.marking α).point (.inr k))
        (x.markCorrection α k d) = y.markCorrection α k d := by
  by_cases hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders
  · exact e.mfderiv_markCorrection_of_mem_range α k hv d
  · exact e.mfderiv_markCorrection_of_notMem_range α k hv d

/-! #### The motion of the extra marks -/

/-- **The motion of the extra marks under an isomorphism of thickened trajectories.** For an
isomorphism `e : x.Iso y`, with `ι` the homeomorphism of punctured domains that it induces, a datum
`α`, a map `u` and a simplex coordinate `s` on the punctured domain of `y`, the motion of the extra
marks of `x` for `u ∘ ι` and `s ∘ ι` is that of `y` for `u` and `s`: the two tuples agree entry by
entry, with no reindexing, since `e` keeps every label. -/
theorem markDirection_comp_puncturedHomeomorph (e : x.Iso y) (α : A)
    (u : y.domain.punctured → M) (s : y.domain.punctured → Fin n → ℝ) :
    x.markDirection α (u ∘ TrajectoryDomain.puncturedHomeomorph
        (PreTrajectory.Iso.domainIso e.val.hom))
      (s ∘ TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso e.val.hom)) =
      y.markDirection α u s := by
  funext k
  set z := (x.marking α).point (.inr k)
  set d := ((chartDisplacement I (y.u (y.extraMarkPoint α k)) (u (y.extraMarkPoint α k)) : E),
      s (y.extraMarkPoint α k) - y.domain.simplexCoord y.flowLine (y.extraMarkPoint α k))
  -- the derivative of `y.φ α` is taken at the generalized point `p`, so that `p` can be replaced
  -- by the mark of `y`, at which the derivative on the right is taken
  have key : ∀ p, e.markingIso α z = p →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z (x.markCorrection α k d) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (y.φ α) p (y.markCorrection α k d) := by
    rintro _ rfl
    have h := DFunLike.congr_fun (mfderiv_φ_eq_comp_markingIso e α z) (x.markCorrection α k d)
    rw [Iso.realMFDeriv_def] at h
    -- `h` applies a composite `∘SL` whose second factor is the derivative of the coercion of
    -- `(e.markingIso α).toIso`; its tangent spaces are typed by points that differ from those of
    -- `mfderiv_markCorrection` only up to `AuxiliaryIso.coe_toIso`, which `rw` does not identify
    exact h.trans (congrArg _ (e.mfderiv_markCorrection α k d))
  have hu := u_extraMarkPoint e α k
  have hs := simplexCoord_extraMarkPoint e α k
  rw [markDirection_apply, markDirection_apply, Function.comp_apply, Function.comp_apply,
    puncturedHomeomorph_extraMarkPoint, ← hu, ← hs]
  exact key _ (markingIso_apply_point e α _)

end Iso

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
