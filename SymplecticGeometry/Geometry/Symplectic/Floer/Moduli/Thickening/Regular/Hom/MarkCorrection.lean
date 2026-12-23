/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.ExtraMark
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# The extra marks under an isomorphism of thickened Floer trajectories

Let `e : x.Iso y` be an isomorphism of thickened Floer trajectories, and write
`ι = TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso e.val.hom)` for the
homeomorphism of punctured domains that it induces. This file shows that `ι` matches the extra
marks of `x` and of `y` label by label, that the two trajectories take the same values there, and
that the identifications `x.φ α` and `y.φ α` with the fibres of the chart of a datum `α` have
derivatives related by the derivative of the restriction `Iso.markingIso e α` of `e` to the
segment of `α`, and that for an extra mark on a cylinder this derivative carries the mark
correction of `x` to that of `y`. These are steps towards the invariance of the regular locus of the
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
  correction `x.markCorrection α k d` to `y.markCorrection α k d`. On the cylinder `i` of `x` and
  its image `i'` in `y`, the maps of `x` and of `y` read through the face differ by the
  translation, whose derivative is the identity, so the corrections in the coordinates `(s, t)`
  agree by uniqueness (`eq_cylinderMarkCorrection_of_mfderiv_add_mem_ker`), and
  `markCorrection_eq_of_cylinderPoint_eq` with the previous item concludes. This adapts the proof
  of `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_markCorrection`, where the derivative of
  the isomorphism enters through the chain rule for `u` and the uniqueness of the correction, to
  the cylinders of thickened trajectories, where the correction is read in the coordinates
  `(s, t)`.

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
  have ha : (TrajectoryDomain.cylinderScaling (PreTrajectory.Iso.domainIso e.val.hom) i : ℂ) =
      Complex.cylinderExp (e.val.hom.cylinderShift i, 0) := by
    rw [← PreTrajectory.Iso.cylinderCoord_cylinderScaling,
      Complex.cylinderExp_cylinderCoord (Units.ne_zero _)]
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
    TrajectoryDomain.componentDiffeomorph_cylinders_coe, ha, ← Complex.cylinderExp_add,
    Prod.mk_add_mk, zero_add, add_comm (PreTrajectory.Iso.cylinderShift _ i)]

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
  set s := e.val.hom.cylinderShift i
  set i' := Fin.cast (congrArg (· + 1)
    (TrajectoryDomain.length_eq_of_iso (PreTrajectory.Iso.domainIso e.val.hom))) i
  -- the mark of `y` is the point `(r.1 + s, r.2)` of the cylinder `i'` of `y`
  have hk' : (y.domain.segmentIncl (y.start α) (y.stop α) (y.start_lt_stop α)
      ((y.marking α).point (.inr k))).1 = y.domain.cylinders i' := by
    rw [← markingIso_apply_point e α (.inr k), segmentIncl_markingIso_apply,
      ← AuxiliaryIso.coe_toIso, NodalGluing.Iso.fst_apply, hk,
      TrajectoryDomain.vertexEquiv_cylinders]
  have hr' : y.domain.cylinderPoint i' (r.1 + s, r.2) = y.extraMarkPoint α k := by
    rw [← PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint, hr,
      e.puncturedHomeomorph_extraMarkPoint]
  -- the map of `y` read through the face, translated by `s`, is that of `x`
  have hF (p : ℝ × ℝ) : y.faceMap α.val.fst.val.e (y.domain.cylinderPoint i' (p.1 + s, p.2)) =
      x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i p) := by
    rw [← PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint]
    -- stated for every face of the `n`-simplex, so that `faceMap_def` applies
    have key {m : ℕ} (e' : Fin (m + 1) → Fin (n + 1)) (z : x.domain.punctured) :
        y.faceMap e' (TrajectoryDomain.puncturedHomeomorph
          (PreTrajectory.Iso.domainIso e.val.hom) z) = x.faceMap e' z := by
      rw [PreTrajectory.faceMap_def, PreTrajectory.faceMap_def, ← PreTrajectory.fst_map,
        ← PreTrajectory.fst_map, e.val.hom.map_puncturedHomeomorph]
    exact key _ _
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
      (fun p ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i p)) r =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ)))
        (fun p ↦ y.faceMap α.val.fst.val.e (y.domain.cylinderPoint i' p)) (r.1 + s, r.2) := by
    have hs (p : ℝ × ℝ) : p + (s, 0) = (p.1 + s, p.2) := Prod.ext rfl (add_zero p.2)
    have hfun : (fun p ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i p)) =
        fun p ↦ y.faceMap α.val.fst.val.e (y.domain.cylinderPoint i' (p + (s, 0))) :=
      funext fun p ↦ by rw [hs, hF]
    rw [hfun]
    refine (TauCeti.mfderiv_comp_add_right
      (fun q ↦ y.faceMap α.val.fst.val.e (y.domain.cylinderPoint i' q)) r (s, 0)).trans ?_
    rw [hs r]
  -- by uniqueness, the corrections of the two marks in the coordinates `(s, t)` agree
  obtain ⟨p₀, hp₀, hFp₀⟩ := y.faceMap_cylinderPoint_mem_divisor hr'
  obtain ⟨c⟩ := isDivisorModel_iff.1 α.val.2.isDivisorModel_divisor p₀ hp₀
  have hsrc : y.faceMap α.val.fst.val.e (y.domain.cylinderPoint i' (r.1 + s, r.2)) ∈
      c.chart.source := hFp₀ ▸ c.mem_source
  have hC : (x.cylinderMarkCorrection hk hr d : ℝ × ℝ) = y.cylinderMarkCorrection hk' hr' d := by
    refine y.eq_cylinderMarkCorrection_of_mfderiv_add_mem_ker hk' hr' c hsrc ?_
    have h0 := x.mfderiv_cylinderMarkCorrection_add_mem_ker hk hr c (hF r ▸ hsrc) d
    rw [hmf] at h0
    rw [hF r]
    obtain ⟨v, w⟩ := d
    -- the two displacements are `(v, 0, L w)`, read in tangent spaces at points of equal value
    convert h0 using 2
    exact (y.markDisplacement_apply α _ v w).trans
      (x.markDisplacement_apply α (x.domain.cylinderPoint i r) v w).symm
  rw [x.markCorrection_eq_of_cylinderPoint_eq α k hk hr d,
    y.markCorrection_eq_of_cylinderPoint_eq α k hk' hr' d, ← hC]
  exact e.mfderiv_markingIso_cylinderExpDeriv α
    (congrArg Sigma.fst (TrajectoryDomain.segmentIncl_mk _ _ _).symm |>.trans hk)
    (x.snd_marking_point_inr_eq_of_cylinderPoint_eq hk hr) _

end Iso

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
