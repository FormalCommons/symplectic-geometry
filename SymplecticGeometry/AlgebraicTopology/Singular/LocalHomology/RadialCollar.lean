/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Cross
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Analysis.Normed.MulAction

/-!
# The radial collar of the unit sphere on chart local orientations

Let `S` be the unit sphere of `E = ℝⁿ⁺²`, `w ∈ S`, and let `r : S × [0, 1) → E` be the radial
collar `(z, t) ↦ (1 - t) • z`. This file computes the image under `r` of the local cross product
(`SymplecticGeometry.localHomologyCrossAt`) of two local orientations given by charts:

* on `S` at `w`, the local orientation selected by the oriented stereographic chart
  `SymplecticGeometry.orientedStereographic o w` and the standard orientation of `ℝⁿ⁺¹`, where
  `o` is the standard orientation of `E`;
* on `[0, 1)` at `1 / 2`, the local orientation selected by the chart
  `TauCeti.CollarModel.depthChart`, the identity coordinate on `(0, 1)`, and the orientation of
  `ℝ` in which `1` is positive.

The image is **minus** the local orientation of `E` at `(1 / 2) • w` selected by its standard
orientation (`TauCeti.localHomologyMap_sphereRadialCollar_localHomologyCrossAt`). Two signs make up
the `-1`:

* Tau Ceti's `TauCeti.localHomologyCross_localOrientationOfOrientedChart` writes the cross product
  as `(-1) ^ (n + 1)` times the local orientation of the product chart, read in `E` through an
  identification `L : ℝⁿ⁺¹ × ℝ ≃ E` and oriented by the image of the product orientation under
  `L`. Here `L` sends the standard basis of `ℝⁿ⁺¹ × ℝ`, ordered with the sphere factor first, to
  the standard basis of `E`, so that this orientation is the standard one.
* In the product chart, `r` reads as `(u, s) ↦ (1 - s) • ψ u` with `ψ` the inverse of the
  stereographic chart, whose derivative at `(0, 1 / 2)` read through `L` has determinant of sign
  `(-1) ^ n`
  (`SymplecticGeometry.neg_one_pow_mul_det_one_sub_smul_coe_orientedStereographic_symm_pos`).
  By `OpenPartialHomeomorph.localHomologyMap_restrict_localOrientationOfOrientedChart`, `r` then
  carries the local orientation of the product chart to `(-1) ^ n` times that of `E`.
* `(-1) ^ (n + 1) * (-1) ^ n = -1`.

The argument follows the one of
`TauCeti.SmoothCollar.localHomologyMap_interiorMap_localHomologyCross_toHomologicalOrientation`
for a smooth collar: a Koszul sign from the cross product times the sign of the collar's
Jacobian.

## Main declarations

* `TauCeti.CollarModel.depthChart`: the chart of `[0, 1)` given by the identity on `(0, 1)`.
* `TauCeti.sphereRadialCollar`: the radial collar `(z, t) ↦ (1 - t) • z` of the unit sphere, with
  `TauCeti.sphereRadialCollar_injective`.
* `TauCeti.localHomologyMap_sphereRadialCollar_localHomologyCrossAt`: the radial collar carries the
  local cross product of the stereographic and depth local orientations at `(w, 1 / 2)` to minus
  the standard local orientation of `ℝⁿ⁺²` at `(1 / 2) • w`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations)
  and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set Topology Metric SymplecticGeometry

namespace TauCeti

namespace CollarModel

/-- The positive depths `(0, 1)` inside `[0, 1)`. -/
private def posDepths : Set (Ico (0 : ℝ) 1) := {t | 0 < (t : ℝ)}

private lemma isOpen_posDepths : IsOpen posDepths :=
  isOpen_lt continuous_const continuous_subtypeVal

private instance : Nonempty posDepths := ⟨⟨half, by simp [posDepths]⟩⟩

private lemma isOpenEmbedding_coe_posDepths :
    IsOpenEmbedding fun t : posDepths ↦ ((t : Ico (0 : ℝ) 1) : ℝ) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  convert isOpen_Ioo (a := (0 : ℝ)) (b := 1) using 1
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.property, (t : Ico (0 : ℝ) 1).property.2⟩
  · exact fun hs ↦ ⟨⟨⟨s, hs.1.le, hs.2⟩, hs.1⟩, rfl⟩

/-- The chart of the depth interval `[0, 1)` given by the identity coordinate on its interior
`(0, 1)`: its source is the set of positive depths, its target `(0, 1)`, and it sends a positive
depth `t` to `t`. -/
def depthChart : OpenPartialHomeomorph (Ico (0 : ℝ) 1) ℝ :=
  (isOpen_posDepths.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
    (isOpenEmbedding_coe_posDepths.toOpenPartialHomeomorph _)

theorem depthChart_source : depthChart.source = {t : Ico (0 : ℝ) 1 | 0 < (t : ℝ)} := by
  simp only [depthChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ, Subtype.range_coe_subtype]
  rfl

theorem mem_depthChart_source_iff {t : Ico (0 : ℝ) 1} : t ∈ depthChart.source ↔ 0 < (t : ℝ) := by
  rw [depthChart_source, mem_ofPred_eq]

theorem half_mem_depthChart_source : half ∈ depthChart.source :=
  mem_depthChart_source_iff.2 (by norm_num)

/-- On its source, `TauCeti.CollarModel.depthChart` is the identity coordinate. -/
theorem depthChart_apply {t : Ico (0 : ℝ) 1} (ht : t ∈ depthChart.source) :
    depthChart t = t := by
  have ht' : t ∈ posDepths := mem_depthChart_source_iff.1 ht
  have h := isOpen_posDepths.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv
    (f := (Subtype.val : posDepths → Ico (0 : ℝ) 1)) (x := ⟨t, ht'⟩)
  simp only [depthChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h ⊢
  rw [h]

/-- On its target, the inverse of `TauCeti.CollarModel.depthChart` is the identity coordinate. -/
theorem coe_depthChart_symm_apply {s : ℝ} (hs : s ∈ depthChart.target) :
    (depthChart.symm s : ℝ) = s := by
  rw [← depthChart_apply (depthChart.map_target hs), depthChart.right_inv hs]

end CollarModel

open CollarModel

section RadialCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- The radial collar `S × [0, 1) → E`, `(z, t) ↦ (1 - t) • z`, of the unit sphere `S` of a real
normed space `E`. -/
def sphereRadialCollar : C(sphere (0 : E) 1 × Ico (0 : ℝ) 1, E) :=
  ⟨fun p ↦ (1 - (p.2 : ℝ)) • (p.1 : E), by fun_prop⟩

@[simp]
theorem sphereRadialCollar_apply (p : sphere (0 : E) 1 × Ico (0 : ℝ) 1) :
    sphereRadialCollar E p = (1 - (p.2 : ℝ)) • (p.1 : E) :=
  (rfl)

/-- The radial collar of the unit sphere is injective: the depth `t` is `1 - ‖(1 - t) • z‖`. -/
theorem sphereRadialCollar_injective : Function.Injective (sphereRadialCollar E) := by
  intro p q h
  rw [sphereRadialCollar_apply, sphereRadialCollar_apply] at h
  have hp : 0 < 1 - (p.2 : ℝ) := sub_pos.2 p.2.property.2
  have hq : 0 < 1 - (q.2 : ℝ) := sub_pos.2 q.2.property.2
  have ht : (1 - (p.2 : ℝ)) = 1 - (q.2 : ℝ) := by
    rw [← norm_smul_of_mem_sphere hp.le p.1, ← norm_smul_of_mem_sphere hq.le q.1, h]
  rw [ht] at h
  exact Prod.ext (Subtype.ext (smul_right_injective E hq.ne' h))
    (Subtype.ext (by linarith))

/-- The radial collar sends the depth `1 / 2` over `w` to `(1 / 2) • w`. -/
theorem sphereRadialCollar_half (w : sphere (0 : E) 1) :
    sphereRadialCollar E (w, half) = (1 / 2 : ℝ) • (w : E) := by
  rw [sphereRadialCollar_apply, coe_half]
  norm_num

/-- `(w, 1 / 2)` is the only point that the radial collar sends to `(1 / 2) • w`. -/
theorem sphereRadialCollar_preimage_half (w : sphere (0 : E) 1) :
    sphereRadialCollar E ⁻¹' {(1 / 2 : ℝ) • (w : E)} ⊆ {(w, half)} := fun _ hp ↦
  sphereRadialCollar_injective ((mem_singleton_iff.1 hp).trans (sphereRadialCollar_half w).symm)

end RadialCollar

variable {n : ℕ}

/-- The basis of `ℝⁿ⁺¹ × ℝ` made of the standard basis of `ℝⁿ⁺¹`, followed by `(0, 1)`. -/
private def snocBasis (n : ℕ) : Basis (Fin (n + 1 + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
  ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.prod
    (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

/-- The identification `ℝⁿ⁺¹ × ℝ ≃ ℝⁿ⁺²` sending `snocBasis n` to the standard basis. -/
private def snocEquivL (n : ℕ) :
    (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1 + 1)) :=
  ((snocBasis n).equiv (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

private lemma snocEquivL_snocBasis (i : Fin (n + 1 + 1)) :
    snocEquivL n (snocBasis n i) = EuclideanSpace.single i 1 := by
  simp [snocEquivL, Basis.equiv_apply]

private lemma snocEquivL_single (k : Fin (n + 1)) :
    snocEquivL n (EuclideanSpace.single k 1, 0) = EuclideanSpace.single k.castSucc 1 := by
  have h : snocBasis n k.castSucc = (EuclideanSpace.single k 1, 0) := by
    simp [snocBasis, Fin.castSucc, finSumFinEquiv_symm_apply_castAdd]
  rw [← h, snocEquivL_snocBasis]

private lemma snocEquivL_last :
    snocEquivL n (0, 1) = EuclideanSpace.single (Fin.last _) 1 := by
  have h : snocBasis n (Fin.last _) = (0, 1) := by
    have e : (Fin.last (n + 1) : Fin (n + 1 + 1)) = Fin.natAdd (n + 1) (0 : Fin 1) := rfl
    simp [snocBasis, e, finSumFinEquiv_symm_apply_natAdd]
  rw [← h, snocEquivL_snocBasis]

/-- The product of the standard orientations of `ℝⁿ⁺¹` and `ℝ`, carried to `ℝⁿ⁺²` by
`snocEquivL`, is the standard orientation. -/
private lemma map_snocEquivL_prod :
    ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation.prod
        (Basis.singleton (Fin 1) ℝ).orientation finrank_euclideanSpace_fin
        (finrank_self ℝ)).map _ (snocEquivL n).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation := by
  rw [Orientation.prod_basis_orientation, ← Basis.orientation_map]
  congr 1
  refine Basis.eq_of_apply_eq fun i ↦ ?_
  rw [Basis.map_apply]
  exact (snocEquivL_snocBasis i).trans (by simp)

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- **The radial collar on chart local orientations.** Let `S` be the unit sphere of `ℝⁿ⁺²`,
`w ∈ S`, and let `a` be the local orientation of `S` at `w` selected by the oriented stereographic
chart at `w` (for the standard orientation of `ℝⁿ⁺²`) and the standard orientation of `ℝⁿ⁺¹`, and
`b` the local orientation of `[0, 1)` at `1 / 2` selected by `TauCeti.CollarModel.depthChart` and
the orientation of `ℝ` in which `1` is positive. Then the radial collar
`S × [0, 1) → ℝⁿ⁺²`, `(z, t) ↦ (1 - t) • z` (`TauCeti.sphereRadialCollar`), carries the local
cross product `a × b` to minus the local orientation of `ℝⁿ⁺²` at `(1 / 2) • w` selected by its
standard orientation. -/
theorem localHomologyMap_sphereRadialCollar_localHomologyCrossAt
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (sphereRadialCollar (EuclideanSpace ℝ (Fin (n + 1 + 1))))
        (sphereRadialCollar_preimage_half w) (n + 1 + 1)
      (localHomologyCrossAt w half (n + 1) 1 (n + 1 + 1) rfl
        (((orientedStereographic (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
              w).localOrientationOfOrientedChart (mem_orientedStereographic_source _ w)
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
            finrank_euclideanSpace_fin).val ⊗ₜ
          (depthChart.localOrientationOfOrientedChart half_mem_depthChart_source
            (Basis.singleton (Fin 1) ℝ).orientation (finrank_self ℝ)).val)) =
      -((OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
          (OpenPartialHomeomorph.mem_refl_source ((1 / 2 : ℝ) • (w : EuclideanSpace ℝ _)))
          (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
          finrank_euclideanSpace_fin).val := by
  set E := EuclideanSpace ℝ (Fin (n + 1 + 1))
  set o := (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
  set φ := orientedStereographic o w
  set L := snocEquivL n
  set Φ := (φ.prod depthChart).transHomeomorph L.toHomeomorph
  have hxy : (w, half) ∈ Φ.source := by
    simp only [Φ, OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.prod_source]
    exact ⟨mem_orientedStereographic_source o w, half_mem_depthChart_source⟩
  have hcross := localHomologyCross_localOrientationOfOrientedChart (n := 0) φ depthChart
    (mem_orientedStereographic_source o w) half_mem_depthChart_source
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
    (Basis.singleton (Fin 1) ℝ).orientation finrank_euclideanSpace_fin (finrank_self ℝ) L
    (by simp) hxy
  rw [map_snocEquivL_prod] at hcross
  rw [localHomologyCrossAt_eq_localHomologyCross_comp_localHomologyRestriction,
    ConcreteCategory.comp_apply, hcross, map_zsmul]
  -- In the product chart, the radial collar reads as `G ∘ L⁻¹`, `G (u, s) = (1 - s) • ψ u`.
  set G : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → E := fun p ↦ (1 - p.2) • (φ.symm p.1 : E)
  set D := (1 - 1 / 2 : ℝ) • (fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ φ.symm) 0 ∘L
      ContinuousLinearMap.fst ℝ _ ℝ) -
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).smulRight (w : E)
  have hΦx : Φ (w, half) = L (0, 1 / 2) := by
    simp [Φ, φ, depthChart_apply half_mem_depthChart_source]
  have hG : HasFDerivAt G D (L.symm (Φ (w, half))) := by
    rw [hΦx, L.symm_apply_apply]
    exact hasFDerivAt_one_sub_smul_coe_orientedStereographic_symm o w (1 / 2)
  have hf : HasFDerivAt ((OpenPartialHomeomorph.refl E) ∘ sphereRadialCollar E ∘ Φ.symm)
      (D ∘L (L.symm : E →L[ℝ] _)) (Φ (w, half)) := by
    refine (hG.comp _ L.symm.hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hxy)] with y hy
    simp only [Φ, OpenPartialHomeomorph.transHomeomorph_target,
      OpenPartialHomeomorph.prod_target, mem_preimage, mem_prod] at hy
    have h2 : (L.symm y).2 ∈ depthChart.target := hy.2
    simp [Φ, G, coe_depthChart_symm_apply h2]
  have hpos : 0 < (-1) ^ n * (D ∘L (L.symm : E →L[ℝ] _)).det :=
    neg_one_pow_mul_det_one_sub_smul_coe_orientedStereographic_symm_pos w (t := 1 / 2)
      (by norm_num) L snocEquivL_single snocEquivL_last
  have hdet : (D ∘L (L.symm : E →L[ℝ] _)).det ≠ 0 := by
    rintro h
    rw [h] at hpos
    simp at hpos
  have hsign : (SignType.sign (D ∘L (L.symm : E →L[ℝ] _)).det : ℤ) = (-1) ^ n := by
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, one_mul] at hpos
      rw [h.neg_one_pow, sign_pos hpos]
      rfl
    · rw [h.neg_one_pow, neg_one_mul, neg_pos] at hpos
      rw [h.neg_one_pow, sign_neg hpos]
      rfl
  -- The collar carries the local orientation of the product chart to `(-1) ^ n` times the
  -- standard one.
  have key := Φ.localHomologyMap_restrict_localOrientationOfOrientedChart o
    finrank_euclideanSpace_fin (OpenPartialHomeomorph.refl E) (sphereRadialCollar E) hxy
    (OpenPartialHomeomorph.mem_refl_source _) isOpen_univ (mem_univ _)
    (fun z _ hz ↦ sphereRadialCollar_injective hz) hf hdet
  rw [hsign] at key
  have hj : (sphereRadialCollar E).restrict univ = (sphereRadialCollar E).comp
      ⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  have hincl := isOpen_univ.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
    ⟨(w, half), mem_univ _⟩ (Φ.localOrientationOfOrientedChart hxy o finrank_euclideanSpace_fin)
    fun _ hz ↦ mem_singleton_iff.2 (Subtype.ext (mem_singleton_iff.1 hz))
  simp only [hj] at key
  -- Stated for any name `p` of the collar point, so that it applies at `(1 / 2) • w`.
  have hmain : ∀ (p : E) (hp : sphereRadialCollar E (w, half) = p),
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (sphereRadialCollar E) (T := {p})
        (fun q hq ↦ sphereRadialCollar_injective ((mem_singleton_iff.1 hq).trans hp.symm))
        (n + 1 + 1) (Φ.localOrientationOfOrientedChart hxy o finrank_euclideanSpace_fin).val =
      (-1) ^ n • ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source p) o finrank_euclideanSpace_fin).val := by
    rintro _ rfl
    rw [← hincl]
    refine Eq.trans ?_ key
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans
      (ConcreteCategory.congr_hom (localHomologyMap_comp _ _ _ _ _ _) _)
  rw [hmain _ (sphereRadialCollar_half w), smul_smul, ← pow_add,
    show (n + 1) * (0 + 1) + n = 2 * n + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow,
    one_mul, neg_one_zsmul]

end TauCeti

end
