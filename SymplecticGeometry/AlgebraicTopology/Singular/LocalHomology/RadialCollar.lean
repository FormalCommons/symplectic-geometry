/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
import SymplecticGeometry.Algebra.Group.ULift
import SymplecticGeometry.Analysis.InnerProductSpace.OrthogonalLast
import SymplecticGeometry.Analysis.Normed.Module.Ball.Collar
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Cross
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Path
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Analysis.Normed.MulAction

/-!
# The radial collar of the unit sphere on local orientations and the depth path class

Let `S` be the unit sphere of `E = ℝⁿ⁺²`, `w ∈ S`, and let `r : S × [0, 1) → E` be the radial
collar `(z, t) ↦ (1 - t) • z`. This file computes the image under `r` of the local cross product
(`SymplecticGeometry.localHomologyCrossAt`) of a chart local orientation on `S` at `w` with a
local class on `[0, 1)` at `1 / 2`: first a chart local orientation, then the class of a path
crossing `1 / 2` upwards. The two local orientations given by charts are:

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
  `L`. Here `L` is `OrthonormalBasis.prodEquivOfBasis`, which sends the standard basis of
  `ℝⁿ⁺¹ × ℝ`, ordered with the sphere factor first, to the standard basis of `E`
  (`OrthonormalBasis.map_prodEquivOfBasis`), so that this orientation is the standard one.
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

The file then replaces the depth local orientation by the class `[τ]` in
`H₁([0, 1), [0, 1) ∖ {1 / 2})` of a path `τ` of `[0, 1)` crossing `1 / 2` upwards. At a positive
depth, the local orientation of `TauCeti.CollarModel.depthChart` is minus the class of such a path
(`TauCeti.CollarModel.coe_depthChart_localOrientationOfOrientedChart_eq_neg_pathPairHom`). Near
that depth the inclusion `[0, 1) → ℝ` is an open embedding, so it induces an isomorphism of local
homology there; it sends the chart's local orientation to the positive one of `ℝ`
(`OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart`) and the class of `τ` to
that of its image in `ℝ` (`TauCeti.singularHomologyMap_pathPairHom_localHomologyMap`), and Tau
Ceti's `TauCeti.coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom` compares the two in
`ℝ`. This proof follows that of
`EuclideanHalfSpace.coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom`
(in `SymplecticGeometry`) for `[0, ε)`. The cross product is linear, so the two minus signs
cancel: the radial collar carries `a × [τ]` to the standard local orientation of `E` at
`(1 / 2) • w`, with sign `+1`
(`TauCeti.localHomologyMap_sphereRadialCollar_localHomologyCrossAt_pathPairHom`). This last step
follows `TauCeti.SmoothCollar.localHomologyMap_localHomologyCross_pathPairHom`, its analogue for a
smooth collar.

## Main declarations

* `TauCeti.CollarModel.depthChart`: the chart of `[0, 1)` given by the identity on `(0, 1)`.
* `TauCeti.sphereRadialCollar`: the radial collar `(z, t) ↦ (1 - t) • z` of the unit sphere, with
  `TauCeti.sphereRadialCollar_injective`.
* `TauCeti.localHomologyMap_sphereRadialCollar_localHomologyCrossAt`: the radial collar carries the
  local cross product of the stereographic and depth local orientations at `(w, 1 / 2)` to minus
  the standard local orientation of `ℝⁿ⁺²` at `(1 / 2) • w`.
* `TauCeti.CollarModel.coe_depthChart_localOrientationOfOrientedChart_eq_neg_pathPairHom`: the
  local orientation of `depthChart` at a positive depth `t` is minus the class of a path crossing
  `t` upwards.
* `TauCeti.localHomologyMap_sphereRadialCollar_localHomologyCrossAt_pathPairHom`: the radial collar
  carries the local cross product of the stereographic local orientation at `w` with the class of
  a path crossing `1 / 2` upwards to the standard local orientation of `ℝⁿ⁺²` at `(1 / 2) • w`.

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

theorem depthChart_target : depthChart.target = Ioo (0 : ℝ) 1 := by
  ext s
  constructor
  · intro hs
    have h := mem_depthChart_source_iff.1 (depthChart.map_target hs)
    rw [coe_depthChart_symm_apply hs] at h
    exact ⟨h, coe_depthChart_symm_apply hs ▸ (depthChart.symm s).property.2⟩
  · intro hs
    have ht : (⟨s, hs.1.le, hs.2⟩ : Ico (0 : ℝ) 1) ∈ depthChart.source :=
      mem_depthChart_source_iff.2 hs.1
    have h := depthChart.map_source ht
    rwa [depthChart_apply ht] at h

theorem mem_depthChart_target_iff {s : ℝ} : s ∈ depthChart.target ↔ s ∈ Ioo (0 : ℝ) 1 := by
  rw [depthChart_target]

/-- **The local orientation of the depth chart is minus the class of an upward crossing.** Let `t`
be a positive depth and `τ` a path of `[0, 1)` with `τ 0 < t < τ 1`. Then the local orientation of
`[0, 1)` at `t` selected by `TauCeti.CollarModel.depthChart` and the orientation of `ℝ` in which
`1` is positive is minus the class of `τ` in `H₁([0, 1), [0, 1) ∖ {t}; ℤ)`. -/
theorem coe_depthChart_localOrientationOfOrientedChart_eq_neg_pathPairHom {t : Ico (0 : ℝ) 1}
    (ht : t ∈ depthChart.source) (τ : C(unitInterval, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < t)
    (h₁ : (t : ℝ) < τ 1) :
    (depthChart.localOrientationOfOrientedChart ht (Basis.singleton (Fin 1) ℝ).orientation
        (finrank_self ℝ)).val =
      -TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of (Ico (0 : ℝ) 1)) (B := {t}ᶜ) τ
          (fun h ↦ h₀.ne (congrArg Subtype.val (mem_singleton_iff.1 h)))
          (fun h ↦ h₁.ne' (congrArg Subtype.val (mem_singleton_iff.1 h))))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1) := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  set j : C(Ico (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hj : j ⁻¹' {j t} ⊆ {t} := fun _ hs ↦ Subtype.ext hs
  -- Near `t`, the inclusion `[0, 1) → ℝ` is an open embedding, so it induces an isomorphism of
  -- local homology at `t`.
  have : IsIso (localHomologyMap R j hj 1) :=
    isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp R
      ⟨Subtype.val, continuous_subtypeVal⟩ isOpen_posDepths.isOpenEmbedding_subtypeVal j
      isOpenEmbedding_coe_posDepths
      ⟨t, mem_depthChart_source_iff.1 ht⟩ hj 1
  apply (ConcreteCategory.bijective_of_isIso (localHomologyMap R j hj 1)).1
  have hφ : (OpenPartialHomeomorph.refl ℝ) ∘ j =ᶠ[𝓝 t] depthChart := by
    filter_upwards [depthChart.open_source.mem_nhds ht] with s hs
    exact (depthChart_apply hs).symm
  rw [OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart
      (Basis.singleton (Fin 1) ℝ).orientation (finrank_self ℝ) j depthChart
      (OpenPartialHomeomorph.refl ℝ) ht (OpenPartialHomeomorph.mem_refl_source _) hφ hj,
    map_neg, ← ConcreteCategory.comp_apply, singularHomologyMap_pathPairHom_localHomologyMap]
  -- Tau Ceti states the path class as `(cubeRelClass _ ≫ _).hom (ULift.up 1)`.
  have h := coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom (j.comp τ) h₀ h₁
  rw [ConcreteCategory.comp_apply, ULift.up_one] at h
  exact h

end CollarModel

open CollarModel

section RadialCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- The radial collar `S × [0, 1) → E`, `(z, t) ↦ (1 - t) • z`, of the unit sphere `S` of a real
normed space `E`: the homeomorphism `SymplecticGeometry.homeomorphUnitSphereProdIco` for `c = -1`,
onto the closed unit ball minus its centre, followed by the inclusion into `E`. -/
def sphereRadialCollar : C(sphere (0 : E) 1 × Ico (0 : ℝ) 1, E) :=
  ⟨Subtype.val ∘ homeomorphUnitSphereProdIco le_rfl (by norm_num : (-1 : ℝ) ≠ 0),
    continuous_subtypeVal.comp (homeomorphUnitSphereProdIco _ _).continuous⟩

@[simp]
theorem sphereRadialCollar_apply (p : sphere (0 : E) 1 × Ico (0 : ℝ) 1) :
    sphereRadialCollar E p = (1 - (p.2 : ℝ)) • (p.1 : E) := by
  simp [sphereRadialCollar, sub_eq_add_neg]

/-- The radial collar of the unit sphere is injective. -/
theorem sphereRadialCollar_injective : Function.Injective (sphereRadialCollar E) :=
  Subtype.val_injective.comp (homeomorphUnitSphereProdIco _ _).injective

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
  set L := (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).prodEquivOfBasis
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  set Φ := (φ.prod depthChart).transHomeomorph L.toHomeomorph
  have hxy : (w, half) ∈ Φ.source := by
    simp only [Φ, OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.prod_source]
    exact ⟨mem_orientedStereographic_source o w, half_mem_depthChart_source⟩
  have hcross := localHomologyCross_localOrientationOfOrientedChart (n := 0) φ depthChart
    (mem_orientedStereographic_source o w) half_mem_depthChart_source
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
    (Basis.singleton (Fin 1) ℝ).orientation finrank_euclideanSpace_fin (finrank_self ℝ) L
    (by simp) hxy
  rw [Orientation.prod_basis_orientation, ← Basis.orientation_map,
    OrthonormalBasis.map_prodEquivOfBasis] at hcross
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
  have hL (k : Fin (n + 1)) :
      L (EuclideanSpace.single k 1, 0) = EuclideanSpace.single k.castSucc 1 := by
    have h := congr($(OrthonormalBasis.map_prodEquivOfBasis
      (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis) (finSumFinEquiv (Sum.inl k)))
    rw [show k.castSucc = Fin.castAdd 1 k from rfl]
    simpa [L, Basis.prod_apply] using h
  have hpos : 0 < (-1) ^ n * (D ∘L (L.symm : E →L[ℝ] _)).det :=
    neg_one_pow_mul_det_one_sub_smul_coe_orientedStereographic_symm_pos w (t := 1 / 2)
      (by norm_num) L hL (by simp [L])
  have hdet : (D ∘L (L.symm : E →L[ℝ] _)).det ≠ 0 := by
    rintro h
    rw [h] at hpos
    simp at hpos
  have hsign : (SignType.sign (D ∘L (L.symm : E →L[ℝ] _)).det : ℤ) = (-1) ^ n := by
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, one_mul] at hpos
      rw [h.neg_one_pow, sign_pos hpos]
      exact SignType.coe_one
    · rw [h.neg_one_pow, neg_one_mul, neg_pos] at hpos
      rw [h.neg_one_pow, sign_neg hpos]
      exact SignType.coe_neg_one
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

/-- **The radial collar on the cross product with a depth path class.** Let `S` be the unit sphere
of `ℝⁿ⁺²`, `w ∈ S`, `a` the local orientation of `S` at `w` selected by the oriented stereographic
chart at `w` (for the standard orientation of `ℝⁿ⁺²`) and the standard orientation of `ℝⁿ⁺¹`, and
`τ` a path of `[0, 1)` with `τ 0 < 1 / 2 < τ 1`. Then the radial collar
`S × [0, 1) → ℝⁿ⁺²`, `(z, t) ↦ (1 - t) • z` (`TauCeti.sphereRadialCollar`), carries the local
cross product of `a` with the class of `τ` in `H₁([0, 1), [0, 1) ∖ {1 / 2})` to the local
orientation of `ℝⁿ⁺²` at `(1 / 2) • w` selected by its standard orientation. -/
theorem localHomologyMap_sphereRadialCollar_localHomologyCrossAt_pathPairHom
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) (τ : C(unitInterval, Ico (0 : ℝ) 1))
    (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (sphereRadialCollar (EuclideanSpace ℝ (Fin (n + 1 + 1))))
        (sphereRadialCollar_preimage_half w) (n + 1 + 1)
      (localHomologyCrossAt w half (n + 1) 1 (n + 1 + 1) rfl
        (((orientedStereographic (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
              w).localOrientationOfOrientedChart (mem_orientedStereographic_source _ w)
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
            finrank_euclideanSpace_fin).val ⊗ₜ
          TopPair.singularHomologyMap
            (pathPairHom (X := TopCat.of (Ico (0 : ℝ) 1)) (B := {half}ᶜ) τ
              (fun h ↦ h₀.ne ((congrArg Subtype.val (mem_singleton_iff.1 h)).trans coe_half))
              (fun h ↦ h₁.ne' ((congrArg Subtype.val (mem_singleton_iff.1 h)).trans coe_half)))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) =
      ((OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
          (OpenPartialHomeomorph.mem_refl_source ((1 / 2 : ℝ) • (w : EuclideanSpace ℝ _)))
          (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
          finrank_euclideanSpace_fin).val := by
  rw [← coe_half] at h₀ h₁
  have hb := coe_depthChart_localOrientationOfOrientedChart_eq_neg_pathPairHom
    half_mem_depthChart_source τ h₀ h₁
  rw [neg_eq_iff_eq_neg.mp hb.symm, TensorProduct.tmul_neg, map_neg, map_neg,
    localHomologyMap_sphereRadialCollar_localHomologyCrossAt, neg_neg]

end TauCeti

end
