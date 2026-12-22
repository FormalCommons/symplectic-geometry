/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.TransProductChart

/-!
# The stalk isomorphism of a slice of a slice

Let `ν : T → F₁ × F₂` be a normal coordinate (`SymplecticGeometry.IsNormalCoordinate`) of
`C ⊆ T`, and cut `C` out of `T` in two steps (`Geometry/Manifold/LocallyFlat/SliceOfSlice.lean`):
the first component `ν₁` of `ν` is a normal coordinate of the first slice `C₁ ⊇ C`, the second
component `ν₂` is one of the second slice `C₂ = Subtype.val ⁻¹' C ⊆ C₁`, and Tau Ceti's
`Homeomorph.Set.preimageVal` is a homeomorphism `φ : C₂ ≃ₜ C`. This file proves that at a point
`x` of `C` in the manifold interior of `T` the stalk isomorphisms of the slices
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv`) compose:

`(orientationSheaf T)_x ≃ (k ⊗ o_F₁) ⊗ (orientationSheaf C₁)_x`
`≃ (k ⊗ o_F₁) ⊗ ((k ⊗ o_F₂) ⊗ (orientationSheaf C₂)_x)`
`≃ (k ⊗ o_F₁) ⊗ ((k ⊗ o_F₂) ⊗ (orientationSheaf C)_x)`
`≃ ((k ⊗ o_F₁) ⊗ (k ⊗ o_F₂)) ⊗ (orientationSheaf C)_x ≃ (k ⊗ o_(F₁ × F₂)) ⊗ (orientationSheaf C)_x`,

where the third map is the stalk isomorphism of `φ`
(`SymplecticGeometry.orientationSheafStalkIsoOfIsHomeomorph`), the fourth the associativity of the
tensor product and the last Tau Ceti's `TauCeti.baseChangeOrientationModuleCrossEquiv`, is the
stalk isomorphism of `ν` itself
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_eq_fstSlice_sndSlice`).

The proof reads every stalk isomorphism through the product chart of a normal slice chart
(`SymplecticGeometry.IsNormalSliceChart.orientationLineCross_map_orientationSheafStalkEquiv`), for
the charts of the two steps at `x`
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_eq`).
The product chart of `ν` is that of the first step after the reassociation, excision and the map
`id × g` (`SymplecticGeometry.IsNormalCoordinate.localHomologyProductChartIso_chart_hom`), and `g`
is read through the product chart of the second step
(`SymplecticGeometry.IsNormalCoordinate.localHomologyMap_sndSliceProductChartMap`). On local
homology the reassociation splits the orientation line of `F₁ × F₂`
(`SymplecticGeometry.orientationLineCross_assoc`, here in any degree as
`SymplecticGeometry.orientationLineCross_assoc_eqToHom`), and excision, `id × g` and `id × φ⁻¹`
act on the second factor of the cross product
(`SymplecticGeometry.localHomologyIsoOfIsOpenEmbedding_inv_orientationLineCross`,
`SymplecticGeometry.localHomologyMap_comp_orientationLineCross`,
`SymplecticGeometry.eqToHom_localHomologyMap_prodMap_orientationLineCross`). The factors stay in
the order `F₁`, `F₂`, slice throughout, so no sign enters.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3.
-/

public section

noncomputable section

open CategoryTheory Set Topology Manifold Module TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

section Cross

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- **Excision commutes with the cross product with the orientation line.** For an open set
`V` of a `T₁` space `Y` and a point `p ∈ V`, the inverse of excision along `F × V ⊆ F × Y` sends
the cross product `u × v` at `p` in `Y` to the cross product of `u` with the inverse of excision
along `V ⊆ Y` of `v`. -/
theorem localHomologyIsoOfIsOpenEmbedding_inv_orientationLineCross {Y : Type w}
    [TopologicalSpace Y] [T1Space Y] {V : Set Y} (hV : IsOpen V) (p : V) (a : ℕ)
    (u : k ⊗[ℤ] orientationModule F)
    (v : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({(p : Y)} : Set Y) a) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        (IsOpenEmbedding.id.prodMap hV.isOpenEmbedding_subtypeVal) ((0 : F), p)
        (finrank ℝ F + a)).inv.hom (orientationLineCross k F (p : Y) a (u ⊗ₜ v)) =
      orientationLineCross k F p a
        (u ⊗ₜ (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          hV.isOpenEmbedding_subtypeVal p a).inv.hom v) := by
  have h1 := LinearMap.congr_fun (localHomologyMap_subtypeVal_comp_orientationLineCross k F V p a)
    (u ⊗ₜ[k] (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      hV.isOpenEmbedding_subtypeVal p a).inv.hom v)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    ← localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal _ hV.isOpenEmbedding_subtypeVal,
    Iso.inv_hom_id_apply] at h1
  have hj : (ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal V) =
      ⟨_, (IsOpenEmbedding.id.prodMap hV.isOpenEmbedding_subtypeVal (X := F)).continuous⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [← h1, localHomologyMap_congr _ hj,
    ← localHomologyIsoOfIsOpenEmbedding_hom _
      (IsOpenEmbedding.id.prodMap hV.isOpenEmbedding_subtypeVal),
    Iso.hom_inv_id_apply]

/-- **A homeomorphism of the second factor moves across the cross product with the orientation
line**, read through changes of degree: for a homeomorphism `e : Y ≃ₜ Y'` and a point `y` of `Y`,
the map of local homology of `id × e : F × Y → F × Y'` in a degree `d` equal to `dim F + a` sends
the cross product `u × β` at `y` to the cross product of `u` with the image of `β` under `e`. -/
theorem eqToHom_localHomologyMap_prodMap_orientationLineCross {Y Y' : Type w}
    [TopologicalSpace Y] [TopologicalSpace Y'] (e : Y ≃ₜ Y') (y : Y) (a d : ℕ)
    (q : finrank ℝ F + a = d) (u : k ⊗[ℤ] orientationModule F)
    (β : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({((0 : F), e y)} : Set (F × Y'))) q.symm)).hom
      ((localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id F).prodMap e.toContinuousMap)
          (T := {((0 : F), e y)})
          (Set.preimage_prodMap_singleton_subset (fun _ h ↦ h) (fun _ hp ↦ e.injective hp)) d).hom
        ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
            ({((0 : F), y)} : Set (F × Y))) q)).hom
          (orientationLineCross k F y a (u ⊗ₜ β)))) =
      orientationLineCross k F (e y) a (u ⊗ₜ
        (localHomologyMap (ModuleCat.of k k) e.toContinuousMap (S := {y}) (T := {e y})
          (fun _ hp ↦ e.injective hp) a).hom β) := by
  subst q
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
  exact LinearMap.congr_fun (localHomologyMap_comp_orientationLineCross k F e.toContinuousMap
    (y := y) (y' := e y) (fun _ hp ↦ e.injective hp) a) (u ⊗ₜ[k] β)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F] in
/-- **Associativity of the cross product with orientation lines, in any degree.**
`SymplecticGeometry.orientationLineCross_assoc`, with the cross product with the orientation line
of `F₂` read in a degree `d` equal to `dim F₂ + a`, and the result in degree `dim F₁ + d`. -/
theorem orientationLineCross_assoc_eqToHom (F₁ F₂ : Type w) [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [FiniteDimensional ℝ F₂] {Y : Type w} [TopologicalSpace Y] (y : Y) (a d : ℕ)
    (hd : finrank ℝ F₂ + a = d) (e : finrank ℝ (F₁ × F₂) + a = finrank ℝ F₁ + d)
    (u₁ : k ⊗[ℤ] orientationModule F₁) (u₂ : k ⊗[ℤ] orientationModule F₂)
    (β : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a) :
    (localHomologyMap (ModuleCat.of k k) (Homeomorph.prodAssoc F₁ F₂ Y).toContinuousMap
        (S := {((0 : F₁ × F₂), y)}) (T := {((0 : F₁), (0 : F₂), y)})
        (fun _ hp ↦ (Homeomorph.prodAssoc F₁ F₂ Y).injective (mem_singleton_iff.1 hp))
        (finrank ℝ F₁ + d)).hom
      ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
          ({((0 : F₁ × F₂), y)} : Set ((F₁ × F₂) × Y))) e)).hom
        (orientationLineCross k (F₁ × F₂) y a
          (baseChangeOrientationModuleCrossEquiv k F₁ F₂ (u₁ ⊗ₜ u₂) ⊗ₜ β))) =
      orientationLineCross k F₁ ((0 : F₂), y) d
        (u₁ ⊗ₜ (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
            ({((0 : F₂), y)} : Set (F₂ × Y))) hd)).hom
          (orientationLineCross k F₂ y a (u₂ ⊗ₜ β))) := by
  subst hd
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
  exact orientationLineCross_assoc k F₁ F₂ y a u₁ u₂ β

end Cross

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F₁ : Type w} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {ν : T → F₁ × F₂} {C : Set T} (h : IsNormalCoordinate I I₂ ν C) (k : Type w) [CommRing k]

/-- **The stalk isomorphism of a slice of a slice.** Let `ν : T → F₁ × F₂` be a normal coordinate
of `C`, with its first slice `C₁` (`IsNormalCoordinate.fstSlice`), its second slice
`C₂ = Subtype.val ⁻¹' C ⊆ C₁` (`IsNormalCoordinate.sndSlice`), and `φ : C₂ ≃ₜ C` the
homeomorphism `Homeomorph.Set.preimageVal`, each slice with the charts that the steps give. At a
point `x` of `C` in the manifold interior of `T`, the stalk isomorphism
`(orientationSheaf k T I)_x ≃ (k ⊗ o_(F₁ × F₂)) ⊗ (orientationSheaf k C I₂)_x` of `ν` is the
composite of the stalk isomorphism of the first step, to `(k ⊗ o_F₁) ⊗ (orientationSheaf C₁)_x`;
on the second factor, the stalk isomorphism of the second step, to
`(k ⊗ o_F₂) ⊗ (orientationSheaf C₂)_x`, followed by the stalk isomorphism of `φ` to
`(orientationSheaf C)_x`; the associativity of the tensor product; and
`TauCeti.baseChangeOrientationModuleCrossEquiv k F₁ F₂` on the first two factors. The factors come
in the order `F₁`, `F₂`, slice, as in the cross products and the normal slice charts, so no sign
enters. -/
theorem orientationSheafStalkEquiv_eq_fstSlice_sndSlice (x : C)
    (hxT : (x : T) ∈ I.interior T) :
    letI := h.chartedSpace
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    letI := h.sndSliceChartedSpace
    h.orientationSheafStalkEquiv k x hxT ((h.mem_interior_iff x).2 hxT) =
      h.isNormalCoordinate_fstSlice.orientationSheafStalkEquiv k
          ⟨x, h.subset_fstSlice x.property⟩ hxT
          ((h.isNormalCoordinate_fstSlice.mem_interior_iff _).2 hxT) ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl k _)
          (h.isNormalCoordinate_sndSlice.orientationSheafStalkEquiv k
              ⟨⟨x, h.subset_fstSlice x.property⟩, h.mem_sndSlice_iff.2 x.property⟩
              ((h.isNormalCoordinate_fstSlice.mem_interior_iff _).2 hxT)
              ((h.mem_interior_sndSlice_iff _).2 hxT) ≪≫ₗ
            TensorProduct.congr (LinearEquiv.refl k _)
              -- `@`: the type of `φ` is `Subtype.val ⁻¹' C`, which carries the charts of the
              -- second slice only through `IsNormalCoordinate.sndSlice`
              (@orientationSheafStalkIsoOfIsHomeomorph k _ h.sndSlice C _ _ E₂ _ _ H₂ _ I₂
                  h.sndSliceChartedSpace H₂ _ I₂ h.chartedSpace _ _ _
                  (Homeomorph.Set.preimageVal h.subset_fstSlice).toContinuousMap
                  (Homeomorph.Set.preimageVal h.subset_fstSlice).isHomeomorph
                  ⟨⟨x, h.subset_fstSlice x.property⟩, h.mem_sndSlice_iff.2 x.property⟩ ≪≫
                eqToIso (congrArg (orientationSheaf k C I₂).presheaf.stalk
                  (Homeomorph.Set.preimageVal_apply h.subset_fstSlice _))).toLinearEquiv) ≪≫ₗ
        (TensorProduct.assoc k _ _ _).symm ≪≫ₗ
        TensorProduct.congr (baseChangeOrientationModuleCrossEquiv k F₁ F₂)
          (LinearEquiv.refl k _) := by
  let := h.chartedSpace
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  let := h.sndSliceChartedSpace
  have : Nonempty C := ⟨x⟩
  have hxC : x ∈ I₂.interior C := (h.mem_interior_iff x).2 hxT
  have he := h.isNormalSliceChart_chart x
  have he₁ := h.isNormalSliceChart_fstSliceChart x
  have he₂ := h.isNormalSliceChart_sndSliceChart x
  have hx := h.mem_chart_source x
  set x₁ : h.fstSlice := ⟨x, h.subset_fstSlice x.property⟩
  set x₂ : h.sndSlice := ⟨x₁, h.mem_sndSlice_iff.2 x.property⟩
  have hx₁ : (x₁ : T) ∈ (h.fstSliceChart x).source := by simpa using hx
  have hx₂ : (x₂ : h.fstSlice) ∈ (h.sndSliceChart x).source := by simpa using hx
  have hx₁T : x₁ ∈ (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice :=
    (h.isNormalCoordinate_fstSlice.mem_interior_iff _).2 hxT
  have hx₂C : x₂ ∈ I₂.interior h.sndSlice := (h.mem_interior_sndSlice_iff _).2 hxT
  -- read the stalk isomorphisms of the two steps through the charts that `ν` gives at `x`
  rw [h.isNormalCoordinate_fstSlice.orientationSheafStalkEquiv_eq k he₁ x₁ hx₁ hxT hx₁T,
    h.isNormalCoordinate_sndSlice.orientationSheafStalkEquiv_eq k he₂ x₂ hx₂ hx₁T hx₂C]
  refine LinearEquiv.ext fun s ↦ ?_
  -- compare both sides after the cross product with the orientation line of `F₁ × F₂`
  have hinj : Function.Injective (orientationLineCross k (F₁ × F₂) x (finrank ℝ E₂) ∘
      TensorProduct.map LinearMap.id
        (orientationSheafStalkIsoOfMemInterior k C I₂ ⟨x, hxC⟩).hom.hom) :=
    (bijective_orientationLineCross k (F₁ × F₂) x _).injective.comp
      (TensorProduct.congr (LinearEquiv.refl k _)
        (orientationSheafStalkIsoOfMemInterior k C I₂ ⟨x, hxC⟩).toLinearEquiv).injective
  refine hinj ?_
  simp only [Function.comp_apply]
  rw [h.orientationSheafStalkEquiv_eq k he x hx hxT hxC,
    he.orientationLineCross_map_orientationSheafStalkEquiv k x hx hxT hxC s,
    ← Iso.inv_hom_id_apply (he₁.localHomologyProductChartIso k x₁ hx₁ hxT)
      ((orientationSheafInteriorStalkIso k T I ⟨x, hxT⟩).hom s),
    ← he₁.orientationLineCross_map_orientationSheafStalkEquiv k x₁ hx₁ hxT hx₁T s,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  generalize he₁.orientationSheafStalkEquiv k x₁ hx₁ hxT hx₁T s = z
  -- the product chart of `ν` is that of the first step after reassociation, excision and `id × g`
  refine Eq.trans ?_ (Iso.hom_inv_id_apply (he.localHomologyProductChartIso k x hx hxT) _)
  refine congrArg (ConcreteCategory.hom (he.localHomologyProductChartIso k x hx hxT).inv) ?_
  rw [h.localHomologyProductChartIso_chart_hom k x hxT]
  simp only [ConcreteCategory.comp_apply]
  refine congrArg (ConcreteCategory.hom (he₁.localHomologyProductChartIso k x₁ hx₁ hxT).hom) ?_
  symm
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u₁ t =>
  obtain ⟨t, rfl⟩ := (he₂.orientationSheafStalkEquiv k x₂ hx₂ hx₁T hx₂C).symm.surjective t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | tmul u₂ w =>
  simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply]
  -- the reassociation splits off the orientation line of `F₁`, and excision and `id × g` act on
  -- the second factor
  rw [orientationLineCross_assoc_eqToHom k F₁ F₂ x _ _ finrank_prod.symm
      (by rw [finrank_prod, finrank_prod, add_assoc]),
    localHomologyIsoOfIsOpenEmbedding_inv_orientationLineCross k F₁
      (h.sndSliceProductChartSource x).isOpen
      ⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hxT⟩]
  refine (LinearMap.congr_fun (localHomologyMap_comp_orientationLineCross k F₁
    (h.sndSliceProductChartMap x) (h.sndSliceProductChartMap_preimage_singleton hxT)
    (finrank ℝ (F₂ × E₂))) _).trans
    (congrArg (fun y ↦ orientationLineCross k F₁ x₁ (finrank ℝ (F₂ × E₂)) (u₁ ⊗ₜ[k] y)) ?_)
  -- the stalk isomorphism of the second step, read in local homology
  have hR := he₂.orientationLineCross_map_orientationSheafStalkEquiv k x₂ hx₂ hx₁T hx₂C
    ((he₂.orientationSheafStalkEquiv k x₂ hx₂ hx₁T hx₂C).symm (u₂ ⊗ₜ[k] w))
  rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply] at hR
  refine (Eq.trans ?_ (congrArg (fun y ↦ (localHomologyMap (ModuleCat.of k k)
      (ContinuousMap.subtypeVal ((𝓘(ℝ, F₂).prod I₂).interior h.fstSlice))
      (Subtype.val_injective.preimage_singleton ⟨x₁, hx₁T⟩).subset
      (finrank ℝ (F₂ × E₂))).hom
    ((he₂.localHomologyProductChartIso k x₂ hx₂ hx₁T).hom.hom y)) hR)).trans ?_
  swap
  · rw [Iso.inv_hom_id_apply, orientationSheafStalkIsoOfMemInterior_hom,
      ConcreteCategory.comp_apply]
  -- the homeomorphism `φ` of the second slice onto `C`, on stalks and on local homology
  have hφ : ∀ (z : C)
      (hz : (Homeomorph.Set.preimageVal h.subset_fstSlice).toContinuousMap x₂ = z)
      (hzC : z ∈ I₂.interior C),
      (orientationSheafStalkIsoOfMemInterior k C I₂ ⟨z, hzC⟩).hom.hom
        ((eqToHom (congrArg (orientationSheaf k C I₂).presheaf.stalk hz)).hom
          ((@orientationSheafStalkIsoOfIsHomeomorph k _ h.sndSlice C _ _ E₂ _ _ H₂ _ I₂
            h.sndSliceChartedSpace H₂ _ I₂ h.chartedSpace _ _ _
            (Homeomorph.Set.preimageVal h.subset_fstSlice).toContinuousMap
            (Homeomorph.Set.preimageVal h.subset_fstSlice).isHomeomorph x₂).hom.hom w)) =
      (localHomologyMap (ModuleCat.of k k)
        (Homeomorph.Set.preimageVal h.subset_fstSlice).toContinuousMap
        (S := {x₂}) (T := {z})
        (fun _ hp ↦ (Homeomorph.Set.preimageVal h.subset_fstSlice).injective
          ((mem_singleton_iff.1 hp).trans hz.symm)) (finrank ℝ E₂)).hom
        ((orientationSheafStalkIsoOfMemInterior k h.sndSlice I₂ ⟨x₂, hx₂C⟩).hom.hom w) := by
    rintro _ rfl hzC
    exact ConcreteCategory.congr_hom
      (@orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
        k _ h.sndSlice C _ _ E₂ _ _ H₂ _ I₂ h.sndSliceChartedSpace H₂ _ I₂ h.chartedSpace _ _ _
        _ (Homeomorph.Set.preimageVal h.subset_fstSlice).isHomeomorph ⟨x₂, hx₂C⟩ hzC) w
  rw [Iso.toLinearEquiv_apply, Iso.trans_hom, eqToIso.hom, ConcreteCategory.comp_apply,
    hφ x (Homeomorph.Set.preimageVal_apply h.subset_fstSlice _) hxC]
  generalize (orientationSheafStalkIsoOfMemInterior k h.sndSlice I₂ ⟨x₂, hx₂C⟩).hom.hom w = β
  -- `localHomologyMap_sndSliceProductChartMap` reads `g` through the product chart of the second
  -- step at `φ⁻¹ x`, which is `x₂` only up to `Homeomorph.Set.preimageVal_symm_apply`
  have hg : ∀ (y : h.sndSlice)
      (hy : (Homeomorph.Set.preimageVal h.subset_fstSlice).symm x = y)
      (hy₁ : (y : h.fstSlice) = x₁) (hy₂ : (y : h.fstSlice) ∈ (h.sndSliceChart x).source)
      (hyT : (y : h.fstSlice) ∈ (𝓘(ℝ, F₂).prod I₂).interior h.fstSlice)
      (β : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set h.sndSlice)
        (finrank ℝ E₂)),
      (localHomologyMap (ModuleCat.of k k) (h.sndSliceProductChartMap x)
          (h.sndSliceProductChartMap_preimage_singleton hxT) (finrank ℝ (F₂ × E₂))).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
            (h.sndSliceProductChartSource x).isOpen.isOpenEmbedding_subtypeVal
            ⟨((0 : F₂), x), h.mk_zero_mem_sndSliceProductChartSource hxT⟩
            (finrank ℝ (F₂ × E₂))).inv.hom
          ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
              ({((0 : F₂), x)} : Set (F₂ × C))) finrank_prod.symm)).hom
            (orientationLineCross k F₂ x (finrank ℝ E₂)
              (u₂ ⊗ₜ[k] (localHomologyMap (ModuleCat.of k k)
                (Homeomorph.Set.preimageVal h.subset_fstSlice).toContinuousMap
                (S := {y}) (T := {x})
                (fun p hp ↦ ((Homeomorph.Set.preimageVal h.subset_fstSlice).eq_symm_apply.2
                  (mem_singleton_iff.1 hp)).trans hy) (finrank ℝ E₂)).hom β)))) =
        (localHomologyMap (ModuleCat.of k k)
            (ContinuousMap.subtypeVal ((𝓘(ℝ, F₂).prod I₂).interior h.fstSlice))
            (S := {⟨(y : h.fstSlice), hyT⟩}) (T := {x₁})
            (fun p hp ↦ Subtype.ext ((mem_singleton_iff.1 hp).trans hy₁.symm))
            (finrank ℝ (F₂ × E₂))).hom
          ((he₂.localHomologyProductChartIso k y hy₂ hyT).hom.hom
            (orientationLineCross k F₂ y (finrank ℝ E₂) (u₂ ⊗ₜ[k] β))) := by
    rintro _ rfl hy₁ hy₂ hyT β
    rw [h.localHomologyMap_sndSliceProductChartMap k x hxT]
    simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
    -- `erw`: the target is well typed only up to unfolding `IsNormalCoordinate.sndSlice`
    erw [ConcreteCategory.comp_apply, eqToHom_localHomologyMap_prodMap_orientationLineCross]
    · -- `φ⁻¹` undoes `φ` on local homology
      have hβ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (localHomologyMap_comp_localHomologyMap_symm
          (ModuleCat.of k k) (Homeomorph.Set.preimageVal h.subset_fstSlice)
          (S := {(Homeomorph.Set.preimageVal h.subset_fstSlice).symm x}) (T := {x})
          (fun p hp ↦ ((Homeomorph.Set.preimageVal h.subset_fstSlice).eq_symm_apply.2
            (mem_singleton_iff.1 hp)))
          (fun _ hp ↦ (Homeomorph.Set.preimageVal h.subset_fstSlice).symm.injective hp)
          (finrank ℝ E₂))) β
      simp only [ModuleCat.hom_comp, ModuleCat.hom_id] at hβ
      erw [hβ]
      -- the sides differ only in `LinearMap.id` and in `ConcreteCategory.hom` against
      -- `ModuleCat.Hom.hom`, which `rw` cannot reach here, for the same reason
      rfl
    exact finrank_prod.symm
  exact hg x₂ (by ext; simp [x₂, x₁]) rfl hx₂ hx₁T β

end IsNormalCoordinate

end SymplecticGeometry

end
