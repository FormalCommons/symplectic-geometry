/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.StratumBoundarySlice
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank

/-!
# The slice comparisons of the closed strata and the restriction maps of orientation sheaves

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and
let `I ⊆ J` and `s < t` with `dim t = dim s + 1`. Write `Y_I^s = σ.regStratumIic I s` for the closed
stratum of `s` in the regular locus `X_I^reg` and `∂Y_I^t = σ.regStratumIio I t` for the boundary of
the closed stratum of `t`, so that `Y_I^s ⊆ ∂Y_I^t`. Write `C_IJ = regLocusSlice h` for the slice of
`X_J^reg` over `X_I^reg`.

* `regStratumSliceToRegStratumIioSlice h hst`: the inclusion of the slice `C_IJ ∩ Y_J^s` in the
  slice `C_IJ ∩ ∂Y_J^t`.
* `regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice`: the footprint maps of the
  two slices commute with these inclusions and the inclusion `Y_I^s → ∂Y_I^t`.
* `sliceNormalOrientationIso_restrictMap`: the slice comparisons
  `regStratumSliceNormalOrientationIso` of `C_IJ ∩ Y_J^s` and
  `regStratumIioSliceNormalOrientationIso` of `C_IJ ∩ ∂Y_J^t` commute with the restriction maps
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` of `Y_J^s` and `Y_I^s` from
  `∂Y_J^t` and `∂Y_I^t`, the last factors of `regStratumBoundaryMap`, with no sign.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, conditions 2 and 3).
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct Set.Notation Manifold

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

section Inclusion

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- For `s < t`, the inclusion of the slice `C_IJ ∩ Y_J^s` in the closed stratum of `s` into the
slice `C_IJ ∩ ∂Y_J^t` in the boundary of the closed stratum of `t`. -/
def regStratumSliceToRegStratumIioSlice {I J : Finset A} (h : I ⊆ J) {s t : S} (hst : s < t) :
    C(σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h, σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) where
  toFun y := ⟨⟨y.val.val, regStratumIic_subset_regStratumIio hst y.val.property⟩, y.property⟩
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

@[simp]
theorem coe_coe_regStratumSliceToRegStratumIioSlice_apply {I J : Finset A} (h : I ⊆ J) {s t : S}
    (hst : s < t) (y : σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :
    ((σ.regStratumSliceToRegStratumIioSlice h hst y : σ.regStratumIio J t) : 𝒜.regLocus J) =
      (y : σ.regStratumIic J s) :=
  (rfl)

/-- The footprint maps of the slices `C_IJ ∩ Y_J^s` and `C_IJ ∩ ∂Y_J^t` agree along the inclusion
of the first slice in the second and the inclusion `Y_I^s → ∂Y_I^t`. -/
theorem regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice {I J : Finset A}
    (h : I ⊆ J) {s t : S} (hst : s < t) :
    (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)).comp
        (σ.regStratumSliceToRegStratumIioSlice h hst) =
      (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
        (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) := by
  ext y
  simp only [ContinuousMap.comp_apply, coe_regLocusSliceInterFootprint_apply,
    ContinuousMap.coe_inclusion, coe_inclusion]
  congr 1

end Inclusion

/-- A step of `sliceNormalOrientationIso_restrictMap`. For `a ≫ b = h = c ≫ r` and `e : F = G`, an
equality `eqToHom e` under `a^* b^*`, followed by the two identifications of iterated pullbacks with
`h^*`, by a map `χ G : r^* G ⟶ T G` under `c^*` and by `eqToHom` back along `e`, is the same chain
for `F` without the `eqToHom`s. The factors `φ₀` and `φ₂` and the target `R` are left free, with
their values as hypotheses, so that the lemma rewrites a chain whose sites and objects agree with
these only by unfolding. -/
@[reassoc]
private theorem eqToHom_cancel_aux (k : Type u) [CommRing k] {W Y Y' Z : TopCat.{u}}
    {C D : Type*} [Category C] [Category D]
    (a : W ⟶ Y) (b : Y ⟶ Z) (c : W ⟶ Y') (r : Y' ⟶ Z) {h : W ⟶ Z}
    (w₁ : a ≫ b = h) (w₂ : c ≫ r = h)
    (Φ : Sheaf (Opens.grothendieckTopology W) (ModuleCat.{u} k) ⥤ C) (Ψ : C ⥤ D)
    {F G : Sheaf (Opens.grothendieckTopology Z) (ModuleCat.{u} k)} (e : F = G)
    (T : Sheaf (Opens.grothendieckTopology Z) (ModuleCat.{u} k) →
      Sheaf (Opens.grothendieckTopology Y') (ModuleCat.{u} k))
    (χ : ∀ X, (Sheaf.pullback (ModuleCat.{u} k) r).obj X ⟶ T X)
    {R : D} (φ₀ : Ψ.obj (Φ.obj ((Sheaf.pullback (ModuleCat.{u} k) a).obj
      ((Sheaf.pullback (ModuleCat.{u} k) b).obj F))) ⟶
        Ψ.obj (Φ.obj ((Sheaf.pullback (ModuleCat.{u} k) a).obj
          ((Sheaf.pullback (ModuleCat.{u} k) b).obj G))))
    (φ₂ : Ψ.obj (Φ.obj ((Sheaf.pullback (ModuleCat.{u} k) c).obj
      ((Sheaf.pullback (ModuleCat.{u} k) r).obj G))) ⟶ R)
    (hR : R = Ψ.obj (Φ.obj ((Sheaf.pullback (ModuleCat.{u} k) c).obj (T F))))
    (hφ₀ : φ₀ = Ψ.map (Φ.map ((Sheaf.pullback (ModuleCat.{u} k) a).map
        ((Sheaf.pullback (ModuleCat.{u} k) b).map (eqToHom e)))))
    (hφ₂ : φ₂ = Ψ.map (Φ.map ((Sheaf.pullback (ModuleCat.{u} k) c).map (χ G))) ≫
      Ψ.map (Φ.map ((Sheaf.pullback (ModuleCat.{u} k) c).map (eqToHom (congrArg T e.symm)))) ≫
      eqToHom hR.symm) :
    φ₀ ≫
      Ψ.map (Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) w₁).hom.app G)) ≫
      Ψ.map (Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) w₂).inv.app G)) ≫ φ₂ =
    Ψ.map (Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) w₁).hom.app F)) ≫
      Ψ.map (Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) w₂).inv.app F)) ≫
      Ψ.map (Φ.map ((Sheaf.pullback (ModuleCat.{u} k) c).map (χ F))) ≫ eqToHom hR.symm := by
  subst e hφ₀ hφ₂
  simp

/-- A step of `sliceNormalOrientationIso_restrictMap`. For `φC ≫ pre = h₁ = pre' ≫ i`, a map
`χ X : i^* X ⟶ X` natural in `ψ : F ⟶ G`, and a functor `Φ`, the inverse image `φC^* pre^* ψ`
followed by the identifications of iterated pullbacks with `h₁^*` and by `pre'^* (χ G)` is the same
chain for `F` followed by `pre'^* ψ`: it moves `ψ` to the end. The three factors after `ψ` and
their target are left free, with their values as one hypothesis, so that the lemma rewrites a
chain whose sites and objects agree with these only by unfolding. -/
private theorem pullback_map_pullbackIdIso_aux (k : Type u) [CommRing k] {P' P Y : TopCat.{u}}
    {C : Type*} [Category C]
    (Φ : Sheaf (Opens.grothendieckTopology P') (ModuleCat.{u} k) ⥤ C)
    (φC : P' ⟶ P) (pre : P ⟶ Y) (pre' : P' ⟶ Y) (i : Y ⟶ Y) {h₁ : P' ⟶ Y}
    (e₁ : φC ≫ pre = h₁) (e₂ : pre' ≫ i = h₁)
    (χ : ∀ X, (Sheaf.pullback (ModuleCat.{u} k) i).obj X ⟶ X)
    {F G : Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k)} (ψ : F ⟶ G)
    (hχ : (Sheaf.pullback (ModuleCat.{u} k) i).map ψ ≫ χ G = χ F ≫ ψ) {R₁ R₂ R : C}
    (φ₁ : Φ.obj ((Sheaf.pullback (ModuleCat.{u} k) φC).obj
      ((Sheaf.pullback (ModuleCat.{u} k) pre).obj G)) ⟶ R₁) (φ₂ : R₁ ⟶ R₂) (φ₃ : R₂ ⟶ R)
    (hR : R = Φ.obj ((Sheaf.pullback (ModuleCat.{u} k) pre').obj G))
    (hφ : φ₁ ≫ φ₂ ≫ φ₃ = Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₁).hom.app G) ≫
      Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₂).inv.app G) ≫
      Φ.map ((Sheaf.pullback (ModuleCat.{u} k) pre').map (χ G)) ≫ eqToHom hR.symm) :
    Φ.map ((Sheaf.pullback (ModuleCat.{u} k) φC).map
      ((Sheaf.pullback (ModuleCat.{u} k) pre).map ψ)) ≫ φ₁ ≫ φ₂ ≫ φ₃ =
    Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₁).hom.app F) ≫
      Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₂).inv.app F) ≫
      Φ.map ((Sheaf.pullback (ModuleCat.{u} k) pre').map (χ F)) ≫
      Φ.map ((Sheaf.pullback (ModuleCat.{u} k) pre').map ψ) ≫ eqToHom hR.symm := by
  rw [hφ]
  subst hR
  simp only [eqToHom_refl, Category.comp_id, ← Functor.map_comp]
  congr 1
  rw [Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc,
    Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc]
  simp only [← Functor.map_comp, hχ]
/-- A step of `sliceNormalOrientationIso_restrictMap`. For `φC ≫ pre = pre' = pre' ≫ 𝟙 Y` and a
functor `Φ`, the identification of iterated pullbacks for the first equation, the inverse of the
one for the second, and `pre'^*` of `pullbackIdIso`, under `Φ`, compose to the first
identification. The three factors and their target are left free, with their values as
hypotheses, so that the lemma rewrites a chain whose maps and objects agree with these only by
unfolding. -/
private theorem pullbackCompIsoOfEq_hom_app_comp_pullbackIdIso_aux (k : Type u)
    [CommRing k] {P' P Y : TopCat.{u}} {C : Type*} [Category C]
    (Φ : Sheaf (Opens.grothendieckTopology P') (ModuleCat.{u} k) ⥤ C)
    (φC : P' ⟶ P) (pre : P ⟶ Y) (pre' : P' ⟶ Y) (e₁ : φC ≫ pre = pre')
    (e₂ : pre' ≫ 𝟙 Y = pre') (F : Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k))
    {R₁ R₂ R : C}
    (φ₁ : Φ.obj ((Sheaf.pullback (ModuleCat.{u} k) φC).obj
      ((Sheaf.pullback (ModuleCat.{u} k) pre).obj F)) ⟶ R₁) (φ₂ : R₁ ⟶ R₂) (φ₃ : R₂ ⟶ R)
    (hR : R = Φ.obj ((Sheaf.pullback (ModuleCat.{u} k) pre').obj F))
    (hφ : φ₁ ≫ φ₂ ≫ φ₃ = Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₁).hom.app F) ≫
      Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₂).inv.app F) ≫
      Φ.map ((Sheaf.pullback (ModuleCat.{u} k) pre').map
        ((Sheaf.pullbackIdIso (ModuleCat.{u} k) Y).hom.app F)) ≫ eqToHom hR.symm) :
    φ₁ ≫ φ₂ ≫ φ₃ =
      Φ.map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e₁).hom.app F) ≫ eqToHom hR.symm := by
  rw [hφ, Sheaf.pullbackCompIsoOfEq_inv_app_comp_id]
  subst hR
  simp only [eqToHom_refl, Category.comp_id, ← Functor.map_comp]
  simp


/-- A step of `sliceNormalOrientationIso_restrictMap`. On stalks, the inverse of the
identification `f^* g^* F ≅ h^* F` of iterated pullbacks, read through `stalkPullbackIso` along a
map `m = h`, is `stalkPullbackIso` along `g` and then along `f`. The factor `φ` and its target are
left free, with their values as hypotheses, so that the lemma rewrites a chain in which `m` and
`h` agree only by unfolding. -/
private theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_aux
    (k : Type u) [CommRing k] {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {h m : X ⟶ Z}
    (hfg : f ≫ g = h) (hm : m = h) (F : Z.Sheaf (ModuleCat.{u} k)) (x : X) {C : ModuleCat.{u} k}
    (φ : ((Sheaf.pullback (ModuleCat.{u} k) m).obj F).presheaf.stalk x ⟶ C)
    (hC : C = ((Sheaf.pullback (ModuleCat.{u} k) f).obj
      ((Sheaf.pullback (ModuleCat.{u} k) g).obj F)).presheaf.stalk x)
    (hφ : φ = eqToHom (by subst hm; rfl) ≫ (Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) hfg).inv.app F).hom ≫ eqToHom hC.symm) :
    (Sheaf.stalkPullbackIso _ m F x).hom ≫ φ =
      eqToHom (congrArg F.presheaf.stalk ((ConcreteCategory.congr_hom (hm.trans hfg.symm) x).trans
          (TopCat.comp_app f g x))) ≫
        (Sheaf.stalkPullbackIso _ g F (f x)).hom ≫
          (Sheaf.stalkPullbackIso _ f ((Sheaf.pullback _ g).obj F) x).hom ≫ eqToHom hC.symm := by
  subst hφ hm hC
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq
    _ _ _ _ _

/-- A step of `sliceNormalOrientationIso_restrictMap`. An identification of stalks after
`stalkPullbackIso` at `x`, into the stalk of a sheaf `G` at a point `x' = x`, moves in front of
it, where it becomes the identification of the stalks of `F` at `f x` and `f x'`; what is left
behind identifies the stalk of `f^* F` at `x'` with that of `G`. -/
@[reassoc]
private theorem stalkPullbackIso_hom_comp_eqToHom_aux (k : Type u) [CommRing k]
    {X Y : TopCat.{u}} (f : X ⟶ Y) (F : Y.Sheaf (ModuleCat.{u} k)) (G : X.Sheaf (ModuleCat.{u} k))
    {x x' : X} (e : x = x')
    (h : ((Sheaf.pullback (ModuleCat.{u} k) f).obj F).presheaf.stalk x = G.presheaf.stalk x') :
    (Sheaf.stalkPullbackIso _ f F x).hom ≫ eqToHom h =
      eqToHom (congrArg (fun y ↦ F.presheaf.stalk (f y)) e) ≫
        (Sheaf.stalkPullbackIso _ f F x').hom ≫
          eqToHom ((congrArg (fun y ↦ ((Sheaf.pullback (ModuleCat.{u} k) f).obj F).presheaf.stalk y)
            e.symm).trans h) := by
  subst e
  simp

section RestrictMap

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

/-- A step of `sliceNormalOrientationIso_restrictMap`: the coherence of the identifications of
iterated pullbacks of the orientation sheaf of `∂Y_J^t` to the interior `D°` of `D = C_IJ ∩ Y_J^s`
that is left at the end of its proof. The two sides are composites of identifications
`TopCat.Sheaf.pullbackCompIsoOfEq` and `TopCat.Sheaf.pullbackIdIso`, one through `D` and the
interior `Y_J^s°` of `Y_J^s`, the other through `D' = C_IJ ∩ ∂Y_J^t`; they are compared on
stalks. -/
private theorem sliceNormalOrientationIso_restrictMap_coherence_aux {I J : Finset A} (h : I ⊆ J)
    {s t : S} (hst : s < t) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice h s).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
    let φJ : C((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h),
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) :=
      ⟨fun y ↦ ⟨⟨y.val.val, Set.ext_iff.1 (σ.isNormalCoordinate_regStratumSlice h s).interior_eq
        y.val |>.1 y.property⟩, y.val.property⟩, by fun_prop⟩
    let φ' : C((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h),
      ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
        (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
            (σ.regStratumIic J s)))) ⁻¹' (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)) :=
      ⟨fun y ↦ ⟨⟨y.val.val, Set.ext_iff.1 (σ.isNormalCoordinate_regStratumSlice h s).interior_eq
        y.val |>.1 y.property⟩, y.val.property⟩, by fun_prop⟩
    let φC : ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
        (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
            (σ.regStratumIic J s)))) ⁻¹' (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) ≃ₜ
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :=
      Homeomorph.refl _
    (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) :
        ℤ)).toNat).interior (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))) (g := ofHom
        (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))) (h := (ofHom φJ ≫
        ofHom (ContinuousMap.subtypeVal (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
        ℤ)).toNat).interior (σ.regStratumIic J s)) ⁻¹' (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))
        ≫ ofHom (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
        (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))) (by
        ext; rfl)).hom.app ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
        (regStratumIic_subset_regStratumIio hst)))).obj (orientationSheaf k (σ.regStratumIio J t)
        (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) -
        1).toNat))) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom φJ ≫ ofHom (ContinuousMap.subtypeVal
          (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)) ⁻¹' (σ.regStratumIic
          J s ↓∩ 𝒜.regLocusSlice h)))) (g := ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s)))) (h := (ofHom φJ ≫ ofHom
          (ContinuousMap.subtypeVal (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)) ⁻¹'
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))) ≫ ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s)))) rfl).inv.app ((Sheaf.pullback (ModuleCat.{u}
          k) (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)))).obj
          (orientationSheaf k (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑
          α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat))) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom φJ) (g := ofHom
          (ContinuousMap.subtypeVal (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)) ⁻¹'
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))) (h := ofHom φJ ≫ ofHom
          (ContinuousMap.subtypeVal (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)) ⁻¹'
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))) rfl).inv.app ((Sheaf.pullback (ModuleCat.{u}
          k) (ofHom (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈
          J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))))).obj
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst)))).obj (orientationSheaf k (σ.regStratumIio J t)
          (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) -
          1).toNat)))) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom φ') (g := ofHom φC.toContinuousMap)
          (h := ofHom φJ) (by ext; rfl)).inv.app ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
          (ContinuousMap.subtypeVal (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)) ⁻¹'
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))).obj ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))))).obj
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst)))).obj (orientationSheaf k (σ.regStratumIio J t)
          (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) -
          1).toNat))))) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ')).map ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
          φC.toContinuousMap)).map ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
          (ContinuousMap.subtypeVal (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)) ⁻¹'
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))).map ((Sheaf.pullbackCompIsoOfEq
          (ModuleCat.{u} k) (f := ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s)))) (g := ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst))) (h := ofHom ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst)).comp (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s))))) rfl).hom.app (orientationSheaf k
          (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ) - 1).toNat))))) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ')).map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u}
          k) (f := ofHom φC.toContinuousMap) (g := ofHom (ContinuousMap.subtypeVal
          (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)) ⁻¹' (σ.regStratumIic
          J s ↓∩ 𝒜.regLocusSlice h)))) (h := ofHom (ContinuousMap.subtypeVal
          ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
          (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹' (σ.regStratumIio
          J t ↓∩ 𝒜.regLocusSlice h))) ≫ ofHom (Homeomorph.refl ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J
          s))).toContinuousMap) rfl).hom.app ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
          ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
          (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))))).obj
          (orientationSheaf k (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑
          α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)))) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ')).map ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u}
          k) (f := ofHom (ContinuousMap.subtypeVal ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst)).comp (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹' (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice
          h)))) (g := ofHom (Homeomorph.refl ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))).toContinuousMap) (h
          := ofHom (ContinuousMap.subtypeVal ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst)).comp (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹' (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice
          h))) ≫ ofHom (Homeomorph.refl ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))).toContinuousMap)
          rfl).inv.app ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst)).comp (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s)))))).obj (orientationSheaf k (σ.regStratumIio J
          t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) -
          1).toNat)))) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ')).map ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
          (ContinuousMap.subtypeVal ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio
          hst)).comp (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈
          J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
          (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h))))).map ((Sheaf.pullbackIdIso (ModuleCat.{u} k)
          (TopCat.of ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α)
          : ℤ)).toNat).interior (σ.regStratumIic J s)))).hom.app ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
          (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))))).obj
          (orientationSheaf k (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑
          α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat))))) =
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) :
        ℤ)).toNat).interior (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom (ContinuousMap.subtypeVal
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))) (g := ofHom (ContinuousMap.inclusion
        (regStratumIic_subset_regStratumIio hst))) (h := ofHom (ContinuousMap.subtypeVal
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) ≫ ofHom (ContinuousMap.inclusion
        (regStratumIic_subset_regStratumIio hst))) rfl).hom.app (orientationSheaf k (σ.regStratumIio
        J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) -
        1).toNat))) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))).map (Y :=
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceToRegStratumIioSlice h
          hst))).obj ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
          (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).obj (orientationSheaf k (σ.regStratumIio J
          t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) -
          1).toNat)))) ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom
          (σ.regStratumSliceToRegStratumIioSlice h hst)) (g := ofHom (ContinuousMap.subtypeVal
          (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h))) (h := ofHom (ContinuousMap.subtypeVal
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) ≫ ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst))) (by ext; rfl)).inv.app (orientationSheaf k
          (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ) - 1).toNat))) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))) (g := ofHom
          (σ.regStratumSliceToRegStratumIioSlice h hst)) (h := ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))) ≫ ofHom
          (σ.regStratumSliceToRegStratumIioSlice h hst)) rfl).hom.app ((Sheaf.pullback
          (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice
          h)))).obj (orientationSheaf k (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u}
          (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat))) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))) ≫ ofHom
          (σ.regStratumSliceToRegStratumIioSlice h hst)) (g := ofHom (ContinuousMap.subtypeVal
          (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h))) (h := (ofHom φ' ≫ ofHom
          (ContinuousMap.subtypeVal ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio
          hst)).comp (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈
          J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
          (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))) ≫ ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s))) ≫ ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst))) (by ext; rfl)).hom.app (orientationSheaf k
          (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ) - 1).toNat)) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom φ' ≫ ofHom (ContinuousMap.subtypeVal
          ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
          (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹' (σ.regStratumIio
          J t ↓∩ 𝒜.regLocusSlice h)))) (g := ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s))) ≫ ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst))) (h := (ofHom φ' ≫ ofHom
          (ContinuousMap.subtypeVal ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio
          hst)).comp (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈
          J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
          (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))) ≫ ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
          ℤ)).toNat).interior (σ.regStratumIic J s))) ≫ ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIio hst))) rfl).inv.app (orientationSheaf k
          (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ) - 1).toNat)) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom φ') (g := ofHom
          (ContinuousMap.subtypeVal ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio
          hst)).comp (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈
          J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
          (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))) (h := ofHom φ' ≫ ofHom
          (ContinuousMap.subtypeVal ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio
          hst)).comp (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈
          J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
          (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))) rfl).inv.app ((Sheaf.pullback (ModuleCat.{u}
          k) (ofHom (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈
          J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ≫ ofHom
          (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)))).obj (orientationSheaf
          k (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J,
          (Module.finrank ℝ (E α) : ℤ) - 1).toNat))) := by
  intro φJ φ' φC
  let := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  let := (σ.isNormalCoordinate_regStratumSlice h s).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
  conv_lhs => enter [2, 2, 2, 2, 2]; rw [pullbackCompIsoOfEq_hom_app_comp_pullbackIdIso_aux k _ _ _
      _ (by ext; rfl) (by ext; rfl) _ _ _ _ ?_ ?_]
  refine TopCat.Sheaf.hom_ext_of_stalkFunctor_map fun x ↦ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  rw [← cancel_epi ((Sheaf.stalkPullbackIso _ _ _ _).hom), ← cancel_epi ((Sheaf.stalkPullbackIso _ _
      _ _).hom), ← cancel_epi ((Sheaf.stalkPullbackIso _ _ _ _).hom)]
  rw [Sheaf.stalkPullbackIso_hom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_hom_app_assoc]
  rw [Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc]
  rw [Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc]
  rw [Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc]
  rw [← Sheaf.stalkPullbackIso_hom_naturality_assoc, ← Sheaf.stalkPullbackIso_hom_naturality_assoc]
  simp only [TopCat.Presheaf.eqToHom_congrArg_stalk _ rfl, TopCat.Presheaf.stalkSpecializes_refl,
      Category.id_comp]
  rw [Sheaf.stalkPullbackIso_hom_comp_eqToHom_assoc _ _ ?_]
  rw [Sheaf.stalkPullbackIso_hom_comp_eqToHom_assoc _ _ ?_]
  rw [Sheaf.stalkPullbackIso_hom_comp_eqToHom_assoc _ _ ?_]
  rw [Sheaf.stalkPullbackIso_hom_comp_eqToHom_assoc _ _ ?_]
  rw [eqToHom_trans_assoc]
  rw [← Sheaf.stalkPullbackIso_hom_naturality_assoc]
  rw [Sheaf.stalkPullbackIso_hom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_hom_app_assoc]
  rw [← Sheaf.stalkPullbackIso_hom_naturality_assoc]
  rw [Sheaf.stalkPullbackIso_hom_eq_of_eq (ofHom (ContinuousMap.subtypeVal
      (⇑(ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
      (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹' (σ.regStratumIic J s
      ↓∩ 𝒜.regLocusSlice h)))) (F' := (Sheaf.pullback (ModuleCat.{u} k) (ofHom
      ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
      (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))))).obj (orientationSheaf
      k (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank
      ℝ (E α) : ℤ) - 1).toNat))) ?_]
  rw [Sheaf.stalkPullbackIso_hom_eq_of_eq (ofHom φC.toContinuousMap) (F' := (Sheaf.pullback
      (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal (⇑(ContinuousMap.subtypeVal
      ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
      ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹' (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice
      h))))).obj ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.inclusion
      (regStratumIic_subset_regStratumIio hst)).comp (ContinuousMap.subtypeVal
      ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
      ℤ)).toNat).interior (σ.regStratumIic J s)))))).obj (orientationSheaf k (σ.regStratumIio J t)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) -
      1).toNat)))) ?_]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  rw [Sheaf.stalkPullbackIso_hom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_hom_app_assoc]
  rw [Sheaf.stalkFunctor_map_eqToHom_hom]
  rw [← Sheaf.stalkPullbackIso_hom_naturality_assoc, ← Sheaf.stalkPullbackIso_hom_naturality_assoc]
  rw [Sheaf.stalkPullbackIso_hom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_hom_app_assoc]
  rw [Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc]
  rw [Sheaf.stalkPullbackIso_hom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_hom_app_assoc]
  rw [Sheaf.stalkPullbackIso_hom_comp_eqToHom_assoc _ _ ?_]
  rw [Sheaf.stalkPullbackIso_hom_comp_eqToHom_assoc _ _ ?_]
  rw [Sheaf.stalkPullbackIso_hom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_hom_app_assoc]
  rw [Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc]
  -- the last factor of the right side, whose map agrees with the lemma's only by unfolding
  rw [stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_aux k (ofHom φ') (ofHom
      (ContinuousMap.subtypeVal (((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio
      hst)).comp (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
      (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))) ⁻¹' (σ.regStratumIio J
      t ↓∩ 𝒜.regLocusSlice h)))) (h := ofHom ((ContinuousMap.subtypeVal (((ContinuousMap.inclusion
      (regStratumIic_subset_regStratumIio hst)).comp (ContinuousMap.subtypeVal
      ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
      ℤ)).toNat).interior (σ.regStratumIic J s)))) ⁻¹' (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice
      h))).comp φ')) rfl ?_ _ x _ ?_ ?_]
  -- give the stalk isomorphisms of the right side the maps and sheaves of the left side
  conv_rhs => rw [Sheaf.stalkPullbackIso_hom_eq_of_eq (ofHom φ') (F' := ((Sheaf.pullback
      (ModuleCat.{u} k) (ofHom φC.toContinuousMap ≫ (ofHom (ContinuousMap.subtypeVal
      (⇑(ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
      (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹' (σ.regStratumIic J s
      ↓∩ 𝒜.regLocusSlice h)))))).obj ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
      ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
      (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))))).obj (orientationSheaf
      k (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank
      ℝ (E α) : ℤ) - 1).toNat))))) ?_ x]
  conv_rhs => rw [Sheaf.stalkPullbackIso_hom_eq_of_eq (ofHom (ContinuousMap.subtypeVal
      (⇑((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
      (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))) ⁻¹' (σ.regStratumIio J
      t ↓∩ 𝒜.regLocusSlice h)))) (F' := ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
      ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
      (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))))).obj (orientationSheaf
      k (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank
      ℝ (E α) : ℤ) - 1).toNat)))) ?_]
  conv_rhs => rw [Sheaf.stalkPullbackIso_hom_eq_of_map_eq (f := (ofHom (ContinuousMap.subtypeVal
      (⇑((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
      (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))) ⁻¹' (σ.regStratumIio J
      t ↓∩ 𝒜.regLocusSlice h))))) (f' := ofHom φC.toContinuousMap ≫ (ofHom
      (ContinuousMap.subtypeVal (⇑(ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
      (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))) ?_ ((Sheaf.pullback (ModuleCat.{u} k) (ofHom
      ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J,
      (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))))).obj (orientationSheaf
      k (σ.regStratumIio J t) (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank
      ℝ (E α) : ℤ) - 1).toNat)))]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  conv_rhs => rw [stalkPullbackIso_hom_comp_eqToHom_aux_assoc k _ _ _ ?_]
  simp only [eqToHom_trans_assoc]
  -- both sides are now the same chain between `eqToHom`s; the side goals hold by `rfl`
  congr 1
  all_goals rfl

open IsManifoldBoundaryPair IsNormalCoordinate in
/-- **The slice comparisons of the closed strata commute with the restriction maps.** For
`I ⊆ J` and `s < t` with `dim t = dim s + 1`, write `D = C_IJ ∩ Y_J^s`, `D' = C_IJ ∩ ∂Y_J^t`,
`ι : D → D'` for the inclusion (`regStratumSliceToRegStratumIioSlice`), and `ψ : D → Y_I^s`,
`ψ' : D' → ∂Y_I^t` for the footprint maps. Two morphisms of sheaves of `k`-modules on `D`, from
`Hom(k ⊗ o(E_(J∖I)), i^* r^* o_(∂Y_J^t))` to `ψ^* o_(Y_I^s)`, agree:

* the twist of the inverse image of the restriction map
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` of `Y_J^s` from `∂Y_J^t`,
  followed by the slice comparison `regStratumSliceNormalOrientationIso` of `D`;
* the inverse image along `ι` of the slice comparison `regStratumIioSliceNormalOrientationIso`
  of `D'`, followed by the inverse image along `ψ` of the restriction map of `Y_I^s` from
  `∂Y_I^t`, with the identifications of inverse images along equal composites
  (`TopCat.Sheaf.pullbackCompIsoOfEq`) and of the twist moved past `ι^*`
  (`TopCat.Sheaf.pullbackSheafComposeIso`) that make the composites typecheck.

There is no sign. -/
theorem sliceNormalOrientationIso_restrictMap {I J : Finset A} (h : I ⊆ J) {s t : S}
    (hst : s < t) (hdim : dim t = dim s + 1) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
          ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheafRestrictMap k
            (modelWithCornersHalfSpaceOrSelf.{u}
              (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
            (regStratumIic_subset_regStratumIio hst)
            (isOpen_regStratumIic_diff_regStratumIio hst hdim)
            (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega))) ≫
      (σ.regStratumSliceNormalOrientationIso k h s).hom =
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            ((Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)))).map
              (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf_def
                k).symm)) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).hom.app _ ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))
            (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))
            (by ext; rfl)).inv.app
            ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf k)) ≫
      (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))).inv.app
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))).obj
          ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf k)) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))).map
        (σ.regStratumIioSliceNormalOrientationIso k h t).hom ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
        (f := ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))
        (g := ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))
        (h := ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) ≫
          ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)))
        (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
          regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice])).hom.app
        ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).inv.app
        ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)))).map
            (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def
              k)) ≫
          (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheafRestrictMap k
            (modelWithCornersHalfSpaceOrSelf.{u}
              (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
            (regStratumIic_subset_regStratumIio hst)
            (isOpen_regStratumIic_diff_regStratumIio hst hdim)
            (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega)) := by
  -- each move of the twist past an inverse image needs this instance on another space; stated once
  -- for all spaces, it is not searched for again (it is a `Prop`, so the terms do not change)
  have : ∀ (Z : TopCat.{u}) (z : Z), Limits.PreservesColimitsOfShape (TopologicalSpace.OpenNhds z)ᵒᵖ
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))) :=
    fun _ _ ↦ inferInstance
  let := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  let := (σ.isNormalCoordinate_regStratumSlice h s).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
  -- read the common target `ψ^* o_(Y_I^s)` as the orientation sheaf of the slice `D`, and pass to
  -- its manifold interior `D°`, the part of `D` off `∂Y_J^s`
  rw [← Iso.cancel_iso_hom_right _ _ ((Sheaf.pullback (ModuleCat.{u} k)
      (ofHom (𝒜.regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).mapIso
      (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k)) ≪≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
      (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))),
    Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  refine orientationSheaf_hom_ext_of_pullback_map k _ _ (ofHom (ContinuousMap.subtypeVal
    ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
      (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))) (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) ?_
  -- on the left, the slice comparison of `D` ends with the inverse of the comparison along `ψ`
  rw [regStratumSliceNormalOrientationIso_hom]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc (Sheaf.pullback (ModuleCat.{u} k) _), eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  have hj : IsLocalHomeomorph (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))) := ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).isOpenEmbedding_subtypeVal_interior
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)).isLocalHomeomorph
  -- follow both sides by the comparison of orientation sheaves along `j : D° → D`
  rw [← cancel_mono (orientationSheafPullbackIsoOfIsLocalHomeomorph k
    𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)))
    (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
    (ContinuousMap.subtypeVal _) hj).hom]
  -- on the right, the comparison along `ψ ∘ j` factors through the interior of `Y_I^s`
  simp only [Functor.map_comp, Category.assoc]
  have hψ := 𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
    (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_comm k _ _
    𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)))
    𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)))
    (ContinuousMap.subtypeVal _) _
    (hψ.restrictModelWithCornersInterior
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      rfl)
    (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic I s))) hj hψ
    (hψ.isLocalHomeomorph_restrictModelWithCornersInterior
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      rfl)
    ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).isOpenEmbedding_subtypeVal_interior
        (σ.regStratumIic I s)).isLocalHomeomorph (fun _ ↦ rfl)]
  -- move the identification of inverse images along `ψ ∘ j = χ ∘ ψ°` before the restriction map
  have hnat := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (f := ofHom (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))
    (g := ofHom (𝒜.regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))
    (f' := ofHom (hψ.restrictModelWithCornersInterior
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      rfl))
    (g' := ofHom (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic I s))))
    (by ext; rfl)).hom.naturality
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat, reassoc_of% hnat, reassoc_of% hnat]
  -- on the interior of `Y_I^s`, the restriction map is the comparison along `Y_I^s° → ∂Y_I^t`
  have hres := congrArg (Sheaf.pullback (ModuleCat.{u} k) (ofHom
    (hψ.restrictModelWithCornersInterior
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      rfl))).map
    (pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
      k (modelWithCornersHalfSpaceOrSelf.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (σ.isManifoldBoundaryPair_regStratumIic I s) (regStratumIic_subset_regStratumIio hst)
      (isOpen_regStratumIic_diff_regStratumIio hst hdim)
      (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega))
  simp only [Functor.map_comp, Category.assoc] at hres
  rw [reassoc_of% hres]
  -- on the left, read the slice comparison of `D` on `D°` through the interior `Y_J^s°` of `Y_J^s`
  have hfJ : IsLocalHomeomorph (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) :=
    ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).isOpenEmbedding_subtypeVal_interior
        (σ.regStratumIic J s)).isLocalHomeomorph
  have hνJ := (σ.isNormalCoordinate_regStratumSlice h s).comp_of_finrank_eq
    (I₀ := 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ
      (Fin (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat)))) hfJ rfl
  let φJ : C((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h),
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) :=
    ⟨fun y ↦ ⟨⟨y.val.val, Set.ext_iff.1 (σ.isNormalCoordinate_regStratumSlice h s).interior_eq
      y.val |>.1 y.property⟩, y.val.property⟩, by fun_prop⟩
  have hφJ : IsLocalHomeomorph φJ :=
    IsLocalHomeomorph.of_comp (g := (ContinuousMap.subtypeVal _).restrictPreimage _) hj
      (hfJ.restrictPreimage _) φJ.continuous
  have hgφJ : ((ContinuousMap.subtypeVal _).restrictPreimage _).comp φJ =
      ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) := by
    ext; rfl
  rw [pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'
    (σ.isNormalCoordinate_regStratumSlice h s) k hfJ hνJ _ hφJ hj hgφJ rfl]
  -- move the restriction map of `Y_J^s` on the left past the twist and the identifications of
  -- inverse images, next to the comparison along `Y_J^s° → Y_J^s`
  conv_lhs => rw [← Functor.map_comp_assoc, ← Functor.map_comp,
    Sheaf.pullbackSheafComposeIso_hom_naturality_assoc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc,
    Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc, ← Functor.map_comp_assoc,
    pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph]
  -- on the right, unfold the slice comparison of `D'` and move the reading of `o_(∂Y_J^t)` in its
  -- charts past the twist and the identifications of inverse images, where it cancels
  rw [regStratumIioSliceNormalOrientationIso_hom]
  have hn := fun {F₁ F₂} (φ : F₁ ⟶ F₂) ↦ (Sheaf.pullback (ModuleCat.{u} k)
    (ofHom (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))).congr_map
    (Sheaf.pullbackSheafComposeIso_inv_naturality (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
      (f := ofHom (σ.regStratumSliceToRegStratumIioSlice h hst)) φ)
  simp only [Functor.map_comp, Category.assoc] at hn ⊢
  rw [reassoc_of% hn]
  have hn₂ := fun {Y₁ Z₁ : TopCat.{u}}
      {f₁ : TopCat.of (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁}
      {h₁ : TopCat.of (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) ⟶ Z₁}
      (e : f₁ ≫ g₁ = h₁) {F₁ F₂} (φ : F₁ ⟶ F₂) ↦
    ((sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))) ⋙
      Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
            (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))).congr_map
      (Sheaf.pullbackCompIsoOfEq_inv_naturality (A := ModuleCat.{u} k) e φ)
  have hn₃ := fun {Y₁ Z₁ : TopCat.{u}}
      {f₁ : TopCat.of (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁}
      {h₁ : TopCat.of (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) ⟶ Z₁}
      (e : f₁ ≫ g₁ = h₁) {F₁ F₂} (φ : F₁ ⟶ F₂) ↦
    ((sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))) ⋙
      Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
            (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))).congr_map
      (Sheaf.pullbackCompIsoOfEq_hom_naturality (A := ModuleCat.{u} k) e φ)
  simp only [Functor.comp_map, Functor.map_comp] at hn₂ hn₃
  rw [← reassoc_of% hn₂, ← reassoc_of% hn₃]
  conv_rhs => rw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  -- on the right, read `j^* ι^*` of the slice comparison of `D'` as its inverse image along `ι ∘ j`
  have hι := fun {F₁ F₂} (φ : F₁ ⟶ F₂) ↦ ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
    (f := ofHom (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))
    (g := ofHom (σ.regStratumSliceToRegStratumIioSlice h hst))
    (h := ofHom ((σ.regStratumSliceToRegStratumIioSlice h hst).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))) rfl).app F₂).eq_comp_inv.2
    (Sheaf.pullbackCompIsoOfEq_hom_naturality (A := ModuleCat.{u} k) _ φ)
  simp only [Iso.app_inv] at hι
  conv_rhs => rw [hι, hι, hι]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  -- move the twist past `j^*` and `ι^*` at once, as a twist moved past `(ι ∘ j)^*`
  rw [← cancel_epi ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
    (ofHom (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h))))).inv.app _), Iso.inv_hom_id_app_assoc]
  conv_rhs => rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc]
  -- on the right, read the slice comparison of `D'` on `D°` through `Y_J^s°`, charted on the model
  -- space of `∂Y_J^t` as in the reading of the restriction map of `Y_J^s` on the left
  let : ChartedSpace (ULift.{u} (EuclideanSpace ℝ
      (Fin (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)))
      ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)) :=
    (σ.isManifoldBoundaryPair_regStratumIic J s).interiorChartedSpace
      (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega)
  let : ChartedSpace (ULift.{u} (EuclideanSpace ℝ
      (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)))
      ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) _ (by
      rw [finrank_ulift, finrank_euclideanSpace_fin, finrank_ulift, finrank_euclideanSpace_fin]
      congr 1; omega :
      Module.finrank ℝ (ULift.{u} (EuclideanSpace ℝ
          (Fin (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat))) =
        Module.finrank ℝ (ULift.{u} (EuclideanSpace ℝ
          (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat))))
  have hf' : IsLocalHomeomorph
      ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s)))) :=
    (isOpenEmbedding_inclusion_comp_subtypeVal (σ.isManifoldBoundaryPair_regStratumIic J s)
      (regStratumIic_subset_regStratumIio hst)
      (isOpen_regStratumIic_diff_regStratumIio hst hdim)).isLocalHomeomorph
  have hν' := (σ.isNormalCoordinate_regStratumIioSlice h t).comp_of_finrank_eq
    (I₀ := 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ
      (Fin (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)))) hf' rfl
  let φ' : C((modelWithCornersHalfSpaceOrSelf.{u}
      (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h),
      ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
        (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
            (σ.regStratumIic J s)))) ⁻¹' (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)) :=
    ⟨fun y ↦ ⟨⟨y.val.val, Set.ext_iff.1 (σ.isNormalCoordinate_regStratumSlice h s).interior_eq
      y.val |>.1 y.property⟩, y.val.property⟩, by fun_prop⟩
  -- `φ'` is `φJ`, with the preimage of `D'` in `Y_J^s°` for that of `D`: the two sets agree by
  -- unfolding
  have hφ' : IsLocalHomeomorph φ' := hφJ
  have hg' : IsLocalHomeomorph ((σ.regStratumSliceToRegStratumIioSlice h hst).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
          (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))) :=
    (hf'.restrictPreimage _).comp hφ'
  let := (σ.isNormalCoordinate_regStratumIioSlice h t).chartedSpace
  have hs := (Iso.eq_comp_inv (orientationSheafPullbackIsoOfIsLocalHomeomorph k
    𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ
      (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)))
    (modelWithCornersHalfSpaceOrSelf.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat) _ hg')).2
    (pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'
      (σ.isNormalCoordinate_regStratumIioSlice h t) k hf' hν'
      𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ
        (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat))) hφ' hg'
      (by ext; rfl) rfl)
  conv_rhs => rw [hs]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  -- the identity of the preimage of `D'` in `Y_J^s°`, as a map to the preimage of `D`
  let φC : ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
        (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
          (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior
            (σ.regStratumIic J s)))) ⁻¹' (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) ≃ₜ
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :=
    Homeomorph.refl _
  -- compare the slice isomorphisms of `Y_J^s°` for its two charted structures: the preimages of
  -- `D` and of `D'` in `Y_J^s°` agree by unfolding, and so do the normal coordinates
  have hslice :=
    hνJ.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq k hν'
      (by
        rw [finrank_ulift, finrank_euclideanSpace_fin, finrank_ulift, finrank_euclideanSpace_fin]
        congr 1; omega)
      (by
        rw [finrank_ulift, finrank_euclideanSpace_fin, finrank_ulift, finrank_euclideanSpace_fin]
        congr 1; omega)
      (Homeomorph.refl _) φC (fun _ ↦ rfl) (ContinuousLinearEquiv.refl ℝ _) rfl
  -- on the left, split `φJ^*` as `φ'^* φC^*`, `φC` the identity of the preimage of `D'` in `Y°`,
  -- and rewrite `φC^*` of the slice isomorphism of `Y°` by `hslice`
  have hsplit := fun {F₁ F₂} (φ : F₁ ⟶ F₂) ↦ (Iso.inv_comp_eq ((Sheaf.pullbackCompIsoOfEq
    (ModuleCat.{u} k)
    (Z := TopCat.of ((ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic J s))) ⁻¹'
        (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))
    (f := ofHom φ') (g := ofHom φC.toContinuousMap) (h := ofHom φJ)
    (by ext; rfl)).app F₁)).2
    (Sheaf.pullbackCompIsoOfEq_hom_naturality (A := ModuleCat.{u} k) _ φ)
  simp only [Iso.app_inv] at hsplit
  rw [← hsplit]
  rw [show (ContinuousLinearEquiv.refl ℝ ((α : (J \ I : Finset A)) → E α)).toLinearEquiv =
    LinearEquiv.refl ℝ _ from rfl] at hslice
  rw [(Iso.eq_comp_inv _).2 hslice]
  -- the twist by the identity of `E_(J∖I)` is the identity
  have hbc : ((LinearEquiv.refl ℤ (orientationModule ((α : (J \ I : Finset A)) → E α))).baseChange
      ℤ k _ _).symm.toLinearMap = LinearMap.id := by
    ext x; simp
  simp only [LinearEquiv.orientationModuleEquiv_refl, hbc, ModuleCat.ofHom_id,
    MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp]
  -- on the left, merge the twist moved past `φJ` with the one moved past `φ'` and `φC`
  simp only [Functor.map_comp, Category.assoc]
  rw [Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc]
  -- the comparisons along `φJ` and along `φ'`, for the two charted structures of `D°` and of the
  -- preimage of `D'` in `Y_J^s°`
  let := hνJ.chartedSpace
  let := hν'.chartedSpace
  have hcmp :=
    pullback_map_orientationSheafPullbackIsoOfFinrankEq_inv_comp_pullbackIsoOfIsLocalHomeomorph k
      𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ
        (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)))
      𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ
        (Fin (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)))
      (modelWithCornersHalfSpaceOrSelf.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (by
        rw [finrank_ulift, finrank_euclideanSpace_fin, finrank_ulift, finrank_euclideanSpace_fin]
        congr 1; omega)
      (ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)
      φC φJ φ' hφJ hφ' (by ext; rfl)
  rw [hcmp]
  -- on the left, the comparison of the two charted structures of `Y_J^s°` is the identity, up to
  -- the equality of their orientation sheaves
  rw [orientationSheafPullbackIsoOfFinrankEq_refl_hom k _ _ _
    (ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)]
  -- on the left, move the equality of the two orientation sheaves of `Y_J^s°` forward, past the
  -- identifications of iterated pullbacks
  have hn₄ := fun {X₁ Y₁ Z₁ : TopCat.{u}} {f₁ : X₁ ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁} {h₁ : X₁ ⟶ Z₁}
      (e : f₁ ≫ g₁ = h₁) {F₁ F₂} (φ : F₁ ⟶ F₂) ↦
    (sheafCompose (Opens.grothendieckTopology X₁) (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).congr_map
      (Sheaf.pullbackCompIsoOfEq_inv_naturality (A := ModuleCat.{u} k) e φ)
  simp only [Functor.map_comp] at hn₄
  rw [reassoc_of% hn₄ (φ := eqToHom _),
    reassoc_of% hn₄ (φ := (Sheaf.pullback (ModuleCat.{u} k) _).map (eqToHom _))]
  rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))) (f := ofHom φ')
    ((Sheaf.pullback (ModuleCat.{u} k) _).map ((Sheaf.pullback (ModuleCat.{u} k) _).map (eqToHom _)))]
  -- on the left, the equality of the two orientation sheaves of `Y_J^s°` meets its inverse past
  -- the identifications of iterated pullbacks along `φC ≫ val` and `val' ≫ refl`, and cancels;
  -- the factors around it are left open (`?_`), as their sites differ from the lemma's only by
  -- unfolding, and are closed below once unification has fixed them
  rw [eqToHom_cancel_aux_assoc k _ _ _ _ _ _ _ _ _ ?_ ?_ _ _ ?_ ?_ ?_]
  on_goal 6 => exact rfl
  on_goal 2 => exact fun X ↦ X
  on_goal 2 => exact fun X ↦ (Sheaf.pullbackIdIso (ModuleCat.{u} k) _).hom.app X
  on_goal 2 => exact rfl
  on_goal 2 =>
    simp only [eqToHom_refl, Category.comp_id, ← Functor.map_comp]
    exact congrArg (fun z ↦ (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ')).map
      ((sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map z))
      (Functor.map_comp _ _ _)
  -- the `eqToHom` of the target of `eqToHom_cancel_aux` is that of a `rfl` proof
  simp only [eqToHom_refl, Category.id_comp]
  -- on the right, move the last equality of orientation sheaves, between the two charted
  -- structures of `Y_I^s°`, past the comparison along `ψ°`, where it becomes the equality of the
  -- two orientation sheaves of `D°`
  let : ChartedSpace (ULift.{u} (EuclideanSpace ℝ
      (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)))
      ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic I s)) :=
    (σ.isManifoldBoundaryPair_regStratumIic I s).interiorChartedSpace
      (by rw [finrank_ulift, finrank_euclideanSpace_fin]; congr 1; omega)
  rw [pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq k
    𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ
      (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)))
    𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)))
    𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ
      (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)))
    𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ (Fin (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)))
    (by rw [finrank_ulift, finrank_euclideanSpace_fin, finrank_ulift, finrank_euclideanSpace_fin]
        congr 1; omega)
    (ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)
    (ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)]
  -- on the right, the identifications of iterated pullbacks between the comparison along `ψ'` and
  -- the one along `Y_I^s° → ∂Y_I^t`, with the equalities of orientation sheaves inside, are the
  -- identification around the square `ψ' ∘ ι ∘ j = (Y_I^s° → ∂Y_I^t) ∘ ψ°`
  rw [TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_of_comm_of_eq_assoc _ _ _ _ _ (by
    rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp]; congr 1
    exact ContinuousMap.ext fun x ↦ DFunLike.congr_fun
      (σ.regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice h hst) x.val)]
  -- around that square, the comparisons along `ψ°` and `Y_I^s° → ∂Y_I^t` are those along `ι ∘ j`
  -- and `ψ'`, whose inverses precede them and cancel
  rw [← reassoc_of% (orientationSheafPullbackIsoOfIsLocalHomeomorph_comm k
    (modelWithCornersHalfSpaceOrSelf.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
    (modelWithCornersHalfSpaceOrSelf.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
    _ _ _ (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t))
    (hψ.restrictModelWithCornersInterior
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      rfl)
    ((ContinuousMap.inclusion (regStratumIic_subset_regStratumIio hst)).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{u}
        (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).interior (σ.regStratumIic I s))))
    hg' (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)) _ _ (fun x ↦ DFunLike.congr_fun
      (σ.regLocusSliceInterFootprint_comp_regStratumSliceToRegStratumIioSlice h hst) x.val))]
  rw [Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_assoc]
  -- move the twist past `φ'^*` on both sides and cancel the common factors
  rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc (ihom (ModuleCat.of k (k ⊗[ℤ]
      orientationModule ((α : (J \ I : Finset A)) → E α)))) (f := ofHom φ'),
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc (ihom (ModuleCat.of k (k ⊗[ℤ]
        orientationModule ((α : (J \ I : Finset A)) → E α)))) (f := ofHom φ'),
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc (ihom (ModuleCat.of k (k ⊗[ℤ]
        orientationModule ((α : (J \ I : Finset A)) → E α)))) (f := ofHom φ')]
  simp only [← Functor.map_comp_assoc (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ]
      orientationModule ((α : (J \ I : Finset A)) → E α)))))]
  congr 1
  congr 1
  simp only [ofHom_comp, NatTrans.naturality_assoc, Functor.comp_map, NatTrans.naturality]
  -- move the comparison along `φ'` past the identifications of iterated pullbacks and the
  -- identity pullback, and cancel it
  generalize (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, ULift.{u} (EuclideanSpace ℝ
      (Fin (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)))
      (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) -
      1).toNat) _ hf').hom = ψ
  rw [pullback_map_pullbackIdIso_aux k _ _ _ ?_ (ofHom (Homeomorph.refl _).toContinuousMap) ?_ rfl
      (fun X ↦ (Sheaf.pullbackIdIso (ModuleCat.{u} k) _).hom.app X) ψ ?_ _ _ _ ?_ ?_]
  on_goal 2 => exact ofHom (ContinuousMap.subtypeVal (((ContinuousMap.inclusion
      (regStratumIic_subset_regStratumIio hst)).comp (ContinuousMap.subtypeVal
      ((modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) :
      ℤ)).toNat).interior (σ.regStratumIic J s)))) ⁻¹' (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)))
  on_goal 2 => exact rfl
  on_goal 2 => exact (Sheaf.pullbackIdIso (ModuleCat.{u} k) _).hom.naturality ψ
  on_goal 2 => exact rfl
  on_goal 2 => exact rfl
  simp only [eqToHom_refl, Category.comp_id]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  exact sliceNormalOrientationIso_restrictMap_coherence_aux σ k h hst

end RestrictMap

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
