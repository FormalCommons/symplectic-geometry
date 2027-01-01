/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Sign
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapHomeomorph
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.IsoUnit

/-!
# The model condition at a top stratum under relabelling

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` of virtual dimension
`d` indexed by `A`, `o` orientation data of `σ` over `k`, `f : A' ↪ A` an embedding whose
footprints cover `X`, and `o.relabel f hf` the orientation data of `σ.relabel f hf`
(`CellLike/Orientation/Relabel/Basic.lean`). For a stratum `t` with `dim t = d`, the model
condition asks that `normalIso I t` be the identification of `k ⊗ o_t` with `k` by a generator `b`
of `o_t` (`Orientation.topLineIsoUnit`), followed by `regStratumIicOrientationIso`. This file shows
that this condition passes from `o` to `o.relabel f hf`:

* `Orientation.topLineIsoUnit_relabel`: the identification `topLineIsoUnit b` of the relabelled
  data is that of `o`, since the lines are those of `o`.
* `regStratumIicOrientationIso_relabel_hom`: for `I ⊆ A'` finite, `regStratumIicOrientationIso` of
  `σ.relabel f hf` at `I` is that of `σ` at `f I`, pulled back along
  `φ = relabelRegStratumIicHomeomorph f hf I t`, conjugated by the comparison
  `regLocusRelabelOrientationIso` of the orientation sheaves of the regular loci and the comparison
  `relabelRegStratumIicOrientationSheafIso` of those of the closed strata. This is the naturality
  `TauCeti.IsManifoldBoundaryPair.pullbackOrientationSheafIso_hom_naturality` of
  `pullbackOrientationSheafIso` for the square
  `ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel`.
* `Orientation.relabel_normalIso_eq_of_normalIso_map_eq`: if `o.normalIso (I.map f) t` is the model
  isomorphism for `b`, then so is `(o.relabel f hf).normalIso I t`; and
  `Orientation.exists_relabel_normalIso_eq` gives the form with a generator for every `I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §5.2 (subatlases)
  and §6.1 (the top strata of Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set TopCat SymplecticGeometry TensorProduct

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  (k : Type u) [CommRing k] {A' : Type u} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- **The orientation sheaf of a closed stratum of full dimension, under relabelling.** For a
stratum `t` with `dim t = d` and a finite `I ⊆ A'`, `regStratumIicOrientationIso` of
`σ.relabel f hf` at `I` is, after the inverse of the comparison `regLocusRelabelOrientationIso` of
the orientation sheaves of the regular loci restricted to the closed stratum, and the
identification of the pullbacks around the square
`ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel`, the pullback along
`relabelRegStratumIicHomeomorph f hf I t` of `regStratumIicOrientationIso` of `σ` at `f I`,
followed by the comparison `relabelRegStratumIicOrientationSheafIso` of the orientation sheaves of
the closed strata. -/
theorem regStratumIicOrientationIso_relabel_hom (I : Finset A') {t : S} (hdim : dim t = d) :
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace (I.map f)
    ((σ.relabel f hf).regStratumIicOrientationIso I k hdim).hom =
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic I t)))).map
          (𝒜.regLocusRelabelOrientationIso f hf k I).inv ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I t)).hom.app
          (orientationSheaf k (𝒜.regLocus (I.map f))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))) ≫
        (Sheaf.pullback (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _)
              (σ.relabelRegStratumIicHomeomorph f hf I t)).hom).map
            (σ.regStratumIicOrientationIso (I.map f) k hdim).hom ≫
        (σ.relabelRegStratumIicOrientationSheafIso k f hf I t).hom := by
  let := (𝒜.relabel f hf).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace (I.map f)
  have w := σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I t
  have hw (F) : (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) w.symm).hom.app F =
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) w).inv.app F := by
    rw [← Iso.app_hom, ← Sheaf.pullbackCompIsoOfComm_symm_app, Iso.app_hom, Iso.symm_hom]
  rw [regStratumIicOrientationIso_def, regStratumIicOrientationIso_def,
    relabelRegStratumIicOrientationSheafIso_def,
    IsManifoldBoundaryPair.pullbackOrientationSheafIso_hom_naturality k
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim (I.map f)))
      (modelWithCornersHalfSpaceOrSelf ((𝒜.relabel f hf).regLocusDim I)) _ _ _ _
      (by rw [Finset.sum_map]) (hΦφ := w), hw, regLocusRelabelOrientationIso_def,
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

namespace Orientation

variable {k} (o : σ.Orientation k)

/-- The identification `topLineIsoUnit` of the relabelled orientation data, for a generator `b`
of the line, is that of `o`. -/
@[simp]
theorem topLineIsoUnit_relabel {t : S} (b : Module.Basis Unit ℤ (o.line t)) :
    (o.relabel f hf).topLineIsoUnit b = o.topLineIsoUnit (k := k) b :=
  ((o.relabel f hf).topLineIsoUnit_def b).trans (o.topLineIsoUnit_def b).symm

/-- **The model condition at a stratum of full dimension, for `relabelNormalIso`.** Let `t` be a
stratum with `dim t = d`, `b` a generator of its line and `I ⊆ A'` finite. If
`o.normalIso (I.map f) t` is the evaluation at `1 ⊗ b ()` followed by
`regStratumIicOrientationIso` of `σ` at `f I`, then `o.relabelNormalIso f hf I t` is the
evaluation at `1 ⊗ b ()` followed by `regStratumIicOrientationIso` of `σ.relabel f hf` at `I`. -/
theorem relabelNormalIso_eq_of_normalIso_map_eq {t : S} (hdim : dim t = d)
    (b : Module.Basis Unit ℤ (o.line t)) (I : Finset A')
    (h : o.normalIso (I.map f) t =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).app _ ≪≫
        σ.regStratumIicOrientationIso (I.map f) k hdim) :
    o.relabelNormalIso f hf I t =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).app _ ≪≫
        (σ.relabel f hf).regStratumIicOrientationIso I k hdim := by
  let := (𝒜.relabel f hf).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace (I.map f)
  ext : 1
  rw [relabelNormalIso_hom, h, Iso.trans_hom, Iso.app_hom, Iso.trans_hom, Iso.app_hom,
    regStratumIicOrientationIso_relabel_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [Sheaf.pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom_app_assoc]
  -- The goal names the site of the closed stratum in two forms, through `TopCat.of` and without
  -- it, which agree only up to unfolding `TopCat.of`; `rw` does not see through that.
  erw [(Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).hom.naturality_assoc,
    (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).hom.naturality_assoc]
  simp only [Functor.id_map]

/-- **The model condition at a stratum of full dimension passes to the relabelled data.** Let `t`
be a stratum with `dim t = d`, `b` a generator of its line and `I ⊆ A'` finite. If
`o.normalIso (I.map f) t` is the evaluation at `1 ⊗ b ()` followed by
`regStratumIicOrientationIso` of `σ` at `f I`, then `(o.relabel f hf).normalIso I t` is the
evaluation at `1 ⊗ b ()` followed by `regStratumIicOrientationIso` of `σ.relabel f hf` at `I`. -/
theorem relabel_normalIso_eq_of_normalIso_map_eq {t : S} (hdim : dim t = d)
    (b : Module.Basis Unit ℤ (o.line t)) (I : Finset A')
    (h : o.normalIso (I.map f) t =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).app _ ≪≫
        σ.regStratumIicOrientationIso (I.map f) k hdim) :
    (o.relabel f hf).normalIso I t =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit ((o.relabel f hf).topLineIsoUnit b)).app _ ≪≫
        (σ.relabel f hf).regStratumIicOrientationIso I k hdim := by
  rw [topLineIsoUnit_relabel]
  -- The left side is stated with `(o.relabel f hf).line t`, which is `o.line t` only after
  -- unfolding `Orientation.relabel`, so a rewrite with `relabel_normalIso` gives an ill-typed
  -- motive; `Eq.trans` checks the two types up to that unfolding instead.
  exact (o.relabel_normalIso f hf I t).trans
    (o.relabelNormalIso_eq_of_normalIso_map_eq f hf hdim b I h)

/-- **The model condition at a stratum of full dimension, for every index set.** If some
generator `b` of the line of a stratum `t` with `dim t = d` makes `o.normalIso I t` the model
isomorphism for every finite `I ⊆ A`, then the same generator does so for the relabelled data
`o.relabel f hf` and every finite `I ⊆ A'`. -/
theorem exists_relabel_normalIso_eq {t : S} (hdim : dim t = d)
    (h : ∃ b : Module.Basis Unit ℤ (o.line t), ∀ I, o.normalIso I t =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).app _ ≪≫
        σ.regStratumIicOrientationIso I k hdim) :
    ∃ b : Module.Basis Unit ℤ ((o.relabel f hf).line t), ∀ I,
      (o.relabel f hf).normalIso I t =
        (Sheaf.sheafComposeIhomIsoOfIsoUnit ((o.relabel f hf).topLineIsoUnit (k := k) b)).app _ ≪≫
          (σ.relabel f hf).regStratumIicOrientationIso I k hdim :=
  h.imp fun b hb I ↦ o.relabel_normalIso_eq_of_normalIso_map_eq f hf hdim b I (hb (I.map f))

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
