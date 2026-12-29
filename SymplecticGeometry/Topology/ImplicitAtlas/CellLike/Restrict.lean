/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart

/-!
# The restricted atlas on a closed stratum

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and `s` a stratum. Tau Ceti's
`σ.restrictAtlas s` is the implicit atlas on the closed stratum `(X^≤s, X^<s)`, with thickenings
the closed strata `X_I^≤s`, and `σ.restrictCellLikeStratification s` is its cell-like
stratification by `Iic s`. Its regular locus at `I` is the preimage of `𝒜.regLocus I`
(`regLocus_restrictAtlas`). This file identifies its spaces and orientation sheaves with those of
`σ`:

* `restrictRegLocusHomeomorph I s`: the regular locus of `σ.restrictAtlas s` at `I` is
  homeomorphic to the closed stratum `Y_I^s = σ.regStratumIic I s` of the regular locus of `σ`;
  both are the points of `X_I^reg` of stratum at most `s`, seen in two subspaces of `X_I`.
* `restrictRegStratumIicHomeomorph I s t`: for `t ≤ s`, the closed stratum of `t` of the
  restricted stratification is homeomorphic to `Y_I^t`. It is compatible with the first
  homeomorphism (`inclusion_restrictRegStratumIicHomeomorph`) and with the inclusions of closed
  strata (`inclusion_restrictRegStratumIicHomeomorph_inclusion`).
* `restrictRegLocusOrientationSheafIso k I s`: the pushforward along `restrictRegLocusHomeomorph`
  of the orientation sheaf of the regular locus of `σ.restrictAtlas s`, for its charts
  `regLocusChartedSpace`, is the orientation sheaf of the manifold with boundary `Y_I^s`
  (`isManifoldBoundaryPair_regStratumIic`).
* `restrictRegStratumIicOrientationSheafIso k I s t`: the pushforward along
  `restrictRegStratumIicHomeomorph` of the orientation sheaf of the closed stratum of `t` of the
  restricted stratification is the orientation sheaf of `Y_I^t`.

The orientation sheaves of the manifolds with boundary are read through
`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`. The closed strata of `t` of the two
stratifications are charted on the same model, of dimension `dim t + m_I` where
`m_I = ∑ α ∈ I, dim E_α`, so the second isomorphism is the transport
`SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph`. Only the first one crosses models:
the regular locus of `σ.restrictAtlas s` is charted on a model of dimension `regLocusDim`, whose
body is not visible here, and `Y_I^s` on one of dimension `dim s + m_I`; these are equal by
`regLocusDim_def`, and the isomorphism is
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`, which needs nothing of
the interiors. Each isomorphism comes with its definition lemma and with its stalk isomorphisms,
`restrictRegLocusOrientationSheafStalkIso` and `restrictRegStratumIicOrientationSheafStalkIso`,
which are `TopCat.Presheaf.stalkIsoOfPushforwardIso` for it, with their germ lemmas
`germ_restrictRegLocusOrientationSheafStalkIso_hom` and
`germ_restrictRegStratumIicOrientationSheafStalkIso_hom`. The lemmas
`restrictRegLocusOrientationSheafStalkIso_hom` and
`restrictRegStratumIicOrientationSheafStalkIso_hom` write them through the stalk isomorphisms of
the transports,
`SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph` and
`SymplecticGeometry.orientationSheafStalkIsoOfHomeomorph`, so that their API applies.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology SymplecticGeometry

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

section Homeomorph

variable (I : Finset A) (s : S)

/-- **The regular locus of the restricted atlas.** The regular locus at `I` of the restricted
atlas `σ.restrictAtlas s` on the closed stratum of `s` is homeomorphic to the closed stratum
`Y_I^s` of the regular locus of `σ`: both consist of the points of `𝒜.regLocus I` whose stratum
is at most `s` (`regLocus_restrictAtlas`), and the homeomorphism is the identity on them. -/
def restrictRegLocusHomeomorph : (σ.restrictAtlas s).regLocus I ≃ₜ σ.regStratumIic I s where
  toFun x := ⟨⟨x.val.val, (Set.ext_iff.1 (regLocus_restrictAtlas (σ := σ) (s := s) I) _).1
    x.property⟩, mem_regStratumIic_iff.2 x.val.property⟩
  invFun y := ⟨⟨y.val.val, mem_regStratumIic_iff.1 y.property⟩,
    (Set.ext_iff.1 (regLocus_restrictAtlas (σ := σ) (s := s) I) _).2 y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- The homeomorphism `restrictRegLocusHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_restrictRegLocusHomeomorph_apply (x : (σ.restrictAtlas s).regLocus I) :
    ((σ.restrictRegLocusHomeomorph I s x : 𝒜.regLocus I) : T I) = x :=
  (rfl)

/-- The inverse of `restrictRegLocusHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_restrictRegLocusHomeomorph_symm_apply (y : σ.regStratumIic I s) :
    (((σ.restrictRegLocusHomeomorph I s).symm y : σ.stratum I ⁻¹' Iic s) : T I) = y :=
  (rfl)

variable {σ I s} in
/-- A point of the regular locus of the restricted atlas lies in the closed stratum of `t ≤ s`
of the restricted stratification if and only if its image under `restrictRegLocusHomeomorph`
lies in the closed stratum `Y_I^t` of `σ`. -/
theorem mem_regStratumIic_restrictCellLikeStratification_iff {t : Iic s}
    {x : (σ.restrictAtlas s).regLocus I} :
    x ∈ (σ.restrictCellLikeStratification s).regStratumIic I t ↔
      (σ.restrictRegLocusHomeomorph I s x : 𝒜.regLocus I) ∈ σ.regStratumIic I t := by
  simp [← Subtype.coe_le_coe]

/-- **The closed strata of the restricted stratification.** For `t ≤ s`, the closed stratum of
`t` of the regular locus at `I` of the restricted stratification `σ.restrictCellLikeStratification
s` is homeomorphic to the closed stratum `Y_I^t` of the regular locus of `σ`: both consist of the
points of `𝒜.regLocus I` whose stratum is at most `t`, and the homeomorphism is the identity on
them. -/
def restrictRegStratumIicHomeomorph (t : Iic s) :
    (σ.restrictCellLikeStratification s).regStratumIic I t ≃ₜ σ.regStratumIic I t where
  toFun y := ⟨σ.restrictRegLocusHomeomorph I s y.val,
    mem_regStratumIic_restrictCellLikeStratification_iff.1 y.property⟩
  invFun z := ⟨(σ.restrictRegLocusHomeomorph I s).symm
    ⟨z.val, regStratumIic_subset_regStratumIic t.property z.property⟩,
    mem_regStratumIic_restrictCellLikeStratification_iff.2 (by simp)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((σ.restrictRegLocusHomeomorph I s).continuous.comp continuous_subtypeVal |>.subtypeVal
      |>.subtype_mk _)
  continuous_invFun :=
    ((σ.restrictRegLocusHomeomorph I s).symm.continuous.comp
      (continuous_inclusion (regStratumIic_subset_regStratumIic t.property))).subtype_mk _

/-- The homeomorphism `restrictRegStratumIicHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_restrictRegStratumIicHomeomorph_apply (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    ((σ.restrictRegStratumIicHomeomorph I s t y : 𝒜.regLocus I) : T I) =
      ((y : (σ.restrictAtlas s).regLocus I) : σ.stratum I ⁻¹' Iic s) :=
  (rfl)

/-- The inverse of `restrictRegStratumIicHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_coe_restrictRegStratumIicHomeomorph_symm_apply (t : Iic s)
    (z : σ.regStratumIic I t) :
    ((((σ.restrictRegStratumIicHomeomorph I s t).symm z : (σ.restrictAtlas s).regLocus I) :
        σ.stratum I ⁻¹' Iic s) : T I) = z :=
  (rfl)

/-- `restrictRegStratumIicHomeomorph` is compatible with `restrictRegLocusHomeomorph`: followed
by the inclusion `Y_I^t ⊆ Y_I^s`, it is the restriction of `restrictRegLocusHomeomorph` to the
closed stratum of `t` of the restricted stratification. -/
theorem inclusion_restrictRegStratumIicHomeomorph (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    inclusion (regStratumIic_subset_regStratumIic t.property)
        (σ.restrictRegStratumIicHomeomorph I s t y) =
      σ.restrictRegLocusHomeomorph I s y :=
  (rfl)

/-- `restrictRegStratumIicHomeomorph` is compatible with the inclusions of closed strata: for
`t ≤ t'` in `Iic s`, it commutes with the inclusions of the closed strata of `t` in those of
`t'`, for the restricted stratification and for `σ`. -/
theorem inclusion_restrictRegStratumIicHomeomorph_inclusion {t t' : Iic s} (htt' : t ≤ t')
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := I) (Subtype.coe_le_coe.2 htt'))
        (σ.restrictRegStratumIicHomeomorph I s t y) =
      σ.restrictRegStratumIicHomeomorph I s t'
        (inclusion (regStratumIic_subset_regStratumIic htt') y) :=
  (rfl)

end Homeomorph

section OrientationSheaf

variable (k : Type u) [Ring k] (I : Finset A) (s : S)

/-- **The orientation sheaf of the regular locus of the restricted atlas.** The pushforward along
`restrictRegLocusHomeomorph I s` of the orientation sheaf of the regular locus at `I` of
`σ.restrictAtlas s`, for its charts `regLocusChartedSpace`, is isomorphic to the orientation
sheaf of the manifold with boundary `Y_I^s` (`isManifoldBoundaryPair_regStratumIic`). It is the
transport `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along the homeomorphism, read
in the orientation sheaf of `Y_I^s` through `IsManifoldBoundaryPair.orientationSheaf_def`. -/
def restrictRegLocusOrientationSheafIso :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of ((σ.restrictAtlas s).regLocus I))
          (Y := TopCat.of (σ.regStratumIic I s)) (σ.restrictRegLocusHomeomorph I s)).hom).obj
        (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  letI := (σ.restrictAtlas s).regLocusChartedSpace I
  letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k
      (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat)
      (by rw [regLocusDim_def]) (σ.restrictRegLocusHomeomorph I s) ≪≫
    eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k).symm

theorem restrictRegLocusOrientationSheafIso_def :
    σ.restrictRegLocusOrientationSheafIso k I s =
      letI := (σ.restrictAtlas s).regLocusChartedSpace I
      letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
      orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k
          (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat)
          (by rw [regLocusDim_def]) (σ.restrictRegLocusHomeomorph I s) ≪≫
        eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k).symm :=
  (rfl)

/-- The stalk isomorphism of `restrictRegLocusOrientationSheafIso` at a point `x` of the regular
locus of `σ.restrictAtlas s`: from the stalk at `x` of its orientation sheaf to the stalk at the
image of `x` of the orientation sheaf of `Y_I^s`. It is
`TopCat.Presheaf.stalkIsoOfPushforwardIso` for `restrictRegLocusOrientationSheafIso`. -/
def restrictRegLocusOrientationSheafStalkIso (x : (σ.restrictAtlas s).regLocus I) :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
        (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))).presheaf.stalk x ≅
      ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k).presheaf.stalk
        (σ.restrictRegLocusHomeomorph I s x) :=
  TopCat.Presheaf.stalkIsoOfPushforwardIso (σ.restrictRegLocusHomeomorph I s).isInducing
    ((TopCat.Sheaf.forget _ _).mapIso (σ.restrictRegLocusOrientationSheafIso k I s)) x

theorem restrictRegLocusOrientationSheafStalkIso_def (x : (σ.restrictAtlas s).regLocus I) :
    σ.restrictRegLocusOrientationSheafStalkIso k I s x =
      TopCat.Presheaf.stalkIsoOfPushforwardIso (σ.restrictRegLocusHomeomorph I s).isInducing
        ((TopCat.Sheaf.forget _ _).mapIso (σ.restrictRegLocusOrientationSheafIso k I s)) x :=
  (rfl)

/-- `restrictRegLocusOrientationSheafStalkIso` is the stalk isomorphism
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph` of the transport along
`restrictRegLocusHomeomorph I s`, followed by the identification of the stalks of the orientation
sheaf of `Y_I^s` that `IsManifoldBoundaryPair.orientationSheaf_def` gives. -/
theorem restrictRegLocusOrientationSheafStalkIso_hom (x : (σ.restrictAtlas s).regLocus I) :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
    (σ.restrictRegLocusOrientationSheafStalkIso k I s x).hom =
      (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k
          (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat)
          (by rw [regLocusDim_def]) (σ.restrictRegLocusHomeomorph I s) x).hom ≫
        eqToHom (congrArg
          (fun G : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (σ.regStratumIic I s)) ↦
          G.presheaf.stalk (σ.restrictRegLocusHomeomorph I s x))
          ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k).symm) := by
  rw [restrictRegLocusOrientationSheafStalkIso_def, restrictRegLocusOrientationSheafIso_def,
    orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def]
  -- `exact`: the stalk isomorphisms take `IsInducing` of `(TopCat.isoOfHomeo h).hom`, which is
  -- that of `h` only by unfolding, so `rw` does not find the pattern
  exact TopCat.Sheaf.stalkIsoOfPushforwardIso_mapIso_trans_eqToIso_hom
    (f := (TopCat.isoOfHomeo (X := TopCat.of ((σ.restrictAtlas s).regLocus I))
      (Y := TopCat.of (σ.regStratumIic I s)) (σ.restrictRegLocusHomeomorph I s)).hom)
    (σ.restrictRegLocusHomeomorph I s).isInducing _ _ x

/-- `restrictRegLocusOrientationSheafStalkIso` sends the germ at `x` of a section over the
preimage of an open set `V` of `Y_I^s` to the germ at the image of `x` of its image over `V`
under `restrictRegLocusOrientationSheafIso`. -/
@[reassoc]
theorem germ_restrictRegLocusOrientationSheafStalkIso_hom
    (V : TopologicalSpace.Opens (σ.regStratumIic I s)) (x : (σ.restrictAtlas s).regLocus I)
    (hx : σ.restrictRegLocusHomeomorph I s x ∈ V) :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))).presheaf.germ
          ((TopologicalSpace.Opens.map (TopCat.isoOfHomeo
            (X := TopCat.of ((σ.restrictAtlas s).regLocus I))
            (Y := TopCat.of (σ.regStratumIic I s)) (σ.restrictRegLocusHomeomorph I s)).hom).obj
            V) x hx ≫
        (σ.restrictRegLocusOrientationSheafStalkIso k I s x).hom =
      (σ.restrictRegLocusOrientationSheafIso k I s).hom.hom.app (Opposite.op V) ≫
        ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k).presheaf.germ V
          (σ.restrictRegLocusHomeomorph I s x) hx := by
  rw [restrictRegLocusOrientationSheafStalkIso_def]
  -- `exact`: the component of `(TopCat.Sheaf.forget _ _).mapIso` is that of the sheaf morphism
  -- only by unfolding
  exact TopCat.Presheaf.germ_stalkIsoOfPushforwardIso_hom
    (f := (TopCat.isoOfHomeo (X := TopCat.of ((σ.restrictAtlas s).regLocus I))
      (Y := TopCat.of (σ.regStratumIic I s)) (σ.restrictRegLocusHomeomorph I s)).hom) _ _ V x hx

variable (t : Iic s)

/-- **The orientation sheaves of the closed strata of the restricted stratification.** For
`t ≤ s`, the pushforward along `restrictRegStratumIicHomeomorph I s t` of the orientation sheaf
of the closed stratum of `t` of the restricted stratification is isomorphic to the orientation
sheaf of the closed stratum `Y_I^t` of `σ`. Both are charted on the same model, so it is the
transport `orientationSheafPushforwardIsoOfHomeomorph` along the homeomorphism, with both
orientation sheaves read through `IsManifoldBoundaryPair.orientationSheaf_def`. -/
def restrictRegStratumIicOrientationSheafIso :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo
          (X := TopCat.of ((σ.restrictCellLikeStratification s).regStratumIic I t))
          (Y := TopCat.of (σ.regStratumIic I t)) (σ.restrictRegStratumIicHomeomorph I s t)).hom).obj
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf k) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k :=
  letI := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
    t).chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  (TopCat.Sheaf.pushforward _ _).mapIso
      (eqToIso (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
        t).orientationSheaf_def k)) ≪≫
    orientationSheafPushforwardIsoOfHomeomorph k
      (modelWithCornersHalfSpaceOrSelf (dim t + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf (dim t + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat)
      (σ.restrictRegStratumIicHomeomorph I s t) ≪≫
    eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_def k).symm

theorem restrictRegStratumIicOrientationSheafIso_def :
    σ.restrictRegStratumIicOrientationSheafIso k I s t =
      letI := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
        t).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
      (TopCat.Sheaf.pushforward _ _).mapIso
          (eqToIso (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
            t).orientationSheaf_def k)) ≪≫
        orientationSheafPushforwardIsoOfHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (dim t + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat)
          (modelWithCornersHalfSpaceOrSelf (dim t + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat)
          (σ.restrictRegStratumIicHomeomorph I s t) ≪≫
        eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_def k).symm :=
  (rfl)

/-- The stalk isomorphism of `restrictRegStratumIicOrientationSheafIso` at a point `y` of the
closed stratum of `t` of the restricted stratification: from the stalk at `y` of its orientation
sheaf to the stalk at the image of `y` of the orientation sheaf of `Y_I^t`. It is
`TopCat.Presheaf.stalkIsoOfPushforwardIso` for `restrictRegStratumIicOrientationSheafIso`. -/
def restrictRegStratumIicOrientationSheafStalkIso
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
        t).orientationSheaf k).presheaf.stalk y ≅
      ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k).presheaf.stalk
        (σ.restrictRegStratumIicHomeomorph I s t y) :=
  TopCat.Presheaf.stalkIsoOfPushforwardIso (σ.restrictRegStratumIicHomeomorph I s t).isInducing
    ((TopCat.Sheaf.forget _ _).mapIso (σ.restrictRegStratumIicOrientationSheafIso k I s t)) y

theorem restrictRegStratumIicOrientationSheafStalkIso_def
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    σ.restrictRegStratumIicOrientationSheafStalkIso k I s t y =
      TopCat.Presheaf.stalkIsoOfPushforwardIso
        (σ.restrictRegStratumIicHomeomorph I s t).isInducing
        ((TopCat.Sheaf.forget _ _).mapIso (σ.restrictRegStratumIicOrientationSheafIso k I s t)) y :=
  (rfl)

/-- `restrictRegStratumIicOrientationSheafStalkIso` is the stalk isomorphism
`orientationSheafStalkIsoOfHomeomorph` of the transport along
`restrictRegStratumIicHomeomorph I s t`, between the identifications of the stalks of the two
orientation sheaves that `IsManifoldBoundaryPair.orientationSheaf_def` gives. -/
theorem restrictRegStratumIicOrientationSheafStalkIso_hom
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    letI := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
      t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    (σ.restrictRegStratumIicOrientationSheafStalkIso k I s t y).hom =
      eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{u} k)
          (TopCat.of ((σ.restrictCellLikeStratification s).regStratumIic I t)) ↦
            G.presheaf.stalk y)
          (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
            t).orientationSheaf_def k)) ≫
        (orientationSheafStalkIsoOfHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (dim t + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat)
          (modelWithCornersHalfSpaceOrSelf (dim t + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat)
          (σ.restrictRegStratumIicHomeomorph I s t) y).hom ≫
        eqToHom (congrArg
          (fun G : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (σ.regStratumIic I t)) ↦
          G.presheaf.stalk (σ.restrictRegStratumIicHomeomorph I s t y))
          ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_def k).symm) := by
  rw [restrictRegStratumIicOrientationSheafStalkIso_def,
    restrictRegStratumIicOrientationSheafIso_def, orientationSheafStalkIsoOfHomeomorph_def]
  let f := (TopCat.isoOfHomeo
    (X := TopCat.of ((σ.restrictCellLikeStratification s).regStratumIic I t))
    (Y := TopCat.of (σ.regStratumIic I t)) (σ.restrictRegStratumIicHomeomorph I s t)).hom
  -- `exact`: the stalk isomorphisms take `IsInducing` of `(TopCat.isoOfHomeo h).hom`, which is
  -- that of `h` only by unfolding, so `rw` does not find the pattern
  exact (TopCat.Sheaf.stalkIsoOfPushforwardIso_mapIso_eqToIso_trans_hom (f := f)
    (σ.restrictRegStratumIicHomeomorph I s t).isInducing _ _ y).trans
      (congrArg (_ ≫ ·) (TopCat.Sheaf.stalkIsoOfPushforwardIso_mapIso_trans_eqToIso_hom (f := f)
        (σ.restrictRegStratumIicHomeomorph I s t).isInducing _ _ y))

/-- `restrictRegStratumIicOrientationSheafStalkIso` sends the germ at `y` of a section over the
preimage of an open set `V` of `Y_I^t` to the germ at the image of `y` of its image over `V`
under `restrictRegStratumIicOrientationSheafIso`. -/
@[reassoc]
theorem germ_restrictRegStratumIicOrientationSheafStalkIso_hom
    (V : TopologicalSpace.Opens (σ.regStratumIic I t))
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t)
    (hy : σ.restrictRegStratumIicHomeomorph I s t y ∈ V) :
    (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf k).presheaf.germ
          ((TopologicalSpace.Opens.map (TopCat.isoOfHomeo
            (X := TopCat.of ((σ.restrictCellLikeStratification s).regStratumIic I t))
            (Y := TopCat.of (σ.regStratumIic I t))
            (σ.restrictRegStratumIicHomeomorph I s t)).hom).obj V) y hy ≫
        (σ.restrictRegStratumIicOrientationSheafStalkIso k I s t y).hom =
      (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom.hom.app (Opposite.op V) ≫
        ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k).presheaf.germ V
          (σ.restrictRegStratumIicHomeomorph I s t y) hy := by
  rw [restrictRegStratumIicOrientationSheafStalkIso_def]
  -- `exact`: the component of `(TopCat.Sheaf.forget _ _).mapIso` is that of the sheaf morphism
  -- only by unfolding
  exact TopCat.Presheaf.germ_stalkIsoOfPushforwardIso_hom
    (f := (TopCat.isoOfHomeo (X := TopCat.of ((σ.restrictCellLikeStratification s).regStratumIic I
      t)) (Y := TopCat.of (σ.regStratumIic I t)) (σ.restrictRegStratumIicHomeomorph I s t)).hom)
    _ _ V y hy

end OrientationSheaf

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
