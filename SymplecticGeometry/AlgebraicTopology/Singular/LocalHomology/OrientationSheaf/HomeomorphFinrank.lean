/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq
import SymplecticGeometry.Topology.Homeomorph.IsHomeomorph

/-!
# Transport of orientation sheaves between models on vector spaces of the same dimension

`SymplecticGeometry.orientationSheafPushforwardIsoOfIsHomeomorph` transports the orientation sheaf
along a homeomorphism `φ : M → N` when `M` and `N` are charted on models with the same vector
space `E`. This file allows two vector spaces `E₁` and `E₂` of the same finite dimension: for
`M` charted with `I₁` on `E₁` and `N` charted with `I₂` on `E₂`,
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEq` identifies the
pushforward along `φ` of `orientationSheaf k M I₁` with `orientationSheaf k N I₂`.

The construction gives `M` the charts of `N` pulled back along `φ`, Mathlib's
`Homeomorph.chartedSpace` for the inverse of `φ`. For them the manifold interior of `M` is
`φ ⁻¹' I₂.interior N` (`IsLocalHomeomorph.preimage_modelWithCorners_interior`), which is also
the interior of `M` for `I₁`, since `E₁` and `E₂` have the same dimension
(`Homeomorph.modelWithCornersInterior_eq_symm_chartedSpace`). So the
orientation sheaf of `M` for `I₁` is that for `I₂` and the pulled-back charts
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`), and for the latter the
transport with one vector space applies.

The construction is made for a homeomorphism `φ : M ≃ₜ N`, as
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`, from
`orientationSheafPushforwardIsoOfHomeomorph`, with its source written as the pushforward along
`(TopCat.isoOfHomeo φ).hom`, so that it composes on the nose with
`TopCat.Sheaf.pullbackInvIsoPushforwardHom`. For a continuous map with an `IsHomeomorph` proof,
`orientationSheafPushforwardIsoOfFinrankEq` is this construction for the homeomorphism that the
proof gives, and `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq` rewrites the first
form into the second.

At a point `x` of `M` the transport induces the stalk isomorphism
`SymplecticGeometry.orientationSheafStalkIsoOfFinrankEq`, with its germ lemma
`germ_orientationSheafStalkIsoOfFinrankEq_hom`. At a point of the interior of `M`,
read in local homology through `orientationSheafStalkIsoOfMemInterior` on both sides, it is the
change of degree from `dim E₁` to `dim E₂` followed by the map of local homology of `φ`
(`orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfMemInterior_hom`).
From this, for homeomorphisms `a` of `M` and `b` of `N` with `φ ∘ a = b ∘ φ`, the stalk
isomorphisms commute with those of `a` and `b` at points of the interior of `M`
(`orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom`).
For a homeomorphism `φ : M ≃ₜ N` the stalk isomorphisms of
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` are
`SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph`, with their germ lemma, their
comparison `orientationSheafStalkIsoOfFinrankEqOfHomeomorph_eq` with the first form, and the same
naturality for homeomorphisms `a : M ≃ₜ M` and `b : N ≃ₜ N`, the theorem
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfHomeomorph_hom`

When `M` carries charts on models `I₁` and `I₂` on `E₁` and `E₂` with the same manifold interior,
its two orientation sheaves are equal
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`). This identification
commutes with the transport along a homeomorphism `a : M → N`, where `N` too carries two such
charted structures: on stalks at interior points, read in local homology
(`SymplecticGeometry.eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq`), and
for the transports themselves, by `orientationSheaf_hom_ext`
(`pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom`), also in the
form for a homeomorphism `a : M ≃ₜ N`
(`pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`).

From this and the composition rule for one vector space,
`orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp`, the transport across models respects
composition: for `f : M → N` and `g : N → P`, with `P` charted on a third vector space `E₃` of the
same dimension, the transport along `g ∘ f` is the pushforward along `g` of the transport along
`f` followed by the transport along `g`
(`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEq_hom_comp`). For homeomorphisms
`φ : M ≃ₜ N` and `ψ : N ≃ₜ P` the source of the transport along `φ.trans ψ` is read as the
iterated pushforward through `TopCat.Sheaf.pushforwardCompIsoOfEq`
(`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans`). When `E₁` and `E₂` are the
same space `E`, the transport across models is the transport for one vector space, also when the
models of `M` and `N` differ
(`orientationSheafPushforwardIsoOfFinrankEq_eq_orientationSheafPushforwardIsoOfIsHomeomorph`,
and its form for homeomorphisms `φ : M ≃ₜ N`, which follows it in this file).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module TauCeti

universe w

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N]
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)

namespace SymplecticGeometry

section Transport

variable [ChartedSpace H₁ M] [ChartedSpace H₂ N]

/-- For a homeomorphism `φ : M ≃ₜ N`, with `M` charted on `E₁` and `N` on `E₂` of the same finite
dimension, the pushforward along `(TopCat.isoOfHomeo φ).hom` of the orientation sheaf of `M` is
isomorphic to the orientation sheaf of `N`: through the equality of the orientation sheaf of `M`
with that for the charts of `N` pulled back along `φ`, followed by
`orientationSheafPushforwardIsoOfHomeomorph` for those charts. With its source in this form it
composes on the nose with `TopCat.Sheaf.pullbackInvIsoPushforwardHom` for `TopCat.isoOfHomeo φ`. -/
def orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj
        (orientationSheaf k M I₁) ≅
      orientationSheaf k N I₂ :=
  letI : ChartedSpace H₂ M := φ.symm.chartedSpace
  (TopCat.Sheaf.pushforward _
      (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).mapIso
      (eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
        (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE))) ≪≫
    orientationSheafPushforwardIsoOfHomeomorph k I₂ I₂ φ

theorem orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_def
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) :
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ =
      letI : ChartedSpace H₂ M := φ.symm.chartedSpace
      (TopCat.Sheaf.pushforward _
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).mapIso
          (eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
            (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE))) ≪≫
        orientationSheafPushforwardIsoOfHomeomorph k I₂ I₂ φ :=
  (rfl)

/-- For a homeomorphism `φ : M → N`, with `M` charted on `E₁` and `N` on `E₂` of the same finite
dimension, the pushforward along `φ` of the orientation sheaf of `M` is isomorphic to the
orientation sheaf of `N`: this is `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` for
the homeomorphism `hφ.homeomorph φ`. -/
def orientationSheafPushforwardIsoOfFinrankEq (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φ)).obj (orientationSheaf k M I₁) ≅
      orientationSheaf k N I₂ :=
  orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE (hφ.homeomorph φ)

theorem orientationSheafPushforwardIsoOfFinrankEq_def
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE φ hφ =
      orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE (hφ.homeomorph φ) :=
  (rfl)

/-- `orientationSheafPushforwardIsoOfFinrankEq` is the identification of the orientation sheaf of
`M` for `I₁` with that for the charts of `N` pulled back along `φ`, pushed forward along `φ`,
followed by `orientationSheafPushforwardIsoOfIsHomeomorph` for those charts. -/
theorem orientationSheafPushforwardIsoOfFinrankEq_eq_trans
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE φ hφ =
      letI : ChartedSpace H₂ M := (hφ.homeomorph φ).symm.chartedSpace
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom φ)).mapIso
          (eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
            ((hφ.homeomorph φ).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE))) ≪≫
        orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂ φ hφ := by
  rw [orientationSheafPushforwardIsoOfFinrankEq_def,
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_def,
    orientationSheafPushforwardIsoOfHomeomorph_def]
  -- `rfl`: `(hφ.homeomorph φ).toContinuousMap` is `φ` up to the structure eta of `C(M, N)`
  rfl

/-- `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` is
`orientationSheafPushforwardIsoOfFinrankEq` for the underlying continuous map. -/
theorem orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) :
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ =
      orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE φ.toContinuousMap φ.isHomeomorph := by
  rw [orientationSheafPushforwardIsoOfFinrankEq_eq_trans k I₁ I₂ hE φ.toContinuousMap
      φ.isHomeomorph,
    φ.isHomeomorph_homeomorph, orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_def,
    orientationSheafPushforwardIsoOfHomeomorph_def]
  rfl

/-- For a homeomorphism `φ : M → N`, with `M` charted on `E₁` and `N` on `E₂` of the same finite
dimension, and a point `x` of `M`, the stalk at `x` of the orientation sheaf of `M` is isomorphic
to the stalk at `φ x` of the orientation sheaf of `N`: this is
`TopCat.Presheaf.stalkIsoOfPushforwardIso` for
`orientationSheafPushforwardIsoOfFinrankEq`. -/
def orientationSheafStalkIsoOfFinrankEq (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : C(M, N)) (hφ : IsHomeomorph φ) (x : M) :
    (orientationSheaf k M I₁).presheaf.stalk x ≅ (orientationSheaf k N I₂).presheaf.stalk (φ x) :=
  TopCat.Presheaf.stalkIsoOfPushforwardIso (f := TopCat.ofHom φ) hφ.isInducing
    ((TopCat.Sheaf.forget _ _).mapIso
      (orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE φ hφ)) x

theorem orientationSheafStalkIsoOfFinrankEq_def (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : C(M, N)) (hφ : IsHomeomorph φ) (x : M) :
    orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ x =
      TopCat.Presheaf.stalkIsoOfPushforwardIso (f := TopCat.ofHom φ) hφ.isInducing
        ((TopCat.Sheaf.forget _ _).mapIso
          (orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE φ hφ)) x :=
  (rfl)

/-- `orientationSheafStalkIsoOfFinrankEq` sends the germ at `x` of a section over
the preimage `φ⁻¹ V` of an open set `V` of `N` to the germ at `φ x` of its image over `V` under
`orientationSheafPushforwardIsoOfFinrankEq`. -/
@[reassoc]
theorem germ_orientationSheafStalkIsoOfFinrankEq_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) (V : Opens N) (x : M)
    (hx : φ x ∈ V) :
    (orientationSheaf k M I₁).presheaf.germ ((Opens.map (TopCat.ofHom φ)).obj V) x hx ≫
        (orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ x).hom =
      (orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE φ hφ).hom.hom.app
          (Opposite.op V) ≫
        (orientationSheaf k N I₂).presheaf.germ V (φ x) hx := by
  rw [orientationSheafStalkIsoOfFinrankEq_def]
  -- `exact`: the component of `(TopCat.Sheaf.forget _ _).mapIso` is that of the sheaf morphism
  -- only by unfolding
  exact TopCat.Presheaf.germ_stalkIsoOfPushforwardIso_hom (f := TopCat.ofHom φ) _ _ V x hx

/-- For a homeomorphism `φ : M ≃ₜ N`, with `M` charted on `E₁` and `N` on `E₂` of the same finite
dimension, and a point `x` of `M`, the stalk at `x` of the orientation sheaf of `M` is isomorphic
to the stalk at `φ x` of the orientation sheaf of `N`: this is
`TopCat.Presheaf.stalkIsoOfPushforwardIso` for
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`. -/
def orientationSheafStalkIsoOfFinrankEqOfHomeomorph (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : M ≃ₜ N) (x : M) :
    (orientationSheaf k M I₁).presheaf.stalk x ≅ (orientationSheaf k N I₂).presheaf.stalk (φ x) :=
  TopCat.Presheaf.stalkIsoOfPushforwardIso φ.isInducing
    ((TopCat.Sheaf.forget _ _).mapIso
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ)) x

theorem orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : M ≃ₜ N) (x : M) :
    orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x =
      TopCat.Presheaf.stalkIsoOfPushforwardIso φ.isInducing
        ((TopCat.Sheaf.forget _ _).mapIso
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ)) x :=
  (rfl)

/-- `orientationSheafStalkIsoOfFinrankEqOfHomeomorph` is `orientationSheafStalkIsoOfFinrankEq` for
the underlying continuous map. -/
theorem orientationSheafStalkIsoOfFinrankEqOfHomeomorph_eq (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : M ≃ₜ N) (x : M) :
    orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x =
      orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ.toContinuousMap φ.isHomeomorph x := by
  rw [orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def]
  -- `exact`: the pushforward along `(TopCat.isoOfHomeo φ).hom` is that along
  -- `TopCat.ofHom φ.toContinuousMap` only by unfolding, so the statement is not type-correct for
  -- `rw` at reducible transparency
  exact congrArg (fun e : (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj
        (orientationSheaf k M I₁) ≅ orientationSheaf k N I₂ ↦
      TopCat.Presheaf.stalkIsoOfPushforwardIso φ.isInducing ((TopCat.Sheaf.forget _ _).mapIso e) x)
    (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq k I₁ I₂ hE φ)

/-- `orientationSheafStalkIsoOfFinrankEqOfHomeomorph` sends the germ at `x` of a section over the
preimage `φ⁻¹ V` of an open set `V` of `N` to the germ at `φ x` of its image over `V` under
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`. -/
@[reassoc]
theorem germ_orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) (V : Opens N) (x : M) (hx : φ x ∈ V) :
    (orientationSheaf k M I₁).presheaf.germ
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj V) x
          hx ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x).hom =
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).hom.hom.app
          (Opposite.op V) ≫
        (orientationSheaf k N I₂).presheaf.germ V (φ x) hx := by
  rw [orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def]
  -- `exact`: the component of `(TopCat.Sheaf.forget _ _).mapIso` is that of the sheaf morphism
  -- only by unfolding
  exact TopCat.Presheaf.germ_stalkIsoOfPushforwardIso_hom
    (f := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom) _ _ V x hx

/-- The stalk isomorphism `orientationSheafStalkIsoOfFinrankEq` is the
identification of the stalks of the two equal orientation sheaves of `M`, for `I₁` and for the
charts of `N` pulled back along `φ`, followed by `orientationSheafStalkIsoOfIsHomeomorph` for the
pulled-back charts. -/
private theorem orientationSheafStalkIsoOfFinrankEq_hom_eq
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) (x : M) :
    letI : ChartedSpace H₂ M := (hφ.homeomorph φ).symm.chartedSpace
    (orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ x).hom =
      eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦
          F.presheaf.stalk x) (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
            ((hφ.homeomorph φ).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE))) ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I₂ I₂ φ hφ x).hom := by
  rw [orientationSheafStalkIsoOfFinrankEq_def,
    orientationSheafPushforwardIsoOfFinrankEq_eq_trans,
    orientationSheafStalkIsoOfIsHomeomorph_def]
  exact TopCat.Sheaf.stalkIsoOfPushforwardIso_mapIso_eqToIso_trans_hom (f := TopCat.ofHom φ)
    hφ.isInducing _ _ x

/-- At a point `p` of the interior of `M` for `I₁`, and a point `q` of the interior of `N` for
`I₂` equal to `φ p`, the stalk isomorphism `orientationSheafStalkIsoOfFinrankEq` at
`p`, followed by the identification of the stalks at `φ p` and `q`, and read in
`H_{dim E₁}(M, M ∖ {p})` and `H_{dim E₂}(N, N ∖ {q})` through
`orientationSheafStalkIsoOfMemInterior`, is the change of degree from `dim E₁` to `dim E₂`
followed by the map of local homology that `φ` induces. -/
@[reassoc]
theorem
    orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) (p : I₁.interior M)
    (q : N) (hq : φ p = q) (hqI : q ∈ I₂.interior N) :
    (orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ p).hom ≫
        eqToHom (congrArg (orientationSheaf k N I₂).presheaf.stalk hq) ≫
        (orientationSheafStalkIsoOfMemInterior k N I₂ ⟨q, hqI⟩).hom =
      (orientationSheafStalkIsoOfMemInterior k M I₁ p).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({p.val} : Set M)) hE) ≫
        localHomologyMap (ModuleCat.of k k) φ (S := {p.val}) (T := {q})
          (fun _ hx ↦ hφ.injective ((Set.mem_singleton_iff.1 hx).trans hq.symm))
          (finrank ℝ E₂) := by
  let : ChartedSpace H₂ M := (hφ.homeomorph φ).symm.chartedSpace
  have hint := (hφ.homeomorph φ).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE
  have hp₂ : p.val ∈ I₂.interior M := hint ▸ p.property
  have h1 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₂ I₂ φ hφ ⟨p.val, hp₂⟩ q hq hqI
  have h2 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE hint
    p.val p.property hp₂
  rw [orientationSheafStalkIsoOfFinrankEq_hom_eq, Category.assoc]
  exact (whisker_eq _ h1).trans ((Category.assoc _ _ _).symm.trans
    ((eq_whisker h2 _).trans (Category.assoc _ _ _)))

/-- **Naturality of the stalk isomorphism.** For homeomorphisms `a : M → M` and `b : N → N` with
`φ ∘ a = b ∘ φ`, and a point `x` of the interior of `M` for `I₁`, the stalk isomorphism
`orientationSheafStalkIsoOfFinrankEq` of `φ` at `x` followed by the stalk isomorphism
`orientationSheafStalkIsoOfIsHomeomorph` of `b` at `φ x` is the stalk isomorphism of `a` at `x`
followed by that of `φ` at `a x` and the identification of the stalks at `φ (a x) = b (φ x)`. -/
@[reassoc]
theorem orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) (a : C(M, M))
    (ha : IsHomeomorph a) (b : C(N, N)) (hb : IsHomeomorph b) (h : ∀ y, φ (a y) = b (φ y))
    (x : M) (hx : x ∈ I₁.interior M) :
    (orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ x).hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I₂ I₂ b hb (φ x)).hom =
      (orientationSheafStalkIsoOfIsHomeomorph k I₁ I₁ a ha x).hom ≫
        (orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ (a x)).hom ≫
        eqToHom (congrArg (orientationSheaf k N I₂).presheaf.stalk (h x)) := by
  have hφx : φ x ∈ I₂.interior N :=
    (hφ.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₁ I₂ hE x).2 hx
  have hax : a x ∈ I₁.interior M :=
    (ha.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₁ I₁ rfl x).2 hx
  have hq : b (φ x) ∈ I₂.interior N :=
    (hb.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₂ I₂ rfl _).2 hφx
  have e1 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₂ I₂ b hb ⟨φ x, hφx⟩ (b (φ x)) rfl hq
  have e2 := orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    k I₁ I₂ hE φ hφ ⟨x, hx⟩ (φ x) rfl hφx
  have e3 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₁ I₁ a ha ⟨x, hx⟩ (a x) rfl hax
  have e4 := orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    k I₁ I₂ hE φ hφ ⟨a x, hax⟩ (b (φ x)) (h x) hq
  rw [eqToHom_refl, Category.id_comp] at e1 e2 e3
  -- the change of degree commutes with the map of local homology of `a`
  have e5 := eqToHom_naturality (fun n ↦ localHomologyMap (ModuleCat.of k k) a
    (S := {x}) (T := {a x}) (fun _ hy ↦ ha.injective (Set.mem_singleton_iff.1 hy)) n) hE
  -- the maps of local homology of `φ ∘ a` and of `b ∘ φ`
  have e6 : localHomologyMap (ModuleCat.of k k) a (S := {x}) (T := {a x})
        (fun _ hy ↦ ha.injective (Set.mem_singleton_iff.1 hy)) (finrank ℝ E₂) ≫
      localHomologyMap (ModuleCat.of k k) φ (S := {a x}) (T := {b (φ x)})
        (fun _ hy ↦ hφ.injective ((Set.mem_singleton_iff.1 hy).trans (h x).symm))
        (finrank ℝ E₂) =
      localHomologyMap (ModuleCat.of k k) φ (S := {x}) (T := {φ x})
          (fun _ hy ↦ hφ.injective (Set.mem_singleton_iff.1 hy)) (finrank ℝ E₂) ≫
        localHomologyMap (ModuleCat.of k k) b (S := {φ x}) (T := {b (φ x)})
          (fun _ hy ↦ hb.injective (Set.mem_singleton_iff.1 hy)) (finrank ℝ E₂) :=
    (localHomologyMap_comp _ _ _ _ _ _).trans
      ((localHomologyMap_congr _ (ContinuousMap.ext h) _ _).trans
        (localHomologyMap_comp _ _ _ _ _ _).symm)
  rw [← cancel_mono (orientationSheafStalkIsoOfMemInterior k N I₂ ⟨b (φ x), hq⟩).hom]
  simp only [Category.assoc]
  rw [e4, reassoc_of% e3, reassoc_of% e5, e6, e1, reassoc_of% e2]


/-- **Naturality of the stalk isomorphism**, for homeomorphisms: for `φ : M ≃ₜ N`, `a : M ≃ₜ M`
and `b : N ≃ₜ N` with `φ ∘ a = b ∘ φ`, and a point `x` of the interior of `M` for `I₁`, the stalk
isomorphism `orientationSheafStalkIsoOfFinrankEqOfHomeomorph` of `φ` at `x` followed by the stalk
isomorphism `orientationSheafStalkIsoOfHomeomorph` of `b` at `φ x` is the stalk isomorphism of `a`
at `x` followed by that of `φ` at `a x` and the identification of the stalks at
`φ (a x) = b (φ x)`. -/
@[reassoc]
theorem
orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) (a : M ≃ₜ M) (b : N ≃ₜ N)
    (h : ∀ y, φ (a y) = b (φ y)) (x : M) (hx : x ∈ I₁.interior M) :
    (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ x).hom ≫
        (orientationSheafStalkIsoOfHomeomorph k I₂ I₂ b (φ x)).hom =
      (orientationSheafStalkIsoOfHomeomorph k I₁ I₁ a x).hom ≫
        (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ (a x)).hom ≫
        eqToHom (congrArg (orientationSheaf k N I₂).presheaf.stalk (h x)) := by
  rw [orientationSheafStalkIsoOfFinrankEqOfHomeomorph_eq,
    orientationSheafStalkIsoOfFinrankEqOfHomeomorph_eq,
    orientationSheafStalkIsoOfHomeomorph_eq_orientationSheafStalkIsoOfIsHomeomorph,
    orientationSheafStalkIsoOfHomeomorph_eq_orientationSheafStalkIsoOfIsHomeomorph]
  exact orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom
    k I₁ I₂ hE _ _ _ _ _ _ h x hx

end Transport

section ChangeOfModels

variable {H₁' : Type*} [TopologicalSpace H₁'] (I₁' : ModelWithCorners ℝ E₁ H₁')
  {H₂' : Type*} [TopologicalSpace H₂'] (I₂' : ModelWithCorners ℝ E₂ H₂')
  [ChartedSpace H₁ M] [ChartedSpace H₂ M] [ChartedSpace H₁' N] [ChartedSpace H₂' N]

/-- **The stalk isomorphism of a homeomorphism commutes with a change of models.** Let `M` carry
charts on models `I₁` and `I₂` with the same interior, and `N` on models `I₁'` and `I₂'` with the
same interior, `I₁`, `I₁'` on `E₁` and `I₂`, `I₂'` on `E₂` of the same dimension. For a
homeomorphism `a : M → N` and a point `x` of the interior of `M`, the identification of the stalks
at `x` of the two orientation sheaves of `M`, followed by the stalk isomorphism of `a` for `I₂` and
`I₂'`, is the stalk isomorphism of `a` for `I₁` and `I₁'`, followed by the identification of the
stalks at `a x` of the two orientation sheaves of `N`. -/
theorem eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (hN : I₁'.interior N = I₂'.interior N) (a : C(M, N)) (ha : IsHomeomorph a) (x : M)
    (hx : x ∈ I₁.interior M) :
    eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦ F.presheaf.stalk x)
        (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)) ≫
      (orientationSheafStalkIsoOfIsHomeomorph k I₂ I₂' a ha x).hom =
    (orientationSheafStalkIsoOfIsHomeomorph k I₁ I₁' a ha x).hom ≫
      eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of N) ↦
        F.presheaf.stalk (a x))
        (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁' I₂' hE hN)) := by
  have hx₂ : x ∈ I₂.interior M := hM ▸ hx
  have hax₁ : a x ∈ I₁'.interior N :=
    (ha.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₁ I₁' rfl x).2 hx
  have hax₂ : a x ∈ I₂'.interior N := hN ▸ hax₁
  have e1 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₂ I₂' a ha ⟨x, hx₂⟩ (a x) rfl hax₂
  have e2 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₁ I₁' a ha ⟨x, hx⟩ (a x) rfl hax₁
  have e3 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE hM
    x hx hx₂
  have e4 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁' I₂' hE hN
    (a x) hax₁ hax₂
  rw [eqToHom_refl, Category.id_comp] at e1 e2
  -- the change of degree commutes with the map of local homology of `a`
  have e5 := eqToHom_naturality (fun n ↦ localHomologyMap (ModuleCat.of k k) a
    (S := {x}) (T := {a x}) (fun _ hy ↦ ha.injective (Set.mem_singleton_iff.1 hy)) n) hE
  rw [← cancel_mono (orientationSheafStalkIsoOfMemInterior k N I₂' ⟨a x, hax₂⟩).hom]
  simp only [Category.assoc]
  rw [e1, e4, reassoc_of% e2, reassoc_of% e3, e5]

/-- **The transport along a homeomorphism commutes with a change of models.** With the models
of `eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq`, the pushforward along
a homeomorphism `a : M → N` of the identification of the two orientation sheaves of `M`, followed
by the transport along `a` for `I₂` and `I₂'`, is the transport for `I₁` and `I₁'` followed by the
identification of the two orientation sheaves of `N`. -/
@[reassoc]
theorem pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (hN : I₁'.interior N = I₂'.interior N) (a : C(M, N)) (ha : IsHomeomorph a) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom a)).map
        (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)) ≫
      (orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂' a ha).hom =
    (orientationSheafPushforwardIsoOfIsHomeomorph k I₁ I₁' a ha).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁' I₂' hE hN) := by
  -- an identification of equal sheaves commutes with the germs
  have hgerm : ∀ {P : Type w} [TopologicalSpace P] {F G : TopCat.Sheaf (ModuleCat.{w} k)
      (TopCat.of P)} (h : F = G) (U : Opens P) (z : P) (hz : z ∈ U),
      (eqToHom h).hom.app (Opposite.op U) ≫ G.presheaf.germ U z hz =
        F.presheaf.germ U z hz ≫ eqToHom (congrArg (fun F ↦ F.presheaf.stalk z) h) :=
    fun h U z hz ↦ (TopCat.Presheaf.stalkFunctor_map_germ _ _ _ _).symm.trans
      (by rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom])
  refine orientationSheaf_hom_ext k N I₂' fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨x, rfl⟩ := ha.surjective y
  have hx : x ∈ I₁.interior M :=
    (ha.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₁ I₁' rfl x).1
      (hN ▸ hy)
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  rw [TopCat.Presheaf.stalkFunctor_map_germ, TopCat.Presheaf.stalkFunctor_map_germ]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  rw [hgerm]
  -- `erw`: the germs of the target appear as germs of the presheaf `obj` of the orientation sheaf,
  -- which is its `presheaf` only by unfolding
  erw [← germ_orientationSheafStalkIsoOfIsHomeomorph_hom_assoc k I₁ I₁' a ha V x hV,
    ← germ_orientationSheafStalkIsoOfIsHomeomorph_hom k I₂ I₂' a ha V x hV]
  rw [← eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq k I₁ I₂ I₁' I₂' hE hM
    hN a ha x hx]
  -- the component of the pushforward of the identification is the identification over `a⁻¹ V`
  exact (reassoc_of% (hgerm (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)
    ((Opens.map (TopCat.ofHom a)).obj V) x hV)) _

/-- `pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom` for a
homeomorphism `a : M ≃ₜ N`, with the transports `orientationSheafPushforwardIsoOfHomeomorph`. -/
@[reassoc]
theorem pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (hN : I₁'.interior N = I₂'.interior N) (a : M ≃ₜ N) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) a).hom).map
        (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)) ≫
      (orientationSheafPushforwardIsoOfHomeomorph k I₂ I₂' a).hom =
    (orientationSheafPushforwardIsoOfHomeomorph k I₁ I₁' a).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁' I₂' hE hN) := by
  rw [orientationSheafPushforwardIsoOfHomeomorph_def,
    orientationSheafPushforwardIsoOfHomeomorph_def]
  -- `exact`: the pushforward along `(TopCat.isoOfHomeo a).hom` is that along
  -- `TopCat.ofHom a.toContinuousMap` only by unfolding
  exact pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom k I₁ I₂ I₁'
    I₂' hE hM hN _ _

end ChangeOfModels

section Composition

variable {P : Type w} [TopologicalSpace P] [T2Space P]
  {E₃ : Type w} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] (I₃ : ModelWithCorners ℝ E₃ H₃)
  [ChartedSpace H₁ M] [ChartedSpace H₂ N] [ChartedSpace H₃ P]

/-- **The transport across models respects composition.** For homeomorphisms `f : M → N` and
`g : N → P`, with `M`, `N`, `P` charted on `E₁`, `E₂`, `E₃` of the same finite dimension, the
transport `orientationSheafPushforwardIsoOfFinrankEq` along `g ∘ f` is the pushforward along `g`
of the transport along `f`, followed by the transport along `g`. -/
@[reassoc]
theorem orientationSheafPushforwardIsoOfFinrankEq_hom_comp
    (hE₁₂ : finrank ℝ E₁ = finrank ℝ E₂) (hE₂₃ : finrank ℝ E₂ = finrank ℝ E₃)
    (f : C(M, N)) (hf : IsHomeomorph f) (g : C(N, P)) (hg : IsHomeomorph g) :
    (orientationSheafPushforwardIsoOfFinrankEq k I₁ I₃ (hE₁₂.trans hE₂₃) (g.comp f)
        (hg.comp hf)).hom =
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom g)).map
          (orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE₁₂ f hf).hom ≫
        (orientationSheafPushforwardIsoOfFinrankEq k I₂ I₃ hE₂₃ g hg).hom := by
  -- the charts of `N` pulled back to `M` along `f`, those of `P` pulled back to `M` along `g ∘ f`,
  -- and those of `P` pulled back to `N` along `g`
  let _ : ChartedSpace H₂ M := (hf.homeomorph f).symm.chartedSpace
  let _ : ChartedSpace H₃ M := ((hg.comp hf).homeomorph (g.comp f)).symm.chartedSpace
  let _ : ChartedSpace H₃ N := (hg.homeomorph g).symm.chartedSpace
  have hf' := (hf.homeomorph f).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE₁₂
  have hgf' := ((hg.comp hf).homeomorph (g.comp f)).modelWithCornersInterior_eq_symm_chartedSpace
    I₁ I₃ (hE₁₂.trans hE₂₃)
  have hg' := (hg.homeomorph g).modelWithCornersInterior_eq_symm_chartedSpace I₂ I₃ hE₂₃
  -- the transport along `f` commutes with the change from the charts pulled back from `N` to
  -- those pulled back from `P`
  have key := congrArg (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom g)).map
    (pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom k
      I₂ I₃ I₂ I₃ hE₂₃ (hf'.symm.trans hgf') hg' f hf)
  rw [Functor.map_comp, Functor.map_comp] at key
  rw [orientationSheafPushforwardIsoOfFinrankEq_eq_trans,
    orientationSheafPushforwardIsoOfFinrankEq_eq_trans,
    orientationSheafPushforwardIsoOfFinrankEq_eq_trans]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, Category.assoc]
  rw [orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp k I₃ I₃ I₃ f hf g hg,
    ← reassoc_of% key, ← Functor.map_comp_assoc, ← Functor.map_comp, eqToHom_trans]
  -- `rfl`: the pushforward along `g ∘ f` is the pushforward along `f` followed by the one along
  -- `g` only by unfolding
  rfl

/-- **The transport across models respects composition**, for homeomorphisms `φ : M ≃ₜ N` and
`ψ : N ≃ₜ P`: the transport `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along
`φ.trans ψ` is the identification `TopCat.Sheaf.pushforwardCompIsoOfEq` of the pushforward along
the composite with the pushforward along `φ` followed by the one along `ψ`, then the pushforward
along `ψ` of the transport along `φ`, and the transport along `ψ`. -/
@[reassoc]
theorem orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans
    (hE₁₂ : finrank ℝ E₁ = finrank ℝ E₂) (hE₂₃ : finrank ℝ E₂ = finrank ℝ E₃)
    (φ : M ≃ₜ N) (ψ : N ≃ₜ P) :
    (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₃ (hE₁₂.trans hE₂₃)
        (φ.trans ψ)).hom =
      (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
          (f := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom)
          (g := (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of P) ψ).hom)
          (k := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of P) (φ.trans ψ)).hom)
          rfl).inv.app (orientationSheaf k M I₁) ≫
        (TopCat.Sheaf.pushforward _
            (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of P) ψ).hom).map
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE₁₂ φ).hom ≫
        (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₂ I₃ hE₂₃ ψ).hom := by
  -- the identification of the two pushforwards is the identity
  have h : (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
        (f := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom)
        (g := (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of P) ψ).hom)
        (k := (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of P) (φ.trans ψ)).hom)
        rfl).inv.app (orientationSheaf k M I₁) = 𝟙 _ :=
    (TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app _ _).trans (eqToHom_refl _ _)
  rw [h]
  -- the identity of the pushforward along `φ.trans ψ` is that of the iterated pushforward
  refine Eq.trans ?_ (Category.id_comp _).symm
  rw [orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq,
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq,
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq]
  -- `exact`: the pushforward along `(TopCat.isoOfHomeo ψ).hom` is that along
  -- `TopCat.ofHom ψ.toContinuousMap`, and `(φ.trans ψ).toContinuousMap` is
  -- `ψ.toContinuousMap.comp φ.toContinuousMap`, only by unfolding
  exact orientationSheafPushforwardIsoOfFinrankEq_hom_comp k I₁ I₂ I₃ hE₁₂ hE₂₃ φ.toContinuousMap
    φ.isHomeomorph ψ.toContinuousMap ψ.isHomeomorph

end Composition

section SameVectorSpace

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H')
  [ChartedSpace H M] [ChartedSpace H' N]

/-- When `M` and `N` are charted on models `I` and `I'` with the same vector space `E`, the
transport across models `orientationSheafPushforwardIsoOfFinrankEq` along a homeomorphism
`f : M → N` is the transport `orientationSheafPushforwardIsoOfIsHomeomorph`. -/
theorem orientationSheafPushforwardIsoOfFinrankEq_eq_orientationSheafPushforwardIsoOfIsHomeomorph
    (hE : finrank ℝ E = finrank ℝ E) (f : C(M, N)) (hf : IsHomeomorph f) :
    orientationSheafPushforwardIsoOfFinrankEq k I I' hE f hf =
      orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf := by
  let _ : ChartedSpace H' M := (hf.homeomorph f).symm.chartedSpace
  have key := pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom k
    I I' I' I' hE ((hf.homeomorph f).modelWithCornersInterior_eq_symm_chartedSpace I I' hE) rfl
    f hf
  rw [eqToHom_refl, Category.comp_id] at key
  ext1
  rw [orientationSheafPushforwardIsoOfFinrankEq_eq_trans, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom]
  exact key

/-- When `M` and `N` are charted on models `I` and `I'` with the same vector space `E`, the
transport across models `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along a
homeomorphism `φ : M ≃ₜ N` is the transport `orientationSheafPushforwardIsoOfHomeomorph`. -/
theorem
orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq_orientationSheafPushforwardIsoOfHomeomorph
    (hE : finrank ℝ E = finrank ℝ E) (φ : M ≃ₜ N) :
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I I' hE φ =
      orientationSheafPushforwardIsoOfHomeomorph k I I' φ := by
  rw [orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq,
    orientationSheafPushforwardIsoOfHomeomorph_def]
  -- `exact`: `φ.isHomeomorph` is a proof for `⇑φ.toContinuousMap` only by unfolding
  exact orientationSheafPushforwardIsoOfFinrankEq_eq_orientationSheafPushforwardIsoOfIsHomeomorph k
    I I' hE _ _

end SameVectorSpace

end SymplecticGeometry
