/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict
public import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Basic
public import SymplecticGeometry.LinearAlgebra.TensorProduct.Invertible
public import SymplecticGeometry.Topology.Sheaves.Compose
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import TauCeti.Topology.ImplicitAtlas.Examples
import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites
import TauCeti.LinearAlgebra.TensorProduct.ZSMul
import SymplecticGeometry.Topology.Sheaves.Pullback.BaseChangeCompose
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pullback
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pushforward
import SymplecticGeometry.RepresentationTheory.Trivial

/-!
# Orientation data of a cell-like stratified implicit atlas

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and
let `k` be a commutative ring. Write `X_I^reg = 𝒜.regLocus I` for the regular locus of the
thickening at `I`, with its orientation sheaf `o_(X_I^reg)` for the charts `regLocusChartedSpace`,
`Y_I^s = σ.regStratumIic I s` for its closed stratum of `s`, a manifold with boundary
(`isManifoldBoundaryPair_regStratumIic`) with orientation sheaf `o_(Y_I^s)`, and
`m_I = dim ((α : I) → E_α) = ∑ α ∈ I, dim E_α`.

This file defines the orientation data that Pardon's Definition 6.1.6 adds to a cell-like
stratified atlas, `CellLikeStratification.Orientation σ k`:

* a line `o_s` for each stratum, an invertible `ℤ`-module (`invertible_line`), without parity;
  so it is free (Mathlib's instance `CommRing.Pic.instFreeOfSubsingleton`, as `ℤ` has trivial
  Picard group) of rank one (`Module.Invertible.finrank_eq_one`);
* for `s < t` with `dim t = dim s + 1`, a coboundary isomorphism `o_s ≅ o_t`;
* condition 3: for each `I` and `s`, an isomorphism of sheaves of `k`-modules on `Y_I^s`
  `normalIso I s : Hom(k ⊗ o_s, j^* o_(X_I^reg)) ≅ o_(Y_I^s)`, for the inclusion
  `j : Y_I^s → X_I^reg`. Since `k ⊗ o_s` is free of rank one, this is the same as Pardon's
  `o_(Y_I^s) ⊗ o_s ≅ j^* o_(X_I^reg)`;
* `normalIso_isHom`: `normalIso I s` is `Γ_I`-equivariant, for the action of `Γ_I` on `Y_I^s`
  (which it maps to itself, `mapsTo_regLocusAct_regStratumIic`): from the restriction to `Y_I^s`
  of the equivariant structure of `o_(X_I^reg)`, twisted by `k ⊗ o_s` with the trivial action,
  to the equivariant structure of `o_(Y_I^s)` by transport along the homeomorphisms of `Γ_I`;
* `normalIso_footprintMap`: on the part `C_IJ ∩ Y_J^s` of the slice (`Y_J^s ↓∩ C_IJ`), the
  pullback of `normalIso J s` and the pullback along the footprint map of `normalIso I s`
  correspond under the slice comparisons `regLocusSliceNormalOrientationIso` (restricted to
  `C_IJ ∩ Y_J^s`) and `regStratumSliceNormalOrientationIso`, once the twists by `k ⊗ o_s` and
  by `k ⊗ o(E_(J∖I))` are swapped (`Sheaf.sheafComposeIhomCompIhomIso`);
* `normalIso_coboundary`: for `s < t` with `dim t = dim s + 1`, `normalIso I s` is `(-1)^(m_I)`
  times the composite of the precomposition with the coboundary, the pullback of
  `normalIso I t` to `Y_I^s`, and the boundary map `regStratumBoundaryMap`.

For finite `S` and a stratum `s`, the file also defines the data of the restriction of `o` to
the closed stratum of `s`, for the cell-like stratification `σ.restrictCellLikeStratification s`
of `σ.restrictAtlas s` by `Iic s` (`CellLike/Restrict.lean`):

* `restrictLine s t`, the line `o_t ⊗ o_s^∨` of `t ≤ s`, with `o_s^∨ = Module.Dual ℤ o_s`, an
  invertible `ℤ`-module by Mathlib's instances for duals and tensor products, with its pure
  tensors `restrictLineTmul s x f`, their simp lemmas for `0`, `+` and integer multiples
  (`restrictLineTmul_zero_left`, …, `restrictLineTmul_zsmul_right`), and the extensionality
  lemma `restrictLine_hom_ext`;
* `restrictCoboundary s htt' hdim`, the coboundary of `o` tensored with the identity of `o_s^∨`
  (`restrictCoboundary_hom_tmul`);
* `restrictNormalIso s I t`, the isomorphism of condition 3 of the restricted data at `I` and
  `t`. Its pushforward to `Y_I^t` along `restrictRegStratumIicHomeomorph I s t` is
  `restrictNormalPushforwardIso s I t` (`pushforward_mapIso_restrictNormalIso`), which is built
  from the transports `restrictRegLocusOrientationSheafIso` and
  `restrictRegStratumIicOrientationSheafIso`, the inverse of `normalIso I s` pulled back to
  `Y_I^t`, the currying `Sheaf.sheafComposeIhomTensorIso`, the base change
  `restrictLineBaseChangeIso : (k ⊗ o_s) ⊗ (k ⊗ (o_t ⊗ o_s^∨)) ≅ k ⊗ o_t` of the contraction
  `Module.Invertible.leftCancelRightDualEquiv`, and `normalIso I t`
  (`restrictNormalPushforwardIso_def`);
* `isHom_restrictNormalIso_hom`: `restrictNormalIso s I t` is `Γ_I`-equivariant, as the field
  `normalIso_isHom` asks of the restricted data. It is enough to check this after the pushforward
  along `restrictRegStratumIicHomeomorph I s t` (`EquivariantStructure.IsHom.of_pushforward`),
  where each step of `restrictNormalPushforwardIso` is equivariant: the transports by
  `isHom_restrictRegLocusOrientationSheafIso_hom` and
  `isHom_restrictRegStratumIicOrientationSheafIso_hom`, `normalIso I s` and `normalIso I t` by
  `normalIso_isHom`, and the currying and the base change of the pairing because the lines carry
  the trivial action;
* `pushforward_map_restrictNormalIso_comp_regStratumSliceNormalOrientationIso_hom`: the left side
  of the compatibility with the footprint maps for the restricted data, the pullback of
  `restrictNormalIso s J t` to the slice followed by the slice comparison of the restricted
  stratification, pushed forward to `Y_J^t ↓∩ C_IJ` along `restrictRegStratumSliceHomeomorph`, is
  written with `restrictNormalPushforwardIso s J t` and the slice comparison
  `regStratumSliceNormalOrientationIso` of `σ`;
* `pushforward_map_sheafComposeIhomCompIhomIso_hom_app_comp_restrictNormalIso_hom`: the outer
  layers of the right side of that compatibility, the swap of the two twists, any morphism `N`
  inside the twist by `k ⊗ (o_t ⊗ o_s^∨)`, and the pullback along the footprint map of
  `restrictNormalIso s I t`, pushed forward along `restrictRegStratumSliceHomeomorph`, are written
  with the pushforward of `N`, `restrictNormalPushforwardIso s I t` and moves of the twists past
  pullbacks and pushforwards (the step past the base change isomorphism is the lemma
`pushforward_map_pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app`
  of `TopCat.Sheaf`);
* `restrictNormalIso_coboundary`: the compatibility of `restrictNormalIso` with the coboundaries
  `restrictCoboundary`, the field `normalIso_coboundary` for the restricted data, with the same
  sign `(-1)^(m_I)`. Its proof pushes both sides forward to `Y_I^t`, uses `normalIso_coboundary`
  of `o`, and reduces what is left to the pasting of base change squares
  `TopCat.Sheaf.pushforwardSheafComposeIso_inv_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app`.

## Conventions

The lines carry no parity, and all identifications are those of ungraded modules: the swap of the
two twists has no sign, and neither has the exchange of `o_s` and `o_t ⊗ o_s^∨` in
`restrictLineBaseChangeIso`, which comes from the order of the currying
`Sheaf.sheafComposeIhomTensorIso`. That exchange adds no sign to the restricted data: [Pardon2016],
Definition 6.1.6, restricts to the closed stratum of `s` by tensoring every line with `o_s^∨` and
does not write out the isomorphism of condition 3. Written with the uncurried isomorphisms
`o_(Y_I^s) ⊗ o_s ≅ o_(X_I^reg)`, `restrictNormalIso` is the composite
`o_(Y_I^t) ⊗ (o_t ⊗ o_s^∨) ≅ o_(X_I^reg) ⊗ o_s^∨ ≅ o_(Y_I^s) ⊗ o_s ⊗ o_s^∨ ≅ o_(Y_I^s)`, where the
last step pairs `o_s` with `o_s^∨` by `y ⊗ f ↦ f y`.
With parities, this composite and the one of Pardon's lines can differ at most by a sign that
depends on `s` alone, such as a Koszul sign of the pairing; it scales every `restrictNormalIso`
of the restricted datum alike.
The sign `(-1)^(m_I)` in `normalIso_coboundary` is the one that the
library's boundary maps of the regular loci carry on the chart at `I`
(`chartOrientationSheafBoundaryMap`). The slice comparisons commute with the boundary maps of the
regular loci only up to `(-1)^(dim E_(J∖I))`
(`regLocusSliceNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryMap`); the closed
strata are manifolds with boundary read in the same local models, with the normal coordinate
`s_(J∖I)` written first, so the same local computation gives that sign for their slice
comparisons. Without the sign in `normalIso_coboundary`, the two compatibilities, applied
around the square of `s < t` and `I ⊆ J`, would ask that sign to be `1` where the slices
meet the interiors of the strata, so they could not both hold there when `dim E_(J∖I)` is odd.
`ERRATA.md` says how a datum of Pardon's definition, with its parities and Koszul signs, gives
one of the library.

Pardon does not write the `Γ_I`-equivariance of the isomorphisms of condition 3, but his
Proposition 6.2.3 passes them to the quotients by `Γ_I`, as his Definition 4.1.3 asks of the
isomorphisms of the virtual orientation sheaf. Without `normalIso_isHom`, `normalIso` need not
induce a map of virtual orientation sheaves: take one index `α` with `Γ_α` of order two and
`E_α = 0`, `X` a point with one top stratum of dimension zero, `X_∅^reg` empty and
`X_{α}^reg = Γ_α` with the translation action. The slice of `∅ ⊆ {α}` is empty, and the other
conditions compare each point of `Γ_α` only with itself, so if `normalIso {α} s` is a datum, so
is its product with `1` on one point and `-1` on the other, which is not equivariant.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, the orientation data and condition 3), with Definition 4.1.3 and
  Proposition 6.2.3 for the `Γ_I`-equivariance of condition 3.
-/

public section

noncomputable section

universe u v w

namespace TopCat.Sheaf

section RestrictCoboundary

open CategoryTheory Limits TopologicalSpace Opposite

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {R' U W W' V V' : TopCat.{u}} (Ψ : R' ≅ U) (Φ : W' ≅ W) (Φ' : V' ≅ V)
  {jW' : W' ⟶ R'} {jV' : V' ⟶ R'} {c : W ⟶ U} {b : V ⟶ U} {a : W ⟶ V} {a' : W' ⟶ V'}
  (hc : jW' ≫ Ψ.hom = Φ.hom ≫ c) (hb : jV' ≫ Ψ.hom = Φ'.hom ≫ b)
  (ha : a' ≫ Φ'.hom = Φ.hom ≫ a) (e : a ≫ b = c) (e' : a' ≫ jV' = jW')
  [(Opens.grothendieckTopology W).HasSheafCompose G]
  [(Opens.grothendieckTopology W').HasSheafCompose G]
  [(Opens.grothendieckTopology V).HasSheafCompose G]
  [(Opens.grothendieckTopology V').HasSheafCompose G]
  [∀ x : W, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ x : W', PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ y : V, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
  [∀ y : V', PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]

/-- `pushforwardSheafComposeIso_inv_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app` followed by
`G` applied to the pullback along `a` of a composite of four morphisms, in the form in which it
occurs in `restrictNormalIso_coboundary_aux`. -/
private theorem pushforwardSheafComposeIso_inv_comp_sheafCompose_map_comp_pullback_map_comp
    (F : R'.Sheaf A) {T₁ T₂ T₃ T₄ : V.Sheaf A}
    (y₁ : (pullback A b).obj ((pushforward A Ψ.hom).obj F) ⟶ T₁) (y₂ : T₁ ⟶ T₂) (y₃ : T₂ ⟶ T₃)
    (y₄ : T₃ ⟶ T₄) :
    (pushforwardSheafComposeIso G Φ.hom ((pullback A jW').obj F)).inv ≫
      (sheafCompose _ G).map ((pullbackPushforwardBaseChangeIsoOfIso A Ψ Φ hc).inv.app F ≫
        (pullbackCompIsoOfEq A e).inv.app ((pushforward A Ψ.hom).obj F) ≫
        (pullback A a).map y₁ ≫ (pullback A a).map (y₂ ≫ y₃ ≫ y₄)) ≫
      (pullbackSheafComposeIso G a).inv.app T₄ =
    (pushforward B Φ.hom).map ((sheafCompose _ G).map ((pullbackCompIsoOfEq A e').inv.app F)) ≫
      (pushforward B Φ.hom).map ((pullbackSheafComposeIso G a').inv.app ((pullback A jV').obj F)) ≫
      (pullbackPushforwardBaseChangeIsoOfIso B Φ' Φ ha).inv.app
        ((sheafCompose _ G).obj ((pullback A jV').obj F)) ≫
      (pullback B a).map (pushforwardSheafComposeIso G Φ'.hom ((pullback A jV').obj F)).inv ≫
      (pullback B a).map ((sheafCompose _ G).map
        ((pullbackPushforwardBaseChangeIsoOfIso A Ψ Φ' hb).inv.app F)) ≫
      (pullback B a).map ((sheafCompose _ G).map y₁) ≫
      (pullback B a).map ((sheafCompose _ G).map y₂) ≫
      (pullback B a).map ((sheafCompose _ G).map y₃) ≫
      (pullback B a).map ((sheafCompose _ G).map y₄) := by
  rw [← Functor.map_comp (pullback A a) y₁, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, ← pullbackSheafComposeIso_inv_naturality,
    reassoc_of% (pushforwardSheafComposeIso_inv_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
      G Ψ Φ Φ' hc hb ha e e' F)]
  simp only [Functor.map_comp]

end RestrictCoboundary

end TopCat.Sheaf


open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct Set.Notation


namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

/-- **Orientation data of a cell-like stratified implicit atlas**, over a commutative ring `k`.
For each stratum `s` a line `line s`, an invertible, so free rank-one, `ℤ`-module; for `s < t`
with `dim t = dim s + 1` a coboundary isomorphism `line s ≅ line t`; and for each `I` and `s` an
isomorphism of sheaves of `k`-modules `normalIso I s` on the closed stratum `Y_I^s` of the
regular locus `X_I^reg`, from `Hom(k ⊗ line s, j^* o_(X_I^reg))`, for the inclusion
`j : Y_I^s → X_I^reg`, to the orientation sheaf of the manifold with boundary `Y_I^s`. These
isomorphisms are `Γ_I`-equivariant (`normalIso_isHom`), compatible with the footprint maps
(`normalIso_footprintMap`) and, up to the sign `(-1)^(∑ α ∈ I, dim E_α)`, with the coboundaries
and the boundary maps of the closed strata (`normalIso_coboundary`). The lines have no parity;
see the module docstring for the signs.

Milestone: *Implicit atlas with cell-like stratification* (`M6EWJ`, `6DN98@1`), the orientation
lines, the coboundaries and condition 3. -/
@[ext]
structure Orientation where
  /-- The line `o_s` of the stratum `s`, which orients the directions normal to it. -/
  line : S → ModuleCat.{u} ℤ
  /-- Each line is an invertible `ℤ`-module, that is free of rank one. -/
  [invertible_line : ∀ s, Module.Invertible ℤ (line s)]
  /-- The coboundary isomorphism `o_s ≅ o_t` for `s < t` with `dim t = dim s + 1`. -/
  coboundary : ∀ {s t : S}, s < t → dim t = dim s + 1 → (line s ≅ line t)
  /-- Condition 3: the isomorphism `Hom(k ⊗ o_s, j^* o_(X_I^reg)) ≅ o_(Y_I^s)` of sheaves of
  `k`-modules on the closed stratum `Y_I^s`, for the inclusion `j : Y_I^s → X_I^reg`. -/
  normalIso : ∀ (I : Finset A) (s : S),
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))).obj
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k
  /-- `normalIso I s` is `Γ_I`-equivariant: from the restriction to `Y_I^s` of the equivariant
  structure of `o_(X_I^reg)`, twisted by `k ⊗ o_s` with the trivial action, to the equivariant
  structure of the orientation sheaf of `Y_I^s` for the restricted action of `Γ_I`. -/
  normalIso_isHom : ∀ (I : Finset A) (s : S),
    letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
    EquivariantStructure.IsHom
      (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (σ.regStratumIic I s)
          (σ.mapsTo_regLocusAct_regStratumIic I s)).twist
        (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] line s)))
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I s)
          (σ.mapsTo_regLocusAct_regStratumIic I s)))
      ((normalIso I s).hom ≫
        eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k))
  /-- The compatibility of `normalIso` with the footprint maps: on `C_IJ ∩ Y_J^s`, the pullback
  of `normalIso J s` followed by the slice comparison of the closed strata agrees with the swap
  of the twists (`Sheaf.sheafComposeIhomCompIhomIso`), the slice comparison of the regular loci
  restricted to `C_IJ ∩ Y_J^s`, and the pullback along the footprint map of `normalIso I s`. -/
  normalIso_footprintMap : ∀ {I J : Finset A} (h : I ⊆ J) (s : S),
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))
            (ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            (normalIso J s).hom) ≫
      (σ.regStratumSliceNormalOrientationIso k h s).hom =
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))).map
        ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
            (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                  (𝒜.regLocusSlice h)))
                (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))
                -- Both sides are `x ↦ x.1.1`. The domain of `restrictPreimage` is written with
                -- `⇑(ContinuousMap.subtypeVal _)` and not `Subtype.val`, so `simp` cannot match
                -- `TopCat.hom_comp` on the right side.
                (by rfl)).app _).inv) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
              (ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                (𝒜.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom
              ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                (𝒜.regLocusSlice h)))).map
            (𝒜.regLocusSliceNormalOrientationIso k h).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom ((ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage
                (𝒜.regLocusSlice h)))
              (g := ofHom (𝒜.regLocusSliceFootprint h)) rfl).app _).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (𝒜.regLocusSliceInterFootprint h
                  (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))
              (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
              (by
                ext x
                exact congrArg Subtype.val (𝒜.coe_regLocusSliceInterFootprint_apply h _ x))).app
                _).inv) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] line s)))
          (ofHom (𝒜.regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (normalIso I s).hom
  /-- The compatibility of `normalIso` with the coboundaries: for `s < t` with
  `dim t = dim s + 1`, `normalIso I s` is `(-1)^(∑ α ∈ I, dim E_α)` times the precomposition
  with the coboundary `o_s ≅ o_t`, followed by the pullback to `Y_I^s` of `normalIso I t` and
  the boundary map `regStratumBoundaryMap` of the closed strata. -/
  normalIso_coboundary : ∀ (I : Finset A) {s t : S} (hst : s < t) (hdim : dim t = dim s + 1),
    letI := 𝒜.regLocusChartedSpace I
    (normalIso I s).hom =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) •
        ((sheafCompose_map _ (pre (ModuleCat.ofHom
            ((coboundary hst hdim).inv.hom.baseChange k)))).app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] line t)))).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)))
              (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
              (by ext; simp)).app _).inv ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] line t)))
              (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) hst.le)))).map
            (normalIso I t).hom ≫
          σ.regStratumBoundaryMap I k hst hdim)

attribute [instance] Orientation.invertible_line

namespace Orientation

section Restrict

/-! ### The data of the restriction to a closed stratum -/

variable {σ k} (o : σ.Orientation k) (s : S)

/-- The line of `t ≤ s` in the restriction of the orientation data `o` to the closed stratum of
`s`: the tensor product `o_t ⊗ o_s^∨` of `ℤ`-modules, where `o_s^∨ = Module.Dual ℤ o_s`. -/
@[expose]
def restrictLine (t : Iic s) : ModuleCat.{u} ℤ :=
  -- The module structure of the tensor product, which the linear equivalences of tensor products
  -- carry, and not the `ℤ`-module structure `AddCommGroup.toIntModule` of its additive group, which
  -- instance search would find first. As `restrictLine` is not reducible, instance search on
  -- `o.restrictLine s t` finds `ModuleCat.isModule`, which is this structure; the body is exposed
  -- so that the pure tensors `x ⊗ₜ f` are elements of `o.restrictLine s t` in other files too.
  @ModuleCat.of ℤ _ (o.line t ⊗[ℤ] Module.Dual ℤ (o.line s)) _ TensorProduct.instModule

theorem restrictLine_def (t : Iic s) :
    o.restrictLine s t =
      @ModuleCat.of ℤ _ (o.line t ⊗[ℤ] Module.Dual ℤ (o.line s)) _ TensorProduct.instModule :=
  (rfl)

/-- The lines of the restricted orientation data are invertible, by Mathlib's instance for the
tensor product of invertible modules, the dual of an invertible module being invertible. -/
instance (t : Iic s) : Module.Invertible ℤ (o.restrictLine s t) :=
  Module.Invertible.instTensorProduct ℤ (o.line t) (Module.Dual ℤ (o.line s))

/-- The pure tensor `x ⊗ f` of `x : o_t` and `f : o_s^∨`, as an element of the line
`o.restrictLine s t`. Statements about elements of the line are written with it: the term
`x ⊗ₜ f` has the type `o.restrictLine s t` only up to unfolding `restrictLine`, which `simp`
does not do. -/
def restrictLineTmul {t : Iic s} (x : o.line t) (f : Module.Dual ℤ (o.line s)) :
    o.restrictLine s t :=
  x ⊗ₜ f

theorem restrictLineTmul_def {t : Iic s} (x : o.line t) (f : Module.Dual ℤ (o.line s)) :
    o.restrictLineTmul s x f = x ⊗ₜ f :=
  (rfl)

/-- The pure tensor `restrictLineTmul` vanishes when its first factor does. The additive
structure of `o.restrictLine s t` is that of the tensor product, so the lemmas on `0`, `+` and
integer multiples are those of Mathlib and Tau Ceti for pure tensors. -/
@[simp]
theorem restrictLineTmul_zero_left {t : Iic s} (f : Module.Dual ℤ (o.line s)) :
    o.restrictLineTmul s (0 : o.line t) f = 0 :=
  (o.restrictLineTmul_def s _ f).trans (zero_tmul _ f)

/-- The pure tensor `restrictLineTmul` vanishes when its second factor does. -/
@[simp]
theorem restrictLineTmul_zero_right {t : Iic s} (x : o.line t) :
    o.restrictLineTmul s x 0 = 0 :=
  (o.restrictLineTmul_def s x _).trans (tmul_zero _ x)

/-- The pure tensor `restrictLineTmul` is additive in its first factor. -/
@[simp]
theorem restrictLineTmul_add_left {t : Iic s} (x x' : o.line t) (f : Module.Dual ℤ (o.line s)) :
    o.restrictLineTmul s (x + x') f = o.restrictLineTmul s x f + o.restrictLineTmul s x' f :=
  (o.restrictLineTmul_def s _ f).trans (add_tmul x x' f)

/-- The pure tensor `restrictLineTmul` is additive in its second factor. -/
@[simp]
theorem restrictLineTmul_add_right {t : Iic s} (x : o.line t) (f f' : Module.Dual ℤ (o.line s)) :
    o.restrictLineTmul s x (f + f') = o.restrictLineTmul s x f + o.restrictLineTmul s x f' :=
  (o.restrictLineTmul_def s x _).trans (tmul_add x f f')

/-- An integer multiple of the first factor of `restrictLineTmul` comes out of it. -/
@[simp]
theorem restrictLineTmul_zsmul_left {t : Iic s} (n : ℤ) (x : o.line t)
    (f : Module.Dual ℤ (o.line s)) :
    o.restrictLineTmul s (n • x) f = n • o.restrictLineTmul s x f :=
  (o.restrictLineTmul_def s _ f).trans (zsmul_tmul n x f)

/-- An integer multiple of the second factor of `restrictLineTmul` comes out of it. -/
@[simp]
theorem restrictLineTmul_zsmul_right {t : Iic s} (n : ℤ) (x : o.line t)
    (f : Module.Dual ℤ (o.line s)) :
    o.restrictLineTmul s x (n • f) = n • o.restrictLineTmul s x f :=
  (o.restrictLineTmul_def s x _).trans (tmul_zsmul n x f)

/-- Two linear maps out of the line `o.restrictLine s t` agree if they agree on the pure tensors
`restrictLineTmul`. -/
@[ext]
theorem restrictLine_hom_ext {t : Iic s} {M : ModuleCat.{u} ℤ} {φ ψ : o.restrictLine s t ⟶ M}
    (h : ∀ x f, φ.hom (o.restrictLineTmul s x f) = ψ.hom (o.restrictLineTmul s x f)) :
    φ = ψ :=
  ModuleCat.hom_ext (TensorProduct.ext' h)

/-- The coboundary of `t < t'` in `Iic s`, with `dim t' = dim t + 1`, of the restriction of the
orientation data `o` to the closed stratum of `s`: the coboundary `o_t ≅ o_t'` of `o`, tensored
with the identity of `o_s^∨`. -/
def restrictCoboundary {t t' : Iic s} (htt' : t < t') (hdim : dim t' = dim t + 1) :
    o.restrictLine s t ≅ o.restrictLine s t' :=
  ((o.coboundary (Subtype.coe_lt_coe.2 htt') hdim).toLinearEquiv.rTensor
    (Module.Dual ℤ (o.line s))).toModuleIso

theorem restrictCoboundary_def {t t' : Iic s} (htt' : t < t') (hdim : dim t' = dim t + 1) :
    o.restrictCoboundary s htt' hdim =
      ((o.coboundary (Subtype.coe_lt_coe.2 htt') hdim).toLinearEquiv.rTensor
        (Module.Dual ℤ (o.line s))).toModuleIso :=
  (rfl)

/-- The coboundary of the restricted orientation data is that of `o` on the first factor. -/
@[simp]
theorem restrictCoboundary_hom_tmul {t t' : Iic s} (htt' : t < t')
    (hdim : dim t' = dim t + 1) (x : o.line t) (f : Module.Dual ℤ (o.line s)) :
    (o.restrictCoboundary s htt' hdim).hom.hom (o.restrictLineTmul s x f) =
      o.restrictLineTmul s ((o.coboundary (Subtype.coe_lt_coe.2 htt') hdim).hom.hom x) f :=
  (rfl)

/-- The inverse of the coboundary of the restricted orientation data is that of `o` on the first
factor. -/
@[simp]
theorem restrictCoboundary_inv_tmul {t t' : Iic s} (htt' : t < t')
    (hdim : dim t' = dim t + 1) (x : o.line t') (f : Module.Dual ℤ (o.line s)) :
    (o.restrictCoboundary s htt' hdim).inv.hom (o.restrictLineTmul s x f) =
      o.restrictLineTmul s ((o.coboundary (Subtype.coe_lt_coe.2 htt') hdim).inv.hom x) f :=
  (rfl)

/-- The isomorphism of `k`-modules `(k ⊗ o_s) ⊗_k (k ⊗ (o_t ⊗ o_s^∨)) ≅ k ⊗ o_t`: the base change
(`LinearEquiv.baseChangeModuleIsoOfTensor`) of the contraction
`o_s ⊗ (o_t ⊗ o_s^∨) ≃ o_t`, `y ⊗ (x ⊗ f) ↦ f y • x`
(`Module.Invertible.leftCancelRightDualEquiv`), which swaps the factors of `o_t ⊗ o_s^∨` with no
sign and then pairs `o_s` with `o_s^∨`. -/
def restrictLineBaseChangeIso (t : Iic s) :
    ModuleCat.of k (k ⊗[ℤ] o.line s) ⊗ ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t) ≅
      ModuleCat.of k (k ⊗[ℤ] o.line t) :=
  -- `N` is given, so that `o.restrictLine s t` carries its own module structure.
  LinearEquiv.baseChangeModuleIsoOfTensor (N := o.restrictLine s t) k
    (Module.Invertible.leftCancelRightDualEquiv ℤ (o.line s) (o.line t))

theorem restrictLineBaseChangeIso_def (t : Iic s) :
    -- `Eq` applied, not `=`: the right side is then elaborated against the type of the left one,
    -- which fixes the additive structure of `o.restrictLine s t` before its module structure is
    -- looked for.
    Eq (o.restrictLineBaseChangeIso s t)
      (LinearEquiv.baseChangeModuleIsoOfTensor (N := o.restrictLine s t) k
        (Module.Invertible.leftCancelRightDualEquiv ℤ (o.line s) (o.line t))) :=
  (rfl)

/-- `restrictLineBaseChangeIso` sends `(a ⊗ y) ⊗ (b ⊗ (x ⊗ f))` to `(a * b) ⊗ (f y • x)`. -/
theorem restrictLineBaseChangeIso_hom_tmul (t : Iic s) (a b : k) (y : o.line s) (x : o.line t)
    (f : Module.Dual ℤ (o.line s)) :
    (o.restrictLineBaseChangeIso s t).hom.hom ((a ⊗ₜ y) ⊗ₜ (b ⊗ₜ o.restrictLineTmul s x f)) =
      (a * b) ⊗ₜ (f y • x) :=
  (LinearEquiv.baseChangeModuleIsoOfTensor_hom_tmul (N := o.restrictLine s t) k _ a b y
    (x ⊗ₜ f)).trans <| congrArg _ <|
      -- The action of `f y : ℤ` on `o_t` as a module is the action of `ℤ` on its additive group.
      (Module.Invertible.leftCancelRightDualEquiv_tmul_tmul y x f).trans
        (int_smul_eq_zsmul (o.line t).isModule _ _)

/-- `restrictLineBaseChangeIso` intertwines the coboundaries: followed by the inverse of the
coboundary `o_t ≅ o_t'` of `o`, it is the inverse of the coboundary of the restricted data on the
second factor followed by `restrictLineBaseChangeIso`. -/
theorem restrictLineBaseChangeIso_hom_comp_ofHom_baseChange_coboundary_inv {t t' : Iic s}
    (htt' : t < t') (hdim : dim t' = dim t + 1) :
    (o.restrictLineBaseChangeIso s t').hom ≫
      ModuleCat.ofHom ((o.coboundary (Subtype.coe_lt_coe.2 htt') hdim).inv.hom.baseChange k) =
    ModuleCat.of k (k ⊗[ℤ] o.line s) ◁
        ModuleCat.ofHom ((o.restrictCoboundary s htt' hdim).inv.hom.baseChange k) ≫
      (o.restrictLineBaseChangeIso s t).hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x z ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
  | tmul a y =>
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [tmul_add, map_add, hz, hz']
  | tmul b l =>
  induction l using TensorProduct.inductionOn with
  | add l l' hl hl' =>
    -- `erw`: the sum in `o_t' ⊗ o_s^∨` given by the induction is that of `o.restrictLine s t'`
    -- only up to unfolding `restrictLine`.
    erw [tmul_add, tmul_add, map_add, map_add, hl, hl']
  | tmul x f =>
  rw [← o.restrictLineTmul_def s x f, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, ModuleCat.hom_whiskerLeft, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom, LinearMap.lTensor_tmul, LinearMap.baseChange_tmul,
    o.restrictCoboundary_inv_tmul, o.restrictLineBaseChangeIso_hom_tmul,
    o.restrictLineBaseChangeIso_hom_tmul, LinearMap.baseChange_tmul, map_zsmul]

/-- The currying of the twists by `k ⊗ o_s` and `k ⊗ (o_t ⊗ o_s^∨)`, followed by the twist by
`restrictLineBaseChangeIso`, commutes with the coboundaries: precomposing with the coboundary of
`o` after it agrees with precomposing with the coboundary of the restricted data before it. -/
@[reassoc]
theorem sheafComposeIhomTensorIso_inv_app_comp_pre_restrictLineBaseChangeIso_inv_comp_pre
    {Z : TopCat.{u}} (G : TopCat.Sheaf (ModuleCat.{u} k) Z) {t t' : Iic s} (htt' : t < t')
    (hdim : dim t' = dim t + 1) :
    (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
        (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).inv.app G ≫
      (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t).inv)).app G ≫
      (sheafCompose_map _ (pre (ModuleCat.ofHom
        ((o.coboundary (Subtype.coe_lt_coe.2 htt') hdim).inv.hom.baseChange k)))).app G =
    (sheafCompose_map _ (pre (ModuleCat.ofHom
        ((o.restrictCoboundary s htt' hdim).inv.hom.baseChange k)))).app
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).obj G) ≫
      (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
        (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t'))).inv.app G ≫
      (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t').inv)).app G := by
  have h : 𝟙 (ModuleCat.of k (k ⊗[ℤ] o.line s)) ▷ ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t') ≫
      (o.restrictLineBaseChangeIso s t').hom ≫ ModuleCat.ofHom
        ((o.coboundary (Subtype.coe_lt_coe.2 htt') hdim).inv.hom.baseChange k) =
      ModuleCat.of k (k ⊗[ℤ] o.line s) ◁ ModuleCat.ofHom
        ((o.restrictCoboundary s htt' hdim).inv.hom.baseChange k) ≫
        (o.restrictLineBaseChangeIso s t).hom := by
    rw [id_whiskerRight, Category.id_comp]
    exact o.restrictLineBaseChangeIso_hom_comp_ofHom_baseChange_coboundary_inv s htt' hdim
  have H := Sheaf.sheafCompose_map_pre_app_comp_sheafComposeIhomTensorIso_hom_app_comp_eq _ _ _ _ _
    h G
  simp only [pre_id, sheafCompose_id, NatTrans.id_app, CategoryTheory.Functor.map_id] at H
  -- The identity left by `pre (𝟙 _)` sits at an object written through a composite functor, so
  -- `Category.comp_id` matches only after unfolding `Functor.comp_obj`.
  dsimp only [Functor.comp_obj] at H
  rw [Category.comp_id] at H
  -- Precomposing with `e.hom` and with `e.inv` are inverse to each other.
  have hinv (u : Iic s) :
      (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s u).inv)).app G ≫
        (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s u).hom)).app G = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← sheafCompose_comp, ← pre_map, Iso.hom_inv_id, pre_id,
      sheafCompose_id, NatTrans.id_app]
  have hhom (u : Iic s) :
      (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s u).hom)).app G ≫
        (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s u).inv)).app G = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← sheafCompose_comp, ← pre_map, Iso.inv_hom_id, pre_id,
      sheafCompose_id, NatTrans.id_app]
  have H' := congrArg (· ≫ (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
    (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t'))).inv.app G ≫
      (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t').inv)).app G) H
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, hhom, Category.comp_id] at H'
  rw [H', reassoc_of% hinv, Iso.inv_hom_id_app_assoc]


variable [Finite S] (I : Finset A) (t : Iic s)

/-- The isomorphism of condition 3 of the restricted orientation data at `I` and `t ≤ s`, pushed
forward to the closed stratum `Y_I^t` of `σ` along the homeomorphism
`φ = restrictRegStratumIicHomeomorph I s t` from the closed stratum `Y'` of `t` of the restricted
stratification. Write `R'` for the regular locus of `σ.restrictAtlas s` at `I`, `j' : Y' → R'`,
`ψ = restrictRegLocusHomeomorph I s : R' ≃ Y_I^s`, `ι : Y_I^t → Y_I^s` and `j_s`, `j_t` for the
inclusions of `Y_I^s`, `Y_I^t` in `X_I^reg`. It is the composite of

* the twist by `k ⊗ (o_t ⊗ o_s^∨)` moved past `φ_*` (`TopCat.Sheaf.pushforwardSheafComposeIso`);
* inside the twist: the base change isomorphism `φ_* j'^* ≅ ι^* ψ_*` of the square
  `ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph`, the transport
  `restrictRegLocusOrientationSheafIso` of orientation sheaves, the inverse of `ι^*` of
  `o.normalIso I s`, the twist by `k ⊗ o_s` moved past `ι^*`
  (`TopCat.Sheaf.pullbackSheafComposeIso`) and `ι^* j_s^* ≅ j_t^*`;
* the currying `Sheaf.sheafComposeIhomTensorIso` of the two twists, and the twist by
  `restrictLineBaseChangeIso : (k ⊗ o_s) ⊗ (k ⊗ (o_t ⊗ o_s^∨)) ≅ k ⊗ o_t`;
* `o.normalIso I t` and the inverse of the transport `restrictRegStratumIicOrientationSheafIso`. -/
def restrictNormalPushforwardIso :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom).obj
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            ((σ.restrictCellLikeStratification s).regStratumIic I t)))).obj
          (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))))) ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom).obj
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf k) :=
  letI := (σ.restrictAtlas s).regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace I
  (TopCat.Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (σ.restrictRegStratumIicHomeomorph I s t)).hom _).symm ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).mapIso
      (((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (σ.restrictRegLocusHomeomorph I s))
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (σ.restrictRegStratumIicHomeomorph I s t))
          (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph I s t)).app
          _).symm ≪≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).mapIso
          (σ.restrictRegLocusOrientationSheafIso k I s ≪≫ (o.normalIso I s).symm) ≪≫
        (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).app _ ≪≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).mapIso
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))
            (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
            (h := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
            -- Both sides are `x ↦ x.1` on `Y_I^t`.
            rfl).app _)) ≪≫
    (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
      (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).symm.app _ ≪≫
    (sheafComposeMapIso _ (internalHom.mapIso (o.restrictLineBaseChangeIso s t).op)).symm.app _ ≪≫
    o.normalIso I t ≪≫ (σ.restrictRegStratumIicOrientationSheafIso k I s t).symm

theorem restrictNormalPushforwardIso_def :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    o.restrictNormalPushforwardIso s I t =
      (TopCat.Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (σ.restrictRegStratumIicHomeomorph I s t)).hom _).symm ≪≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).mapIso
          (((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
              (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
                (σ.restrictRegLocusHomeomorph I s))
              (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
                (σ.restrictRegStratumIicHomeomorph I s t))
              (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph I s t)).app
              _).symm ≪≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).mapIso
              (σ.restrictRegLocusOrientationSheafIso k I s ≪≫ (o.normalIso I s).symm) ≪≫
            (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
              (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).app _ ≪≫
            (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).mapIso
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom (ContinuousMap.inclusion
                  (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))
                (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
                (h := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
            -- Both sides are `x ↦ x.1` on `Y_I^t`.
            rfl).app _)) ≪≫
        (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
          (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).symm.app _ ≪≫
        (sheafComposeMapIso _
          (internalHom.mapIso (o.restrictLineBaseChangeIso s t).op)).symm.app _ ≪≫
        o.normalIso I t ≪≫ (σ.restrictRegStratumIicOrientationSheafIso k I s t).symm :=
  (rfl)

/-- The morphism of `restrictNormalPushforwardIso`, as the composite of the morphisms of its
steps, with the twist by `restrictLineBaseChangeIso` written as the precomposition with its
inverse. -/
theorem restrictNormalPushforwardIso_hom :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    (o.restrictNormalPushforwardIso s I t).hom =
      (TopCat.Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (σ.restrictRegStratumIicHomeomorph I s t)).hom _).inv ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
          ((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
              (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
                (σ.restrictRegLocusHomeomorph I s))
              (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
                (σ.restrictRegStratumIicHomeomorph I s t))
              (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph I s t)).inv.app
              _ ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).map
              ((σ.restrictRegLocusOrientationSheafIso k I s).hom ≫ (o.normalIso I s).inv) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
              (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).hom.app _ ≫
            (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom (ContinuousMap.inclusion
                  (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))
                (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
                (h := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
                (by ext; rfl)).hom.app _)) ≫
        (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
          (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).inv.app _ ≫
        (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t).inv)).app _ ≫
        (o.normalIso I t).hom ≫ (σ.restrictRegStratumIicOrientationSheafIso k I s t).inv :=
  by
  rw [restrictNormalPushforwardIso_def]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc, Functor.map_comp]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  erw [Iso.app_hom, Iso.symm_hom, Sheaf.sheafComposeMapIso_internalHom_mapIso_op_inv]
  rfl

/-- **Condition 3 of the restricted orientation data.** For `t ≤ s`, the isomorphism of sheaves of
`k`-modules on the closed stratum `Y'` of `t` of the restricted stratification
`σ.restrictCellLikeStratification s`, from `Hom(k ⊗ (o_t ⊗ o_s^∨), j'^* o_(R'))`, for the
regular locus `R'` of `σ.restrictAtlas s` at `I` and the inclusion `j' : Y' → R'`, to the
orientation sheaf of `Y'`. It is the isomorphism whose pushforward along the homeomorphism
`restrictRegStratumIicHomeomorph I s t` is `restrictNormalPushforwardIso`
(`pushforward_mapIso_restrictNormalIso`). -/
def restrictNormalIso :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            ((σ.restrictCellLikeStratification s).regStratumIic I t)))).obj
          (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I)))) ≅
      ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
        t).orientationSheaf k :=
  (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (σ.restrictRegStratumIicHomeomorph I s t)).hom).preimageIso
    (o.restrictNormalPushforwardIso s I t)

theorem restrictNormalIso_def :
    o.restrictNormalIso s I t =
      (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom).preimageIso
        (o.restrictNormalPushforwardIso s I t) :=
  (rfl)

/-- The pushforward of `restrictNormalIso` along `restrictRegStratumIicHomeomorph I s t` is
`restrictNormalPushforwardIso`. -/
theorem pushforward_mapIso_restrictNormalIso :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (σ.restrictRegStratumIicHomeomorph I s t)).hom).mapIso (o.restrictNormalIso s I t) =
      o.restrictNormalPushforwardIso s I t :=
  Iso.ext <| by
    simp [restrictNormalIso_def]

/-- The coherence of the transports in `restrictNormalIso_coboundary`, for any sheaf `G` on the
regular locus `R'` of `σ.restrictAtlas s` at `I`, any sheaf `F` on `X_I^reg` and any morphism
`θ : ψ_* G ⟶ Hom(k ⊗ o_s, j_s^* F)` on `Y_I^s`, where `ψ = restrictRegLocusHomeomorph I s`. On
the left, the steps of `restrictNormalPushforwardIso_hom` at `t` with `θ` in place of the
transport of orientation sheaves and `(o.normalIso I s).inv`, then the precomposition with the
restricted coboundary, the uncurrying at `t'` and the transports of `ι^*` for the inclusion
`ι : Y_I^t → Y_I^t'`. On the right, the precomposition with the restricted coboundary and the
transports of the restricted stratification, pushed forward to `Y_I^t`, and the pullback along `ι`
of the same steps at `t'`. -/
private theorem restrictNormalIso_coboundary_aux {t t' : Iic s} (htt' : t < t')
    (hdim : dim t' = dim t + 1)
    (G : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of ((σ.restrictAtlas s).regLocus I)))
    (F : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (𝒜.regLocus I)))
    {H : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (σ.regStratumIic I s))}
    (θ₁ : (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegLocusHomeomorph I s)).hom).obj G ⟶ H)
    (θ₂ : H ⟶ (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))).obj F)) :
    (TopCat.Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom _).inv ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        ((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
            (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
              (σ.restrictRegLocusHomeomorph I s))
            (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
              (σ.restrictRegStratumIicHomeomorph I s t))
            (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph I s t)).inv.app G) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).map θ₁) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).map θ₂) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))).hom.app _) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))
            (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
            (h := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
            (by ext; rfl)).hom.app F)) ≫
      (sheafCompose_map _ (pre (ModuleCat.ofHom
        ((o.restrictCoboundary s htt' hdim).inv.hom.baseChange k)))).app _ ≫
      (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
        (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t'))).inv.app _ ≫
      (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t').inv)).app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line t')))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
              (Subtype.coe_lt_coe.2 htt').le)))
          (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t')))
          (by ext; simp)).app F).inv ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line t')))
        (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_lt_coe.2 htt').le)))).inv.app _ =
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom).map
      ((sheafCompose_map _ (pre (ModuleCat.ofHom
        ((o.restrictCoboundary s htt' hdim).inv.hom.baseChange k)))).app _) ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom).map
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic
              (σ := σ.restrictCellLikeStratification s) (I := I) htt'.le)))
          (g := ofHom (ContinuousMap.subtypeVal
            ((σ.restrictCellLikeStratification s).regStratumIic I t')))
          (by ext; simp)).app G).inv) ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom).map
      ((TopCat.Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))
          (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic
              (σ := σ.restrictCellLikeStratification s) (I := I) htt'.le)))).inv.app _) ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t'))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
        (f' := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
        (f := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
          (I := I) (Subtype.coe_le_coe.2 htt'.le))))
        (σ.ofHom_inclusion_comp_restrictRegStratumIicHomeomorph I s htt'.le)).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_le_coe.2 htt'.le))))).map
        (TopCat.Sheaf.pushforwardSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (σ.restrictRegStratumIicHomeomorph I s t')).hom _).inv ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_le_coe.2 htt'.le))))).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))).map
          ((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
              (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
                (σ.restrictRegLocusHomeomorph I s))
              (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
                (σ.restrictRegStratumIicHomeomorph I s t'))
              (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph I s t')).inv.app
              G)) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_le_coe.2 htt'.le))))).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))).map
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t'.property)))).map θ₁)) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_le_coe.2 htt'.le))))).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))).map
          ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
            (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t'.property)))).map θ₂)) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_le_coe.2 htt'.le))))).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))).map
          ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t'.property)))).hom.app _)) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_le_coe.2 htt'.le))))).map
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))).map
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t'.property)))
              (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
              (h := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t')))
              (by ext; rfl)).hom.app F))) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_le_coe.2 htt'.le))))).map
        ((Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
          (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t'))).inv.app _) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
            (Subtype.coe_le_coe.2 htt'.le))))).map
        ((sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t').inv)).app _) := by
  -- Move the precomposition with the restricted coboundary to the front on the left.
  have hpf := (TopCat.Sheaf.sheafCompose_map_app_comp_pushforwardSheafComposeIso_hom
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (σ.restrictRegStratumIicHomeomorph I s t)).hom
    (pre (ModuleCat.ofHom ((o.restrictCoboundary s htt' hdim).inv.hom.baseChange k)))
    ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
      ((σ.restrictCellLikeStratification s).regStratumIic I t)))).obj G))
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hpf
  simp only [NatTrans.naturality_assoc (sheafCompose_map _
    (pre (ModuleCat.ofHom ((o.restrictCoboundary s htt' hdim).inv.hom.baseChange k))))]
  rw [reassoc_of% hpf]
  congr 1
  -- Move `pre` of the contraction at `t'` to the end on the left, and cancel it.
  rw [← NatTrans.naturality_assoc (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t').inv))]
  dsimp only [Functor.comp_obj]
  -- `rw` does not see through the two forms `↥(TopCat.of _)` and `↥_` of the closed stratum.
  erw [← TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app
    (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
      (Subtype.coe_lt_coe.2 htt').le)))
    (pre (o.restrictLineBaseChangeIso s t').inv)
    ((Sheaf.pullback (ModuleCat.{u} k)
      (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t')))).obj F)]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  -- Move the uncurrying at `t'` to the end on the left, and cancel it.
  have hcur := TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app
    (L₁ := ModuleCat.of k (k ⊗[ℤ] o.line s)) (L₂ := ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t'))
    (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
      (Subtype.coe_lt_coe.2 htt').le)))
    (𝟙 _) ((Sheaf.pullback (ModuleCat.{u} k)
      (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t')))).obj F)
  simp only [sheafCompose_id, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    at hcur
  erw [Category.id_comp] at hcur
  rw [← IsIso.eq_comp_inv, Category.assoc, ← IsIso.inv_comp_eq] at hcur
  simp only [← Functor.map_inv, ← Iso.app_hom, IsIso.Iso.inv_hom, Iso.app_inv] at hcur
  rw [← NatTrans.naturality_assoc (Sheaf.sheafComposeIhomTensorIso
    (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t'))).inv]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  erw [hcur]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  -- Pull back `θ₂` and the inner transports along `ι_ts = ι_tt' ≫ ι_t's` in two steps.
  have hM := TopCat.Sheaf.pullback_map_comp_pullbackSheafComposeIso_hom_app_comp_of_comp_eq
    (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
    (a := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := I)
      (Subtype.coe_lt_coe.2 htt').le)))
    (b := ofHom (ContinuousMap.inclusion
      (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t'.property)))
    (c := ofHom (ContinuousMap.inclusion
      (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))
    (by ext; simp) (j := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
    (jV := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t')))
    (jW := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t))) (by ext; rfl) (by ext; rfl)
    (by ext; simp) F θ₂
  simp only [Iso.app_inv]
  simp only [← (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))).map_comp_assoc]
  rw [hM, TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc]
  -- What is left is the pasting of the base change squares of the closed strata of `t` and `t'`.
  exact TopCat.Sheaf.pushforwardSheafComposeIso_inv_comp_sheafCompose_map_comp_pullback_map_comp
    _ _ _ _ _ _ _ _ _ G _ _ _ _

/-- **Compatibility of the restricted condition 3 with the coboundaries.** For `t < t'` in `Iic s`
with `dim t' = dim t + 1`, `restrictNormalIso s I t` is `(-1)^(∑ α ∈ I, dim E_α)` times the
precomposition with the inverse of `restrictCoboundary s htt' hdim`, followed by the pullback of
`restrictNormalIso s I t'` to the closed stratum of `t` and the boundary map of the restricted
stratification: the field `normalIso_coboundary` for the restricted data. -/
theorem restrictNormalIso_coboundary {t t' : Iic s} (htt' : t < t')
    (hdim : dim t' = dim t + 1) :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (o.restrictNormalIso s I t).hom =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) •
        ((sheafCompose_map _ (pre (ModuleCat.ofHom
            ((o.restrictCoboundary s htt' hdim).inv.hom.baseChange k)))).app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic
                  (σ := σ.restrictCellLikeStratification s) (I := I) htt'.le)))
              (g := ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic I t')))
              (by ext; simp)).app _).inv ≫
          (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t')))
              (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic
                  (σ := σ.restrictCellLikeStratification s) (I := I) htt'.le)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic
                (σ := σ.restrictCellLikeStratification s) (I := I) htt'.le)))).map
            (o.restrictNormalIso s I t').hom ≫
          (σ.restrictCellLikeStratification s).regStratumBoundaryMap I k htt' hdim) := by
  let := (σ.restrictAtlas s).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  apply (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (σ.restrictRegStratumIicHomeomorph I s t)).hom).map_injective
  rw [← cancel_mono (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom,
    ← Functor.mapIso_hom, pushforward_mapIso_restrictNormalIso, Functor.map_zsmul,
    Preadditive.zsmul_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [σ.pushforward_map_regStratumBoundaryMap_restrictCellLikeStratification k I s htt' hdim]
  have hBC := (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t'))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
    (f' := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
    (f := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
      (I := I) (Subtype.coe_le_coe.2 htt'.le))))
    (σ.ofHom_inclusion_comp_restrictRegStratumIicHomeomorph I s htt'.le)).inv.naturality
      (o.restrictNormalIso s I t').hom
  simp only [Functor.comp_map] at hBC
  rw [reassoc_of% hBC, ← Functor.map_comp_assoc, ← Functor.mapIso_hom (F := Sheaf.pushforward _ _),
    pushforward_mapIso_restrictNormalIso, restrictNormalPushforwardIso_hom,
    restrictNormalPushforwardIso_hom]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [o.normalIso_coboundary I (Subtype.coe_lt_coe.2 htt') hdim]
  simp only [Preadditive.comp_zsmul]
  congr 1
  rw [← Functor.map_comp_assoc (Sheaf.pullback _ _)
    (σ.restrictRegStratumIicOrientationSheafIso k I s t').inv, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [← Category.assoc]
  congr 2
  simp only [Category.assoc]
  rw [o.sheafComposeIhomTensorIso_inv_app_comp_pre_restrictLineBaseChangeIso_inv_comp_pre_assoc s
    _ htt' hdim]
  exact o.restrictNormalIso_coboundary_aux s I htt' hdim _ _
    (σ.restrictRegLocusOrientationSheafIso k I s).hom (o.normalIso I s).inv

open EquivariantStructure in
/-- **Condition 3 of the restricted orientation data is `Γ_I`-equivariant.** For `t ≤ s`, the
isomorphism `restrictNormalIso s I t`, read in the orientation sheaf of the closed stratum `Y'` of
`t` of `σ.restrictCellLikeStratification s` through
`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`, is a morphism of equivariant sheaves: from
the restriction to `Y'` of the equivariant structure of the orientation sheaf of the regular locus
of `σ.restrictAtlas s` at `I`, twisted by `k ⊗ (o_t ⊗ o_s^∨)` with the trivial action, to the
equivariant structure of the orientation sheaf of `Y'` for the action of `Γ_I` restricted from
that regular locus. This is the field `normalIso_isHom` for the restricted data. -/
theorem isHom_restrictNormalIso_hom :
    letI := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
      t).chartedSpace
    EquivariantStructure.IsHom
      ((((σ.restrictAtlas s).regLocusOrientationSheafEquivariantStructure k I).restrict
          ((σ.restrictCellLikeStratification s).regStratumIic I t)
          ((σ.restrictCellLikeStratification s).mapsTo_regLocusAct_regStratumIic I t)).twist
        (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.restrictLine s t)))
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of ((σ.restrictAtlas s).regLocus I))
          ((σ.restrictAtlas s).regLocusAct I)
          ((σ.restrictCellLikeStratification s).regStratumIic I t)
          ((σ.restrictCellLikeStratification s).mapsTo_regLocusAct_regStratumIic I t)))
      ((o.restrictNormalIso s I t).hom ≫
        eqToHom (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf_def k)) := by
  let := (σ.restrictAtlas s).regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  let := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
      t).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  -- the inclusion `ι : Y_I^t → Y_I^s` is equivariant
  have hι : ∀ (g : (α : I) → Γ α) y,
      ofHom (ContinuousMap.inclusion
        (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property))
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I t)
          (σ.mapsTo_regLocusAct_regStratumIic I t) g y) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I s)
          (σ.mapsTo_regLocusAct_regStratumIic I s) g
        (ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)) y) :=
    fun g y ↦ by
      simpa only [MonoidHom.comp_id] using
        _root_.TopCat.restrictAction_comp_apply_of_comm (π := MonoidHom.id _) (p := 𝟙 _)
          (fun _ _ ↦ rfl) (σ.mapsTo_regLocusAct_regStratumIic I t)
          (σ.mapsTo_regLocusAct_regStratumIic I s) rfl g y
  refine IsHom.of_pushforward (H := TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
    (σ.restrictRegStratumIicHomeomorph I s t))
    (σ.restrictRegStratumIicHomeomorph_restrictAction I s t) ?_
  set e' := (σ.restrictAtlas s).regLocusOrientationSheafEquivariantStructure k I
  set eX := 𝒜.regLocusOrientationSheafEquivariantStructure k I
  have hY' := (σ.restrictCellLikeStratification s).mapsTo_regLocusAct_regStratumIic I t
  have hYs := σ.mapsTo_regLocusAct_regStratumIic I s
  have hYt := σ.mapsTo_regLocusAct_regStratumIic I t
  have hΦ := σ.restrictRegStratumIicHomeomorph_restrictAction I s t
  have hΨ := σ.restrictRegLocusHomeomorph_regLocusAct I s
  -- the steps of `restrictNormalPushforwardIso`
  have h1 := IsHom.pushforwardSheafComposeIso_inv_twist
    (e'.restrict ((σ.restrictCellLikeStratification s).regStratumIic I t) hY')
    (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.restrictLine s t))
    (j := (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (σ.restrictRegStratumIicHomeomorph I s t)).hom) hΦ
  have h2 : IsHom
      ((e'.restrict ((σ.restrictCellLikeStratification s).regStratumIic I t) hY').pushforward
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegStratumIicHomeomorph I s t)).hom hΦ)
      ((e'.pushforward (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.restrictRegLocusHomeomorph I s)).hom hΨ).pullback _ hι)
      ((TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (σ.restrictRegLocusHomeomorph I s))
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (σ.restrictRegStratumIicHomeomorph I s t))
          (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph I s t)).inv.app _) := by
    rw [EquivariantStructure.restrict_def]
    refine IsHom.inv (φ := (TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (σ.restrictRegLocusHomeomorph I s))
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (σ.restrictRegStratumIicHomeomorph I s t))
          (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph I s t)).app _) ?_
    rw [Iso.app_hom, TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom]
    exact IsHom.pullbackPushforwardBaseChange_app _ _ _ _ _ _
  have h3 := ((σ.isHom_restrictRegLocusOrientationSheafIso_hom k I s).comp
    (IsHom.inv (φ := o.normalIso I s ≪≫
      eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k))
      (by rw [Iso.trans_hom, eqToIso.hom]; exact o.normalIso_isHom I s))).pullback _ hι
  have h4 := IsHom.pullbackSheafComposeIso_hom_app_twist (eX.restrict _ hYs)
    (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line s)) hι
  have h5 : IsHom ((eX.restrict _ hYs).pullback _ hι) (eX.restrict _ hYt)
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
            (f := ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))
            (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
            (h := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t))) rfl).hom.app _) := by
    have h := IsHom.pullbackCompIsoOfEq_hom_app_of_eq (A := ModuleCat.{u} k) (e'' := eX)
      (π := MonoidHom.id _) (π' := MonoidHom.id _)
      (p := ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ) (I := I) t.property)))
      (p' := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
      (q := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))
      hι (ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus I)) _ _ hYs)
      (ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus I)) _ _ hYt) rfl
    simp only [MonoidHom.id_comp, comap_id] at h
    rw [EquivariantStructure.restrict_def, EquivariantStructure.restrict_def]
    exact h
  have h6 := IsHom.inv (φ := (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
      (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).app _)
    (isHom_twist_sheafComposeIhomTensorIso_hom_app (eX.restrict _ hYt)
      (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line s))
      (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.restrictLine s t)))
  have h7 : IsHom
      ((eX.restrict _ hYt).twist ((Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line s)).tprod
        (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.restrictLine s t))))
      ((eX.restrict _ hYt).twist (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line t)))
      ((sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t).inv)).app _) := by
    -- precomposition with the inverse of `restrictLineBaseChangeIso`, which intertwines the
    -- trivial actions
    exact isHom_twist_sheafCompose_map_pre_app (eX.restrict _ hYt)
      ((o.restrictLineBaseChangeIso s t).inv.hom.intertwiningMap_of_isIntertwiningMap _ _
        fun g v ↦ by
          rw [Representation.trivial_tprod_trivial, Representation.trivial_apply]
          exact (Representation.trivial_apply ..).symm)
  have h8 := o.normalIso_isHom I t
  have h9 := IsHom.inv (φ := (TopCat.Sheaf.pushforward _ (TopCat.isoOfHomeo
          (X := TopCat.of ((σ.restrictCellLikeStratification s).regStratumIic I t))
          (Y := TopCat.of (σ.regStratumIic I t))
          (σ.restrictRegStratumIicHomeomorph I s t)).hom).mapIso
          (eqToIso (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
            t).orientationSheaf_def k).symm) ≪≫
        σ.restrictRegStratumIicOrientationSheafIso k I s t ≪≫
        eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_def k))
    (by
      rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, eqToIso.hom]
      exact σ.isHom_restrictRegStratumIicOrientationSheafIso_hom k I s t)
  have key := h1.comp ((((h2.comp (h3.comp (h4.comp (h5.twist _)))).twist _).comp
    (h6.comp (h7.comp (h8.comp h9)))))
  convert key using 1
  rw [Functor.map_comp, ← Functor.mapIso_hom, pushforward_mapIso_restrictNormalIso,
    restrictNormalPushforwardIso_hom]
  simp only [Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv, Iso.app_inv, Category.assoc,
    Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Restrict

section RestrictFootprintMap

/-! ### The footprint maps of the restricted data, transported to `σ` -/

variable {σ k} (o : σ.Orientation k) (s : S) [Finite S] {I J : Finset A} (h : I ⊆ J) (t : Iic s)

/-- **The left side of the compatibility of the restricted data with the footprint maps, moved to
`σ`.** For `I ⊆ J` and `t ≤ s`, write `φ_I`, `φ_J` for the homeomorphisms
`restrictRegStratumIicHomeomorph I s t`, `restrictRegStratumIicHomeomorph J s t` of the closed
strata `Y'_I`, `Y'_J` of `t` of the restricted stratification with `Y_I^t`, `Y_J^t`, and
`φ_C = restrictRegStratumSliceHomeomorph h s t` for that of the slice `C' = Y'_J ↓∩ C'_IJ` of the
restricted atlas with `C = Y_J^t ↓∩ C_IJ`; let `i'`, `i` be the inclusions of `C'` and `C` in
`Y'_J` and `Y_J^t`, `ψ'`, `ψ` their footprint maps to `Y'_I` and `Y_I^t`,
`L = k ⊗ (o_t ⊗ o_s^∨)` and `Λ = k ⊗ o(E_(J∖I))`.

The left side of `normalIso_footprintMap` for the restricted data is the twist by `Λ` of the move
of `Hom(L, -)` past `i'^*` followed by `i'^*` of `o.restrictNormalIso s J t`, and then the slice
comparison of the restricted stratification. Its pushforward along `φ_C`, followed by the inverse
base change isomorphism `(φ_C)_* ψ'^* ≅ ψ^* (φ_I)_*` of the square of the footprint maps and by
`ψ^*` of `restrictRegStratumIicOrientationSheafIso k I s t`, is the move of the twist by `Λ` past
`(φ_C)_*`; then the twist by `Λ` of the pushforward along `φ_C` of the move of `Hom(L, -)` past
`i'^*`, of the inverse base change isomorphism `(φ_C)_* i'^* ≅ i^* (φ_J)_*` of the square of the
inclusions, and of `i^*` of `o.restrictNormalPushforwardIso s J t` followed by
`restrictRegStratumIicOrientationSheafIso k J s t`; and last the slice comparison
`σ.regStratumSliceNormalOrientationIso k h t`. -/
theorem pushforward_map_restrictNormalIso_comp_regStratumSliceNormalOrientationIso_hom :
    letI := (σ.restrictAtlas s).regLocusChartedSpace J
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
        ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
              (ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                  (σ.restrictAtlas s).regLocusSlice h)))).inv.app _ ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                  (σ.restrictAtlas s).regLocusSlice h)))).map
              (o.restrictNormalIso s J t).hom) ≫
          ((σ.restrictCellLikeStratification s).regStratumSliceNormalOrientationIso k h t).hom) ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
        (f' := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
          ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h
            t)))
        (f := ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
        (congrArg ofHom
          (σ.regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph h s
            t).symm)).inv.app
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom =
    (Sheaf.pushforwardSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
        _).inv ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
            (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
            ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
              (ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                  (σ.restrictAtlas s).regLocusSlice h)))).inv.app _) ≫
          (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
            (f' := ofHom (ContinuousMap.subtypeVal
              ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                (σ.restrictAtlas s).regLocusSlice h)))
            (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))
            (congrArg ofHom
              (σ.subtypeVal_comp_restrictRegStratumSliceHomeomorph h s t).symm)).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).map
            ((o.restrictNormalPushforwardIso s J t).hom ≫
              (σ.restrictRegStratumIicOrientationSheafIso k J s t).hom)) ≫
      (σ.regStratumSliceNormalOrientationIso k h t).hom := by
  -- the slice comparison of the restricted stratification, moved to `σ`
  rw [Functor.map_comp, Category.assoc,
    pushforward_map_regStratumSliceNormalOrientationIso_restrictCellLikeStratification_hom,
    Iso.eq_inv_comp, ← Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc,
    Iso.hom_inv_id_assoc]
  -- move `i'^*` of `o.restrictNormalIso s J t` past the base change isomorphism of the square of
  -- the inclusions, where its pushforward along `φ_J` is `o.restrictNormalPushforwardIso s J t`
  have hBC := (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
    (f' := ofHom (ContinuousMap.subtypeVal
      ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
        (σ.restrictAtlas s).regLocusSlice h)))
    (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))
    (congrArg ofHom
      (σ.subtypeVal_comp_restrictRegStratumSliceHomeomorph h s t).symm)).inv.naturality
    (o.restrictNormalIso s J t).hom
  simp only [Functor.comp_map] at hBC
  have hΛ := (sheafCompose _ (ihom (ModuleCat.of k
    (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).congr_map hBC
  simp only [Functor.map_comp] at hΛ
  rw [← o.pushforward_mapIso_restrictNormalIso s J t, Functor.mapIso_hom]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hΛ]

/-- **The outer layers of the right side of the compatibility of the restricted data with the
footprint maps, moved to `σ`.** For `I ⊆ J` and `t ≤ s`, write `C'`, `C`, `φ_C`, `φ_I`, `ψ'`, `ψ`
as in `pushforward_map_restrictNormalIso_comp_regStratumSliceNormalOrientationIso_hom`,
`L = k ⊗ (o_t ⊗ o_s^∨)`, `Λ = k ⊗ o(E_(J∖I))`, `G' = j'^* o_(R'_I)` for the inclusion `j'` of the
closed stratum `Y'_I` of `t` in the regular locus `R'_I` of `σ.restrictAtlas s`, and let `F'` be
any sheaf on `C'` and `N : Hom(Λ, F') ⟶ ψ'^* G'` any morphism.

The swap `Hom(Λ, Hom(L, F')) ≅ Hom(L, Hom(Λ, F'))`, followed by `Hom(L, -)` of `N`, the move of
`Hom(L, -)` past `ψ'^*` and `ψ'^*` of `o.restrictNormalIso s I t`, pushed forward along `φ_C`
and followed by the inverse base change isomorphism `(φ_C)_* ψ'^* ≅ ψ^* (φ_I)_*` of the square of
the footprint maps and by `ψ^*` of `restrictRegStratumIicOrientationSheafIso k I s t`, is: the
moves of `Hom(Λ, -)` and of `Hom(L, -)` past `(φ_C)_*`; the swap at `(φ_C)_* F'`; `Hom(L, -)` of
the move of `Hom(Λ, -)` past `(φ_C)_*`, the pushforward of `N` along `φ_C` and the inverse base
change isomorphism at `G'`; the move of `Hom(L, -)` past `ψ^*`; and `ψ^*` of the move of
`Hom(L, -)` past `(φ_I)_*`, of `o.restrictNormalPushforwardIso s I t` and of
`restrictRegStratumIicOrientationSheafIso k I s t`. -/
theorem pushforward_map_sheafComposeIhomCompIhomIso_hom_app_comp_restrictNormalIso_hom
    {F' : Sheaf (ModuleCat.{u} k) (of ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
      (σ.restrictAtlas s).regLocusSlice h))}
    (N : (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj F' ⟶
      letI := (σ.restrictAtlas s).regLocusChartedSpace I
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
          ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h
            t)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            ((σ.restrictCellLikeStratification s).regStratumIic I t)))).obj
          (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))))) :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
        ((Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
            (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app F' ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map N ≫
          (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
            (ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
              ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff
                h t)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint
              h ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff
                h t)))).map
            (o.restrictNormalIso s I t).hom) ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
        (f' := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
          ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h
            t)))
        (f := ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
        (congrArg ofHom
          (σ.regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph h s
            t).symm)).inv.app
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom =
    (Sheaf.pushforwardSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
        _).inv ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        (Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
          F').inv ≫
      (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
          (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
        ((Sheaf.pushforwardSheafComposeIso
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
            F').hom ≫
          (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
            (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map N ≫
          (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
            (f' := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
              ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff
                h t)))
            (f := ofHom (𝒜.regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
            (congrArg ofHom
              (σ.regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph h s
                t).symm)).inv.app _) ≫
      (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
        (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        ((Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
            (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t)).hom
            _).hom ≫
          (o.restrictNormalPushforwardIso s I t).hom ≫
          (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom) := by
  -- move `ψ'^*` of `o.restrictNormalIso s I t` past the inverse base change isomorphism, where
  -- its pushforward along `φ_I` is `o.restrictNormalPushforwardIso s I t`
  have hBC := (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
    (f' := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
      ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h t)))
    (f := ofHom (𝒜.regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
    (congrArg ofHom
      (σ.regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph h s
        t).symm)).inv.naturality (o.restrictNormalIso s I t).hom
  simp only [Functor.comp_map] at hBC
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    Category.assoc, reassoc_of% hBC, ← o.pushforward_mapIso_restrictNormalIso s I t,
    Functor.mapIso_hom]
  -- move `Hom(L, -)` past the inverse base change isomorphism, `(φ_C)_*` of `N` and the swap
  open TopCat.Sheaf in rw [reassoc_of%
    (
  pushforward_map_pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
      (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)) _ _)]
  have hN := Sheaf.pushforwardSheafComposeIso_hom_naturality
    (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom N
  have hS := Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_pushforwardSheafComposeIso_hom
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
    (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
    (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))) F'
  simp only [Functor.map_comp, Category.assoc]
  rw [Iso.eq_inv_comp, ← cancel_epi ((sheafCompose _ (ihom (ModuleCat.of k
    (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
      (Sheaf.pushforwardSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
        F').hom), Iso.hom_inv_id_map_assoc, ← reassoc_of% hS, ← reassoc_of% hN,
    Iso.hom_inv_id_assoc]

end RestrictFootprintMap

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

/-! ### The orientation data of the interval atlas -/

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type} [IsEmpty A] [DecidableEq A] (Γ : A → Type) [∀ α, Group (Γ α)]
  [∀ α, Finite (Γ α)] (E : A → Type) [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)] [∀ α, FiniteDimensional ℝ (E α)]
  (ρ : ∀ α, Representation ℝ (Γ α) (E α)) (k : Type) [CommRing k]

local notation "σI" => unitIntervalCellLikeStratification Γ E ρ

/-- Condition 3 of the interval atlas on its top stratum `univ`, with the line `ℤ`: the closed
stratum is the whole regular locus `[0, 1]`, so `Hom(k ⊗ ℤ, j^* o_[0,1])` is identified with
`j^* o_[0,1]` (`AlgebraTensorModule.rid`), and with the orientation sheaf of the closed stratum
along the open embedding `j`. -/
private noncomputable def unitIntervalTopNormalIso (I : Finset A) (s : Set Bool)
    (hs : s = univ) :
    letI := (unitIntervalAtlas Γ E ρ).regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] ModuleCat.of ℤ ℤ)))).obj
        ((Sheaf.pullback (ModuleCat.{0} k)
          (ofHom (ContinuousMap.subtypeVal ((σI).regStratumIic I s)))).obj
          (orientationSheaf k ((unitIntervalAtlas Γ E ρ).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((unitIntervalAtlas Γ E ρ).regLocusDim I)))) ≅
      ((σI).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  letI := (unitIntervalAtlas Γ E ρ).regLocusChartedSpace I
  letI := ((σI).isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  Sheaf.sheafComposeIhomIsoOfIsoUnit (AlgebraTensorModule.rid ℤ k k).toModuleIso _ ≪≫
    orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k (by
      subst hs
      rw [regLocusDim_def]
      simp [Finset.eq_empty_of_isEmpty I]) _ (by
      subst hs
      have : (σI).regStratumIic I univ = univ := eq_univ_of_forall fun _ ↦
        CellLikeStratification.mem_regStratumIic_iff.2 (subset_univ _)
      exact (this ▸ isOpen_univ : IsOpen _).isOpenEmbedding_subtypeVal.isLocalHomeomorph) ≪≫
    eqToIso (((σI).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k).symm

/-- Condition 3 of the interval atlas on an endpoint stratum `s < univ` of dimension `0`, read
off the top stratum: the precomposition with the identity coboundary of `ℤ`, the pullback of
`unitIntervalTopNormalIso` to the closed stratum of `s`, and the boundary map
`regStratumBoundaryMap`, as in `normalIso_coboundary`. -/
private noncomputable def unitIntervalBoundaryNormalMap (I : Finset A) {s : Set Bool}
    (hst : s < univ) (hdim : ((univ : Set Bool).ncard : ℤ) - 1 = (s.ncard : ℤ) - 1 + 1) :
    letI := (unitIntervalAtlas Γ E ρ).regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] ModuleCat.of ℤ ℤ)))).obj
        ((Sheaf.pullback (ModuleCat.{0} k)
          (ofHom (ContinuousMap.subtypeVal ((σI).regStratumIic I s)))).obj
          (orientationSheaf k ((unitIntervalAtlas Γ E ρ).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((unitIntervalAtlas Γ E ρ).regLocusDim I)))) ⟶
      ((σI).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  letI := (unitIntervalAtlas Γ E ρ).regLocusChartedSpace I
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] ModuleCat.of ℤ ℤ)))).map
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{0} k)
        (f := ofHom (ContinuousMap.inclusion
          (CellLikeStratification.regStratumIic_subset_regStratumIic (σ := σI) (I := I) hst.le)))
        (g := ofHom (ContinuousMap.subtypeVal ((σI).regStratumIic I univ)))
        (by ext; simp)).app _).inv ≫
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] ModuleCat.of ℤ ℤ)))
        (ofHom (ContinuousMap.inclusion
          (CellLikeStratification.regStratumIic_subset_regStratumIic (σ := σI) (I := I)
            hst.le)))).inv.app _ ≫
    (Sheaf.pullback (ModuleCat.{0} k) (ofHom (ContinuousMap.inclusion
        (CellLikeStratification.regStratumIic_subset_regStratumIic (σ := σI) (I := I)
          hst.le)))).map
      (unitIntervalTopNormalIso Γ E ρ k I univ rfl).hom ≫
    (σI).regStratumBoundaryMap I k hst hdim

/-- The map `unitIntervalBoundaryNormalMap` is an isomorphism: the closed stratum of an endpoint
has empty boundary, so its boundary map is one (`isIso_regStratumBoundaryMap`). -/
private theorem isIso_unitIntervalBoundaryNormalMap (I : Finset A) {s : Set Bool}
    (hst : s < univ) (hdim : ((univ : Set Bool).ncard : ℤ) - 1 = (s.ncard : ℤ) - 1 + 1) :
    IsIso (unitIntervalBoundaryNormalMap Γ E ρ k I hst hdim) := by
  have : IsIso ((σI).regStratumBoundaryMap I k hst hdim) := by
    apply CellLikeStratification.isIso_regStratumBoundaryMap
    have hs : s.ncard = 1 := by simp at hdim; omega
    obtain ⟨b, rfl⟩ := Set.ncard_eq_one.1 hs
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [CellLikeStratification.mem_regStratumIio_iff, stratum_unitIntervalCellLikeStratification]
      at hx
    exact (Set.ext_iff.1 (show unitIntervalStratum ⁻¹' Iio {b} = ∅ by
      cases b
      exacts [preimage_unitIntervalStratum_Iio_false, preimage_unitIntervalStratum_Iio_true])
      x.val).1 hx
  rw [unitIntervalBoundaryNormalMap]
  infer_instance

/-- A stratum of the interval atlas that is neither `univ` nor of dimension `0` is `∅`, whose
closed stratum is empty. -/
private theorem isEmpty_unitInterval_regStratumIic (I : Finset A) {s : Set Bool} (hs : s ≠ univ)
    (hdim : ¬ ((univ : Set Bool).ncard : ℤ) - 1 = (s.ncard : ℤ) - 1 + 1) :
    IsEmpty ((σI).regStratumIic I s) := by
  have h2 : s.ncard ≤ 2 := by
    simpa using Set.ncard_le_ncard (subset_univ s)
  have h1 : s.ncard ≠ 1 := by simp at hdim; omega
  have h0 : s.ncard ≠ 2 := fun h ↦ hs (Set.eq_of_subset_of_ncard_le (subset_univ s) (by simp [h]))
  obtain rfl : s = ∅ := (Set.ncard_eq_zero (s := s)).1 (by omega)
  refine ⟨fun x ↦ ?_⟩
  have := x.property
  rw [CellLikeStratification.mem_regStratumIic_iff, stratum_unitIntervalCellLikeStratification]
    at this
  exact (Set.ext_iff.1 preimage_unitIntervalStratum_Iic_empty x.val.val).1 this

/-- **The orientation data of the interval atlas** `unitIntervalCellLikeStratification`, over a
commutative ring `k`: every line is `ℤ` and every coboundary the identity. Condition 3 on the top
stratum identifies `Hom(k ⊗ ℤ, j^* o_[0,1])` with the orientation sheaf of `[0, 1]`; on the two
endpoints it is read off the top stratum through the boundary maps, so that `normalIso_coboundary`
holds by construction (the sign is `1`, as the index set is empty); on the empty stratum it is the
unique isomorphism of sheaves on the empty space. -/
noncomputable def unitIntervalOrientation : (σI).Orientation k where
  line _ := ModuleCat.of ℤ ℤ
  coboundary _ _ := Iso.refl _
  normalIso I s :=
    if hs : s = univ then unitIntervalTopNormalIso Γ E ρ k I s hs
    else if hdim : ((univ : Set Bool).ncard : ℤ) - 1 = (s.ncard : ℤ) - 1 + 1 then
      haveI := isIso_unitIntervalBoundaryNormalMap Γ E ρ k I (ssubset_univ_iff.2 hs) hdim
      asIso (unitIntervalBoundaryNormalMap Γ E ρ k I (ssubset_univ_iff.2 hs) hdim)
    else
      haveI := isEmpty_unitInterval_regStratumIic Γ E ρ I hs hdim
      (TopCat.Sheaf.isTerminalOfIsEmpty _).uniqueUpToIso (TopCat.Sheaf.isTerminalOfIsEmpty _)
  normalIso_isHom I s := by
    have : IsEmpty I := ⟨fun α ↦ isEmptyElim α.val⟩
    exact EquivariantStructure.isHom_of_subsingleton _ _ _
  normalIso_footprintMap {I J} h s := by
    obtain rfl := Finset.eq_empty_of_isEmpty I
    obtain rfl := Finset.eq_empty_of_isEmpty J
    obtain rfl : h = subset_refl _ := rfl
    -- Open: the compatibility at `∅ ⊆ ∅` holds for any morphism in place of `normalIso ∅ s`,
    -- by `regStratumSliceNormalOrientationIso_self` and `regLocusSliceNormalOrientationIso_self`.
    sorry
  normalIso_coboundary I s t hst hdim := by
    by_cases hY : IsEmpty ((σI).regStratumIic I s)
    · exact TopCat.Sheaf.hom_ext_of_isEmpty _ _
    have hs : s ≠ univ := (hst.trans_le (subset_univ t)).ne
    have hsd : ((univ : Set Bool).ncard : ℤ) - 1 = (s.ncard : ℤ) - 1 + 1 := by
      by_contra hsd
      exact hY (isEmpty_unitInterval_regStratumIic Γ E ρ I hs hsd)
    obtain rfl : t = univ := by
      refine Set.eq_of_subset_of_ncard_le (subset_univ t) ?_
      omega
    simp only [hs, hsd, ↓reduceDIte, asIso_hom]
    have : IsEmpty I := ⟨fun α ↦ isEmptyElim α.val⟩
    rw [Module.finrank_zero_of_subsingleton, pow_zero, one_smul, unitIntervalBoundaryNormalMap]
    simp only [Iso.refl_inv, ModuleCat.hom_id, LinearMap.baseChange_id, ModuleCat.ofHom_id,
      pre_id]
    simp

end TauCeti.ImplicitAtlasWithBoundary

end
