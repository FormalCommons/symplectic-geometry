/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.TopStratum
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Endomorphism
public import SymplecticGeometry.LinearAlgebra.TensorProduct.Basis
import SymplecticGeometry.CategoryTheory.Sites.Whiskering.ModuleCat
import SymplecticGeometry.Topology.LocallyConstant.Units
import SymplecticGeometry.LinearAlgebra.Basis.Int
import SymplecticGeometry.Topology.Sheaves.Equivariant.Endomorphism

/-!
# The signs of the top strata on the regular loci

Let `o : CellLikeStratification.Orientation σ k` be orientation data of a cell-like stratified
implicit atlas, over a commutative ring `k`, and `t` a stratum with `dim t = d`, the virtual
dimension. Write `F = j^* o_(X_I^reg)` for the inverse image of the orientation sheaf of the
regular locus along the inclusion `j : Y_I^t → X_I^reg` of the closed stratum, and `o_(Y_I^t)`
for the orientation sheaf of `Y_I^t`. A generator `b` of the rank-one line `o_t`, given as a basis
`b : Module.Basis Unit ℤ (o.line t)`, identifies `k ⊗ o_t` with `k` (`topLineIsoUnit`), hence the
twist `Hom(k ⊗ o_t, F)` with `F` by evaluation at `1 ⊗ b ()`. As `t` has full dimension,
`regStratumIicOrientationIso` identifies `F` with `o_(Y_I^t)`. Under these two identifications,
the isomorphism `o.normalIso I t : Hom(k ⊗ o_t, F) ≅ o_(Y_I^t)` of condition 3 becomes an
automorphism of `o_(Y_I^t)`, a sheaf that is locally constant with value `k`; so it is
multiplication by a locally constant function on `Y_I^t` with values in the units of `k`.

## Main definitions

* `Orientation.topLineIsoUnit o b`: the isomorphism `k ⊗ o_t ≅ k` of `k`-modules given by the
  generator `b ()`, sending `1 ⊗ b ()` to `1`.
* `Orientation.topLineSign o I hdim b`: the locally constant function on `Y_I^t` by which
  `o.normalIso I t` multiplies, read through the evaluation at `1 ⊗ b ()` and
  `regStratumIicOrientationIso`.

## Main results

* `Orientation.normalIso_hom_eq_topLineSign`: the characterizing property, `o.normalIso I t` is
  the evaluation at `1 ⊗ b ()`, followed by `regStratumIicOrientationIso` and the multiplication
  by `topLineSign`.
* `Orientation.isUnit_topLineSign_apply`: `topLineSign` takes its values in the units of `k`.
* `Orientation.topLineSign_of_apply_eq_neg`: the other generator, `-b ()`, gives `-topLineSign`.
* `Orientation.topLineSign_eq_or_eq_neg`: any two generators give the same function or opposite
  ones, as the generators of `o_t` are `± b ()`.
* `Orientation.isHom_topLineEnd`: the automorphism `topLineEnd` is `Γ_I`-equivariant, by the
  equivariance `normalIso_isHom` of condition 3, that of `regStratumIicOrientationIso`
  (`isHom_regStratumIicOrientationIso_hom`) and that of the evaluation at `1 ⊗ b ()`, as `Γ_I`
  acts trivially on `k ⊗ o_t`
  (`EquivariantStructure.isHom_twist_trivial_sheafComposeIhomIsoOfIsoUnit_hom_app`).
* `Orientation.topLineSign_restrictAction_apply`: `topLineSign` is invariant under the action of
  `Γ_I` on `Y_I^t`, as the coefficient function of an equivariant endomorphism is
  (`EquivariantStructure.IsHom.coeff_apply`).

The same construction for a boundary stratum of dimension `d - 1` needs the orientation data of
the boundary stratification, which is not here.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1–6.2 (the top
  strata and condition 3 of Definition 6.1.6, as used in the proof of Proposition 6.2.3).
-/

public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed TopCat SymplecticGeometry TensorProduct

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k] (o : σ.Orientation k) {t : S}

/-- The isomorphism `k ⊗ o_t ≅ k` of `k`-modules given by a generator `b ()` of the line `o_t`:
the coordinate in the basis `1 ⊗ b ()` of the scalar extension
(`Module.Basis.baseChangeEquivSelf`). -/
def topLineIsoUnit (b : Module.Basis Unit ℤ (o.line t)) :
    ModuleCat.of k (k ⊗[ℤ] o.line t) ≅ 𝟙_ (ModuleCat.{u} k) :=
  (b.baseChangeEquivSelf k).toModuleIso

theorem topLineIsoUnit_def (b : Module.Basis Unit ℤ (o.line t)) :
    o.topLineIsoUnit (k := k) b = (b.baseChangeEquivSelf k).toModuleIso :=
  (rfl)

/-- The inverse of `topLineIsoUnit` sends `c` to `c ⊗ b ()`. -/
@[simp]
theorem topLineIsoUnit_inv_apply (b : Module.Basis Unit ℤ (o.line t)) (c : k) :
    (o.topLineIsoUnit b).inv.hom c = c ⊗ₜ b () := by
  rw [topLineIsoUnit_def, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap]
  -- `exact`: `ModuleCat.of k (k ⊗[ℤ] o.line t)` takes the `ℤ`-module structure of `k` from its
  -- additive group, `Module.Basis.baseChange` from `Algebra ℤ k`; they agree only up to defeq.
  exact b.baseChangeEquivSelf_symm_apply k c

/-- `topLineIsoUnit` sends `c ⊗ b ()` to `c`. -/
@[simp]
theorem topLineIsoUnit_hom_apply_tmul (b : Module.Basis Unit ℤ (o.line t)) (c : k) :
    (o.topLineIsoUnit b).hom.hom (c ⊗ₜ b ()) = c := by
  simp [topLineIsoUnit_def]

/-- The other generator `-b ()` of `o_t` gives the opposite inverse of `topLineIsoUnit`. -/
theorem topLineIsoUnit_inv_of_apply_eq_neg {b b' : Module.Basis Unit ℤ (o.line t)}
    (h : b' () = -b ()) : (o.topLineIsoUnit (k := k) b').inv = -(o.topLineIsoUnit b).inv := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  rw [ModuleCat.hom_neg, LinearMap.neg_apply, topLineIsoUnit_inv_apply, topLineIsoUnit_inv_apply, h,
    TensorProduct.tmul_neg]

variable (I : Finset A) (hdim : dim t = d)

/-- The automorphism of the orientation sheaf `o_(Y_I^t)` of the closed stratum of a stratum `t`
of full dimension that `o.normalIso I t` gives, for a generator `b ()` of `o_t`: the inverse of
`regStratumIicOrientationIso : j^* o_(X_I^reg) ≅ o_(Y_I^t)`, then the inverse of the evaluation
`Hom(k ⊗ o_t, j^* o_(X_I^reg)) ≅ j^* o_(X_I^reg)` at `1 ⊗ b ()`, then `o.normalIso I t`. -/
def topLineEnd (b : Module.Basis Unit ℤ (o.line t)) :
    (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k ⟶
      (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k :=
  (σ.regStratumIicOrientationIso I k hdim).inv ≫
    ((Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit b)).app _).inv ≫
    (o.normalIso I t).hom

theorem topLineEnd_def (b : Module.Basis Unit ℤ (o.line t)) :
    o.topLineEnd I hdim b =
      (σ.regStratumIicOrientationIso I k hdim).inv ≫
        ((Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit b)).app _).inv ≫
        (o.normalIso I t).hom :=
  (rfl)

/-- **The sign of a top stratum on the regular locus.** For a stratum `t` of full dimension
`dim t = d` and a generator `b ()` of the line `o_t`, the locally constant function on the closed
stratum `Y_I^t` by which the isomorphism `o.normalIso I t` of condition 3 multiplies, once its
source `Hom(k ⊗ o_t, j^* o_(X_I^reg))` is identified with `j^* o_(X_I^reg)` by evaluation at
`1 ⊗ b ()` and its target `o_(Y_I^t)` with `j^* o_(X_I^reg)` by `regStratumIicOrientationIso`
(`normalIso_hom_eq_topLineSign`). Its values are units of `k` (`isUnit_topLineSign_apply`). -/
def topLineSign (b : Module.Basis Unit ℤ (o.line t)) :
    LocallyConstant (σ.regStratumIic I t) k :=
  ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_isLocallyConstant k).coeff
    (o.topLineEnd I hdim b)

theorem topLineSign_def (b : Module.Basis Unit ℤ (o.line t)) :
    o.topLineSign I hdim b =
      ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_isLocallyConstant k).coeff
        (o.topLineEnd I hdim b) :=
  (rfl)

/-- Multiplication by `topLineSign` is the automorphism `topLineEnd` of `o_(Y_I^t)`. -/
theorem locallyConstantSMulEnd_topLineSign (b : Module.Basis Unit ℤ (o.line t)) :
    ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k).locallyConstantSMulEnd
        (o.topLineSign I hdim b) = o.topLineEnd I hdim b :=
  Sheaf.IsLocallyConstantIn.locallyConstantSMulEnd_coeff _ _

/-- **The characterizing property of `topLineSign`.** The isomorphism `o.normalIso I t` of
condition 3 is the evaluation of `Hom(k ⊗ o_t, j^* o_(X_I^reg))` at `1 ⊗ b ()`, followed by
`regStratumIicOrientationIso : j^* o_(X_I^reg) ≅ o_(Y_I^t)` and the multiplication by
`topLineSign`. -/
theorem normalIso_hom_eq_topLineSign (b : Module.Basis Unit ℤ (o.line t)) :
    (o.normalIso I t).hom =
      ((Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit b)).app _).hom ≫
        (σ.regStratumIicOrientationIso I k hdim).hom ≫
        ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k).locallyConstantSMulEnd
          (o.topLineSign I hdim b) := by
  rw [locallyConstantSMulEnd_topLineSign, topLineEnd_def, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc]

/-- `topLineSign` is the only locally constant function with the characterizing property
`normalIso_hom_eq_topLineSign`. -/
theorem topLineSign_eq_iff (b : Module.Basis Unit ℤ (o.line t))
    (c : LocallyConstant (σ.regStratumIic I t) k) :
    o.topLineSign I hdim b = c ↔
      (o.normalIso I t).hom =
        ((Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit b)).app _).hom ≫
          (σ.regStratumIicOrientationIso I k hdim).hom ≫
          ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k).locallyConstantSMulEnd
            c := by
  rw [topLineSign_def, Sheaf.IsLocallyConstantIn.coeff_eq_iff, topLineEnd_def,
    eq_comm, Iso.inv_comp_eq, Iso.inv_comp_eq]

/-- `topLineEnd` is an isomorphism, as a composite of isomorphisms. -/
instance isIso_topLineEnd (b : Module.Basis Unit ℤ (o.line t)) : IsIso (o.topLineEnd I hdim b) := by
  rw [topLineEnd_def]
  infer_instance

/-- **`topLineSign` takes its values in the units of `k`.** -/
theorem isUnit_topLineSign_apply (b : Module.Basis Unit ℤ (o.line t)) (y : σ.regStratumIic I t) :
    IsUnit (o.topLineSign I hdim b y) := by
  rw [topLineSign_def]
  exact (Sheaf.IsLocallyConstantIn.isIso_iff_forall_isUnit_coeff _ _).1
    (o.isIso_topLineEnd I hdim b) y

/-- `topLineSign` is a unit of the ring of locally constant functions on `Y_I^t`. -/
theorem isUnit_topLineSign (b : Module.Basis Unit ℤ (o.line t)) :
    IsUnit (o.topLineSign I hdim b) :=
  LocallyConstant.isUnit_iff.2 (o.isUnit_topLineSign_apply I hdim b)

/-- **The change of generator.** The other generator `-b ()` of `o_t` changes `topLineSign` by
the sign `-1`. -/
theorem topLineSign_of_apply_eq_neg {b b' : Module.Basis Unit ℤ (o.line t)} (h : b' () = -b ()) :
    o.topLineSign I hdim b' = -o.topLineSign I hdim b := by
  rw [topLineSign_def, topLineSign_def, topLineEnd_def, topLineEnd_def, Iso.app_inv,
    Sheaf.sheafComposeIhomIsoOfIsoUnit_inv_app_of_inv_eq_neg
      (o.topLineIsoUnit_inv_of_apply_eq_neg h), Preadditive.neg_comp, Preadditive.comp_neg,
    Sheaf.IsLocallyConstantIn.coeff_neg, Iso.app_inv]

/-- **Any two generators give the same sign up to a global sign.** For two generators of `o_t`,
the functions `topLineSign` are equal or opposite. -/
theorem topLineSign_eq_or_eq_neg (b b' : Module.Basis Unit ℤ (o.line t)) :
    o.topLineSign I hdim b' = o.topLineSign I hdim b ∨
      o.topLineSign I hdim b' = -o.topLineSign I hdim b := by
  rcases b.apply_unit_eq_or_eq_neg b' with h | h
  · exact .inl (by rw [show b' = b from Module.Basis.eq_of_apply_eq fun _ ↦ h])
  · exact .inr (o.topLineSign_of_apply_eq_neg I hdim h)

/-- `topLineEnd` is `Γ_I`-equivariant, from the equivariant structure of the orientation sheaf of
`Y_I^t` for the action of `Γ_I` restricted to `Y_I^t` to itself, once that sheaf is identified
with `o_(Y_I^t)` through `orientationSheaf_def`. -/
theorem isHom_topLineEnd (b : Module.Basis Unit ℤ (o.line t)) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    EquivariantStructure.IsHom
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I t)
          (σ.mapsTo_regLocusAct_regStratumIic I t)))
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I t)
          (σ.mapsTo_regLocusAct_regStratumIic I t)))
      (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_def k).symm ≫
        o.topLineEnd I hdim b ≫
        eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_def k)) := by
  have h := ((σ.isHom_regStratumIicOrientationIso_hom I k hdim).inv
    (φ := σ.regStratumIicOrientationIso I k hdim ≪≫
      eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_def k))).comp
    (((EquivariantStructure.isHom_twist_trivial_sheafComposeIhomIsoOfIsoUnit_hom_app
      _ (o.topLineIsoUnit b)).inv
      (φ := (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit b)).app _)).comp
      (o.normalIso_isHom I t))
  convert h using 1
  rw [topLineEnd_def, Iso.trans_inv, eqToIso.inv, Iso.app_inv]
  simp only [Category.assoc]

/-- **`topLineSign` is `Γ_I`-invariant.** Its value at the image `γ • y` of a point `y` of the
closed stratum `Y_I^t` under an element `γ` of `Γ_I`, acting through the action of `Γ_I` on
`X_I^reg` restricted to `Y_I^t`, is its value at `y`. -/
theorem topLineSign_restrictAction_apply (b : Module.Basis Unit ℤ (o.line t))
    (γ : (α : I) → Γ α) (y : σ.regStratumIic I t) :
    o.topLineSign I hdim b
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I t)
          (σ.mapsTo_regLocusAct_regStratumIic I t) γ y) =
      o.topLineSign I hdim b y := by
  -- the equivariant structure lives on the orientation sheaf of `Y_I^t` as given by
  -- `orientationSheaf_def`, so the coefficient function is moved along that equality
  have key : ∀ (F' : (TopCat.of (σ.regStratumIic I t)).Sheaf (ModuleCat.{u} k))
      (h : (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k = F')
      (e : EquivariantStructure
        (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I t)
          (σ.mapsTo_regLocusAct_regStratumIic I t)) F'),
      EquivariantStructure.IsHom e e
        (eqToHom h.symm ≫ o.topLineEnd I hdim b ≫ eqToHom h) →
      o.topLineSign I hdim b
          (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
            (σ.regStratumIic I t) (σ.mapsTo_regLocusAct_regStratumIic I t) γ y) =
        o.topLineSign I hdim b y := by
    rintro F' rfl e he
    rw [eqToHom_refl, Category.id_comp, Category.comp_id] at he
    rw [topLineSign_def]
    exact he.coeff_apply _ γ y
  exact key _ _ _ (o.isHom_topLineEnd I hdim b)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation

end
