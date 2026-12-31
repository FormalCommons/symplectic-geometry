/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.TopStratum
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Endomorphism
public import SymplecticGeometry.Algebra.Category.ModuleCat.Basis
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.RegLocus
import SymplecticGeometry.CategoryTheory.Sites.Whiskering.ModuleCat
import SymplecticGeometry.Topology.LocallyConstant.Units
import SymplecticGeometry.LinearAlgebra.Basis.Int
import SymplecticGeometry.Topology.Sheaves.Equivariant.Endomorphism
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceTopStratum
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Pullback
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.IsoUnit
import SymplecticGeometry.Topology.Sheaves.Restrict.Basic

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
* `Orientation.topLineSign_comap_subtypeVal_eq_comap_regLocusSliceInterFootprint`: the
  compatibility with the footprint maps. For `I ⊆ J`, on the part `D = Y_J^t ↓∩ C_IJ` of the
  slice, `topLineSign` at `J`, read through the inclusion `D → Y_J^t`, is `topLineSign` at `I`,
  read through the footprint map `D → Y_I^t`; pointwise,
  `Orientation.topLineSign_apply_eq_topLineSign_regLocusSliceInterFootprint`. It comes from the
  field `normalIso_footprintMap` of the orientation data and the compatibility
  `sliceNormalOrientationIso_regStratumIicOrientationIso` of the slice comparisons with the
  orientation isomorphisms of the closed strata.

## On the deformation spaces

Let `S` be finite, so that the restricted atlas `σ.restrictAtlas t` on the closed stratum of `t`
is defined, and let `D = D_(I,J,B)` be one of its deformation spaces
(`TauCeti.ImplicitAtlas.Core.deformationSpace`). The point `x` of a point `(e, t', x)` of `D` is a
regular point of the restricted atlas at `J`
(`TauCeti.ImplicitAtlas.Core.deformationSpaceToRegLocus`, a continuous map `D → X_J^reg`), so
a point of `Y_J^t` (`restrictRegLocusHomeomorph`). Through this continuous map `D → Y_J^t`,
`topLineSign` at `J` gives a locally constant function on `D`:

* `Orientation.deformationTopLineSign o I hdim hJB b`: that function, with its value
  `deformationTopLineSign_apply`.
* `Orientation.deformationTopLineSign_apply_eq_topLineSign`: its value at `(e, t', x)` is also the
  value of `topLineSign` at `S'` at the footprint `ψ_S'J(x)`, for any `S' ⊆ J` over which `x` lies
  in the slice. For the set `S'` of positive indices of `t'`, this is the value through the
  footprint map to `Y_S'^t` that Pardon uses. It follows from the compatibility of `topLineSign`
  with the footprint maps.
* `Orientation.isUnit_deformationTopLineSign_apply`, `isUnit_deformationTopLineSign`,
  `deformationTopLineSign_of_apply_eq_neg` and `deformationTopLineSign_eq_or_eq_neg`: its values
  are units, and it changes sign with the generator, from the same facts on the regular loci.
* `Orientation.deformationTopLineSign_deformationAction` and
  `deformationTopLineSign_comap_deformationAction`: it is invariant under `Γ_B` acting on `D` by
  `TauCeti.ImplicitAtlas.Core.deformationAction`, as that action moves `x` by the image of `Γ_B` in
  `Γ_J`, under which `topLineSign` at `J` is invariant, and `restrictRegLocusHomeomorph` is
  equivariant (`restrictRegLocusHomeomorph_regLocusAct`).
* `Orientation.deformationTopLineSign_deformationMap`: the compatibility with the comparison maps
  `deformationMap : D_(I,J,B) × E_(B' \ B) → D_(I',J',B')`. The function on `D_(I',J',B')`, read
  at the image of a point, is the function on `D_(I,J,B)` at that point, as `topLineSign` at `J'`
  at `ψ_J'J(x)` is `topLineSign` at `J` at `x`. Together with
  `TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap_app_comp_invariantChainsLocallyConstantSmul`
  this says that the comparisons of the partial virtual complexes of `σ.restrictAtlas t` commute
  with the multiplications by `deformationTopLineSign`. The restrictions in `K` are the identity
  of `D_(I,J,B)`, so they commute with the multiplication by any invariant locally constant
  function:
  `TauCeti.ImplicitAtlas.Core.partialVirtualComplex_map_comp_invariantChainsLocallyConstantSmul`.

The same construction for a boundary stratum of dimension `d - 1` needs the orientation data of
the boundary stratification, which is not here.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1–6.2 (the top
  strata and condition 3 of Definition 6.1.6, as used in the proof of Proposition 6.2.3), and
  Definition 4.2.1 (the deformation spaces).
-/

public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed TopCat SymplecticGeometry TensorProduct
  Set.Notation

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
(`Module.Basis.baseChangeEquivSelf`), as an isomorphism with the unit
(`Module.Basis.baseChangeIsoSelf`). -/
def topLineIsoUnit (b : Module.Basis Unit ℤ (o.line t)) :
    ModuleCat.of k (k ⊗[ℤ] o.line t) ≅ 𝟙_ (ModuleCat.{u} k) :=
  b.baseChangeIsoSelf k

theorem topLineIsoUnit_def (b : Module.Basis Unit ℤ (o.line t)) :
    o.topLineIsoUnit (k := k) b = b.baseChangeIsoSelf k :=
  (rfl)

/-- The inverse of `topLineIsoUnit` sends `c` to `c ⊗ b ()`. -/
-- The types of the coercion are given as `simp` reduces them before it tries post-lemmas: at
-- the types with `ModuleCat.of` objects that elaboration gives, the lemma would never fire.
@[simp]
theorem topLineIsoUnit_inv_apply (b : Module.Basis Unit ℤ (o.line t)) (c : k) :
    DFunLike.coe (F := k →ₗ[k] k ⊗[ℤ] o.line t) (o.topLineIsoUnit b).inv.hom c = c ⊗ₜ b () := by
  rw [topLineIsoUnit_def, Module.Basis.baseChangeIsoSelf_inv, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap]
  -- `exact`: `ModuleCat.of k (k ⊗[ℤ] o.line t)` takes the `ℤ`-module structure of `k` from its
  -- additive group, `Module.Basis.baseChange` from `Algebra ℤ k`; they agree only up to defeq.
  exact b.baseChangeEquivSelf_symm_apply k c

/-- `topLineIsoUnit` sends `c ⊗ b ()` to `c`. -/
-- The types of the coercion are given as `simp` reduces them before it tries post-lemmas: at
-- the types with `ModuleCat.of` objects that elaboration gives, the lemma would never fire.
@[simp]
theorem topLineIsoUnit_hom_apply_tmul (b : Module.Basis Unit ℤ (o.line t)) (c : k) :
    DFunLike.coe (F := k ⊗[ℤ] o.line t →ₗ[k] k) (o.topLineIsoUnit b).hom.hom (c ⊗ₜ b ()) = c := by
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
    (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit b)).inv.app
      ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))).obj
        (letI := 𝒜.regLocusChartedSpace I
         orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≫
    (o.normalIso I t).hom

theorem topLineEnd_def (b : Module.Basis Unit ℤ (o.line t)) :
    o.topLineEnd I hdim b =
      (σ.regStratumIicOrientationIso I k hdim).inv ≫
        (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit b)).inv.app
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))).obj
            (letI := 𝒜.regLocusChartedSpace I
             orientationSheaf k (𝒜.regLocus I)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≫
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
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit b)).hom.app
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))).obj
            (letI := 𝒜.regLocusChartedSpace I
             orientationSheaf k (𝒜.regLocus I)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≫
        (σ.regStratumIicOrientationIso I k hdim).hom ≫
        ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k).locallyConstantSMulEnd
          (o.topLineSign I hdim b) := by
  rw [locallyConstantSMulEnd_topLineSign, topLineEnd_def, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_app_assoc]

/-- `topLineSign` is the only locally constant function with the characterizing property
`normalIso_hom_eq_topLineSign`. -/
theorem topLineSign_eq_iff (b : Module.Basis Unit ℤ (o.line t))
    (c : LocallyConstant (σ.regStratumIic I t) k) :
    o.topLineSign I hdim b = c ↔
      (o.normalIso I t).hom =
        (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit b)).hom.app
            ((Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))).obj
              (letI := 𝒜.regLocusChartedSpace I
               orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≫
          (σ.regStratumIicOrientationIso I k hdim).hom ≫
          ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k).locallyConstantSMulEnd
            c := by
  rw [topLineSign_def, Sheaf.IsLocallyConstantIn.coeff_eq_iff, topLineEnd_def,
    eq_comm, Iso.inv_comp_eq, ← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom]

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
  rw [topLineSign_def, topLineSign_def, topLineEnd_def, topLineEnd_def,
    Sheaf.sheafComposeIhomIsoOfIsoUnit_inv_app_of_inv_eq_neg
      (o.topLineIsoUnit_inv_of_apply_eq_neg h), Preadditive.neg_comp, Preadditive.comp_neg,
    Sheaf.IsLocallyConstantIn.coeff_neg]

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
  -- `isHom_topLineEnd` is stated on the sheaf of `orientationSheaf_def`, whose body is not
  -- exposed here, so the coefficient function is moved along that equality
  obtain ⟨F', h, e, he⟩ : ∃ (F' : _) (h : _ = F') (e : EquivariantStructure _ F'),
      e.IsHom e (eqToHom h.symm ≫ o.topLineEnd I hdim b ≫ eqToHom h) :=
    ⟨_, _, _, o.isHom_topLineEnd I hdim b⟩
  subst h
  rw [topLineSign_def]
  simpa using he.coeff_apply _ γ y

/-- **`topLineSign` is compatible with the footprint maps.** For `I ⊆ J` and a stratum `t` of full
dimension, write `D = Y_J^t ↓∩ C_IJ` for the part of the slice `C_IJ` in the closed stratum
`Y_J^t`, `i : D → Y_J^t` for its inclusion and `ψ : D → Y_I^t` for its footprint map
(`regLocusSliceInterFootprint`). For any generator `b ()` of `o_t`, the function `topLineSign` at
`J`, read on `D` through `i`, is the function `topLineSign` at `I`, read on `D` through `ψ`.

This follows from the compatibility `normalIso_footprintMap` of condition 3 with the footprint
maps, once both sides are written with `normalIso_hom_eq_topLineSign` and the slice comparisons
are matched by `sliceNormalOrientationIso_regStratumIicOrientationIso`: the two functions then
multiply the locally constant sheaf `ψ^* o_(Y_I^t)` in the same way. -/
theorem topLineSign_comap_subtypeVal_eq_comap_regLocusSliceInterFootprint {I J : Finset A}
    (h : I ⊆ J) (b : Module.Basis Unit ℤ (o.line t)) :
    (o.topLineSign J hdim b).comap
        (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)) =
      (o.topLineSign I hdim b).comap (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)) := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  have hf := o.normalIso_footprintMap h t
  rw [o.normalIso_hom_eq_topLineSign I hdim b, o.normalIso_hom_eq_topLineSign J hdim b] at hf
  simp only [Functor.map_comp, Category.assoc, TopCat.Sheaf.pullback_map_locallyConstantSMulEnd]
    at hf
  -- remove the twist by `k ⊗ o_t` on both sides: past the inverse images, then past the
  -- slice comparison of the regular loci and the exchange of the two twists
  rw [← Functor.map_comp_assoc,
    TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom_app,
    Sheaf.pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom_app_assoc]
    at hf
  simp only [NatTrans.naturality_assoc, Functor.id_map,
    Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_sheafComposeIhomIsoOfIsoUnit_hom_app_assoc] at hf
  -- the space `D` is given explicitly: unified from the goal, it is not the one of `hf`
  rw [cancel_epi, TopCat.Sheaf.sheafCompose_ihom_map_locallyConstantSMulEnd
      (X := TopCat.of (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)),
    TopCat.Sheaf.locallyConstantSMulEnd_comp
      (X := TopCat.of (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)),
    reassoc_of% (σ.sliceNormalOrientationIso_regStratumIicOrientationIso (k := k) h hdim)] at hf
  simp only [cancel_epi] at hf
  exact (((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf_isLocallyConstant
    k).pullback _).locallyConstantSMulEnd_injective hf

/-- **`topLineSign` is compatible with the footprint maps**, pointwise: for `I ⊆ J`, a stratum
`t` of full dimension and a point `y` of `Y_J^t ↓∩ C_IJ`, the value of `topLineSign` at `J` at `y`
is its value at `I` at the footprint of `y` (`regLocusSliceInterFootprint`). -/
theorem topLineSign_apply_eq_topLineSign_regLocusSliceInterFootprint {I J : Finset A}
    (h : I ⊆ J) (b : Module.Basis Unit ℤ (o.line t))
    (y : σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h) :
    o.topLineSign J hdim b y =
      o.topLineSign I hdim b (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t) y) := by
  simpa using DFunLike.congr_fun
    (o.topLineSign_comap_subtypeVal_eq_comap_regLocusSliceInterFootprint hdim h b) y

section Deformation

open ImplicitAtlas ImplicitAtlas.Core

variable [Finite S] {J B : Finset A} (hJB : J ⊆ B)

/-- **The sign of a top stratum on a deformation space.** For a stratum `t` of full dimension
`dim t = d`, a generator `b ()` of the line `o_t` and a deformation space `D_(I,J,B)` of the
restricted atlas `σ.restrictAtlas t`, the locally constant function on `D_(I,J,B)` whose value at
`(e, t', x)` is the value of `topLineSign` at `J` at the point `x` of `Y_J^t`
(`deformationTopLineSign_apply`). It is also the value of `topLineSign` at the set `S'` of
positive indices of `t'`, at the footprint `ψ_S'J(x)`
(`deformationTopLineSign_apply_eq_topLineSign_positiveIndices`). -/
def deformationTopLineSign (b : Module.Basis Unit ℤ (o.line t)) :
    LocallyConstant ((σ.restrictAtlas t).deformationSpace I hJB) k :=
  (o.topLineSign J hdim b).comap
    ((σ.restrictRegLocusHomeomorph J t).toContinuousMap.comp
      ((σ.restrictAtlas t).deformationSpaceToRegLocus I hJB))

/-- The value of `deformationTopLineSign` at `(e, t', x)` is the value of `topLineSign` at `J` at
the point `x` of `Y_J^t`. -/
theorem deformationTopLineSign_apply (b : Module.Basis Unit ℤ (o.line t))
    (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    o.deformationTopLineSign I hdim hJB b p =
      o.topLineSign J hdim b (σ.restrictRegLocusHomeomorph J t
        ((σ.restrictAtlas t).deformationSpaceToRegLocus I hJB p)) :=
  (rfl)

/-- **The value of `deformationTopLineSign` at a footprint.** For a point `(e, t', x)` of
`D_(I,J,B)` and `S' ⊆ J` such that `x` lies in the zero set `Z_S'J` of the restricted atlas and
its footprint `ψ_S'J(x)` is regular, the value of `deformationTopLineSign` at `(e, t', x)` is the
value of `topLineSign` at `S'` at `ψ_S'J(x)`, a point of `Y_S'^t`. For the set `S'` of positive
indices of `t'`, these hypotheses are part of the membership of `(e, t', x)` in `D_(I,J,B)`. -/
theorem deformationTopLineSign_apply_eq_topLineSign (b : Module.Basis Unit ℤ (o.line t))
    (p : (σ.restrictAtlas t).deformationSpace I hJB) {S' : Finset A} (hS' : S' ⊆ J)
    (hx : p.val.2.2 ∈ kuranishiZeroSet (σ.restrictAtlas t).kuranishi S' J)
    (hreg : (σ.restrictAtlas t).footprintMap hS' ⟨_, hx⟩ ∈ (σ.restrictAtlas t).regLocus S') :
    o.deformationTopLineSign I hdim hJB b p =
      o.topLineSign S' hdim b (σ.restrictRegLocusHomeomorph S' t ⟨_, hreg⟩) := by
  let x : (σ.restrictAtlas t).regLocusSlice hS' :=
    ⟨(σ.restrictAtlas t).deformationSpaceToRegLocus I hJB p,
      by rw [mem_regLocusSlice, coe_deformationSpaceToRegLocus_apply]; exact ⟨hx, hreg⟩⟩
  have h := o.topLineSign_apply_eq_topLineSign_regLocusSliceInterFootprint hdim hS' b
    (σ.restrictRegLocusSliceHomeomorph hS' t x)
  rw [coe_restrictRegLocusSliceHomeomorph_apply,
    regLocusSliceInterFootprint_restrictRegLocusSliceHomeomorph] at h
  rw [deformationTopLineSign_apply, h]
  congr 2
  exact Subtype.ext (((σ.restrictAtlas t).coe_regLocusSliceFootprint_apply hS' x).trans
    (congrArg _ (Subtype.ext (coe_deformationSpaceToRegLocus_apply p))))

/-- **The value of `deformationTopLineSign` at the positive indices.** At a point `(e, t', x)` of
`D_(I,J,B)`, the value of `deformationTopLineSign` is the value of `topLineSign` at the set `S'`
of positive indices of `t'`, at the footprint `ψ_S'J(x)`, a point of `Y_S'^t`. It is
`deformationTopLineSign_apply_eq_topLineSign`, with the hypotheses at `S'` read off from the
membership of `(e, t', x)` in `D_(I,J,B)`. -/
theorem deformationTopLineSign_apply_eq_topLineSign_positiveIndices
    (b : Module.Basis Unit ℤ (o.line t)) (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    o.deformationTopLineSign I hdim hJB b p =
      o.topLineSign (positiveIndices p.val.2.1) hdim b
        (σ.restrictRegLocusHomeomorph _ t ⟨_, (mem_deformationSpace.1 p.property).2.2.2.snd.snd⟩) :=
  o.deformationTopLineSign_apply_eq_topLineSign I hdim hJB b p _ _ _

/-- **`deformationTopLineSign` takes its values in the units of `k`.** -/
theorem isUnit_deformationTopLineSign_apply (b : Module.Basis Unit ℤ (o.line t))
    (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    IsUnit (o.deformationTopLineSign I hdim hJB b p) := by
  rw [deformationTopLineSign_apply]
  exact o.isUnit_topLineSign_apply J hdim b _

/-- `deformationTopLineSign` is a unit of the ring of locally constant functions on
`D_(I,J,B)`. -/
theorem isUnit_deformationTopLineSign (b : Module.Basis Unit ℤ (o.line t)) :
    IsUnit (o.deformationTopLineSign I hdim hJB b) :=
  LocallyConstant.isUnit_iff.2 (o.isUnit_deformationTopLineSign_apply I hdim hJB b)

/-- **The change of generator.** The other generator `-b ()` of `o_t` changes
`deformationTopLineSign` by the sign `-1`. -/
theorem deformationTopLineSign_of_apply_eq_neg {b b' : Module.Basis Unit ℤ (o.line t)}
    (h : b' () = -b ()) :
    o.deformationTopLineSign I hdim hJB b' = -o.deformationTopLineSign I hdim hJB b := by
  ext p
  rw [neg_apply, deformationTopLineSign_apply, deformationTopLineSign_apply,
    o.topLineSign_of_apply_eq_neg J hdim h, neg_apply]

/-- **Any two generators give the same sign up to a global sign.** For two generators of `o_t`,
the functions `deformationTopLineSign` are equal or opposite. -/
theorem deformationTopLineSign_eq_or_eq_neg (b b' : Module.Basis Unit ℤ (o.line t)) :
    o.deformationTopLineSign I hdim hJB b' = o.deformationTopLineSign I hdim hJB b ∨
      o.deformationTopLineSign I hdim hJB b' = -o.deformationTopLineSign I hdim hJB b := by
  rcases o.topLineSign_eq_or_eq_neg J hdim b b' with h | h <;> [left; right] <;> ext p <;>
    simp [deformationTopLineSign_apply, h]

/-- **`deformationTopLineSign` is `Γ_B`-invariant.** Its value at the image of a point `(e, t', x)`
of `D_(I,J,B)` under `g ∈ Γ_B`, acting by `deformationAction`, is its value at `(e, t', x)`. The
action moves `x` by the image of `g` in `Γ_J`, under which `topLineSign` at `J` is invariant
(`topLineSign_restrictAction_apply`). -/
theorem deformationTopLineSign_deformationAction (b : Module.Basis Unit ℤ (o.line t))
    (g : (α : B) → Γ α) (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    o.deformationTopLineSign I hdim hJB b ((σ.restrictAtlas t).deformationAction I hJB g p) =
      o.deformationTopLineSign I hdim hJB b p := by
  rw [deformationTopLineSign_apply, deformationTopLineSign_apply,
    ← o.topLineSign_restrictAction_apply J hdim b (Finset.restrict₂ hJB g)
      (σ.restrictRegLocusHomeomorph J t
        ((σ.restrictAtlas t).deformationSpaceToRegLocus I hJB p)),
    ← restrictRegLocusHomeomorph_regLocusAct]
  congr 2
  exact Subtype.ext (by simp only [coe_regLocusAct_apply, coe_deformationSpaceToRegLocus_apply,
    val_deformationAction_apply])

/-- **`deformationTopLineSign` is `Γ_B`-invariant**, as locally constant functions: its pullback
along `deformationAction g` is itself, for each `g ∈ Γ_B`. -/
theorem deformationTopLineSign_comap_deformationAction (b : Module.Basis Unit ℤ (o.line t))
    (g : (α : B) → Γ α) :
    (o.deformationTopLineSign I hdim hJB b).comap
        ((σ.restrictAtlas t).deformationAction I hJB g).toContinuousMap =
      o.deformationTopLineSign I hdim hJB b := by
  ext p
  rw [LocallyConstant.coe_comap_apply, Homeomorph.coe_toContinuousMap,
    deformationTopLineSign_deformationAction]

/-- **`deformationTopLineSign` is compatible with the comparison maps.** For `I ⊆ I'`, `I ⊆ J'`
and `J' ⊆ J ⊆ B ⊆ B'`, the value of `deformationTopLineSign` on `D_(I',J',B')` at the image
`(e ⊕ e', t ⊕ 0, ψ_J'J(x))` of a point `(e, t, x)` of `D_(I,J,B)` under the comparison map
`deformationMap` is the value of `deformationTopLineSign` on `D_(I,J,B)` at `(e, t, x)`: both are
values of `topLineSign`, at `J'` at `ψ_J'J(x)` and at `J` at `x`, which agree by the compatibility
of `topLineSign` with the footprint maps. -/
@[simp]
theorem deformationTopLineSign_deformationMap {I' J' B' : Finset A} (hII' : I ⊆ I')
    (hIJ' : I ⊆ J') (hJ'J : J' ⊆ J) (hBB' : B ⊆ B') (b : Module.Basis Unit ℤ (o.line t))
    (p : (σ.restrictAtlas t).deformationSpace I hJB) (e' : (α : ↥(B' \ B)) → E α) :
    o.deformationTopLineSign I' hdim (hJ'J.trans (hJB.trans hBB')) b
        ((σ.restrictAtlas t).deformationMap hII' hIJ' hJ'J hJB hBB' p e') =
      o.deformationTopLineSign I hdim hJB b p := by
  have hreg := ((σ.restrictAtlas t).deformationSpaceToRegLocus I' (hJ'J.trans (hJB.trans hBB'))
    ((σ.restrictAtlas t).deformationMap hII' hIJ' hJ'J hJB hBB' p e')).property
  rw [coe_deformationSpaceToRegLocus_apply, val_deformationMap_snd_snd] at hreg
  rw [o.deformationTopLineSign_apply_eq_topLineSign I hdim hJB b p hJ'J
    (mem_kuranishiZeroSet_of_mem_deformationSpace hIJ' p.property) hreg,
    deformationTopLineSign_apply]
  congr 2
  exact Subtype.ext (by
    rw [coe_deformationSpaceToRegLocus_apply, val_deformationMap_snd_snd])

end Deformation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation

end
