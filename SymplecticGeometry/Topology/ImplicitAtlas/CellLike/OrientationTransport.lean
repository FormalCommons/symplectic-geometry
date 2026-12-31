/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Relabel
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Sign
import all SymplecticGeometry.Topology.ImplicitAtlas.Basic
import all SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate
import all SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
import all SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
import all SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum
import all SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation
import all SymplecticGeometry.Topology.ImplicitAtlas.CellLike.TopStratum
import all SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Sign

/-!
# Orientation data of a transported cell-like stratification

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` on `(X, ∂X)`, and
`e : X ≃ₜ X'` a homeomorphism with `∂X = e⁻¹(∂X')`. The transported atlas `𝒜.transport e hbd`
(`Transport.lean`) has the thickenings, actions, Kuranishi maps, regular loci, footprint maps and
boundaries `∂X_I` of `𝒜`, and the transported stratification `σ.transport e hbd`
(`CellLike/Relabel.lean`) has the strata maps of `σ`. The orientation data of Pardon's
Definition 6.1.6 (`CellLikeStratification.Orientation`, `CellLike/Orientation.lean`) mention the
base `X` only through these data: the regular loci and their charts, the closed strata `Y_I^s`,
the equivariant structures of their orientation sheaves, the slice comparisons and the boundary
maps of the closed strata are all those of `σ`, by definition. So orientation data of `σ` are
orientation data of `σ.transport e hbd`, with the same lines, coboundaries and isomorphisms of
condition 3.

## Main definitions

* `Orientation.transport o e hbd`: the orientation data of `σ.transport e hbd` given by those of
  `σ`.

## Main results

* `Orientation.line_transport`, `Orientation.coboundary_transport`,
  `Orientation.normalIso_transport`: the transported data have the lines, coboundaries and
  isomorphisms `normalIso I s` of `o`.
* `Orientation.transport_refl`, `Orientation.transport_trans`: transport along the identity gives
  the same data, and transport is compatible with composition, as for the stratifications.
* `Orientation.topLineIsoUnit_transport` and `regStratumIicOrientationIso_transport`: the two
  identifications of the model condition at a stratum of full dimension are those of `o` and `σ`.
* `Orientation.normalIso_transport_eq_iff`: so `normalIso I t` of the transported data is the
  model isomorphism given by a generator `b` of the line exactly when that of `o` is.

## Implementation notes

The data of `σ.transport e hbd` agree with those of `σ` only after unfolding the definitions that
take the atlas as an argument, since the two atlases live on different bases. For the statements
to be well typed, the definitions that the type of `normalIso` unfolds through
(`CellLikeStratification.transport`, `regStratumIic`, `regStratumIio`, `regLocusDim`,
`regLocusChartedSpace`) are exposed. The three conditions of the transported data mention many
more such definitions (the equivariant structures, the slice comparisons, the boundary maps), so
they are stated as theorems (`isHom_normalIso_transport`, `normalIso_footprintMap_transport`,
`normalIso_coboundary_transport`), whose proofs unfold them through `import all`; this keeps the
body of the exposed definition `Orientation.transport` free of those unfoldings.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Set TopCat SymplecticGeometry TensorProduct
  Set.Notation

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X X' X'' : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k]
  (e : X ≃ₜ X') {bd' : Set X'} (hbd : bd = e ⁻¹' bd')

/-- The isomorphism `regStratumIicOrientationIso` of the transported stratification
`σ.transport e hbd` is that of `σ`: the regular loci, their charts and the closed strata of the
transport are those of `σ`. -/
@[simp]
theorem regStratumIicOrientationIso_transport (I : Finset A) {t : S} (hdim : dim t = d) :
    (σ.transport e hbd).regStratumIicOrientationIso I k hdim =
      σ.regStratumIicOrientationIso I k hdim :=
  (rfl)

namespace Orientation

variable (o : σ.Orientation k)

/-! ### The conditions of the transported data

The three conditions of `Orientation` for `σ.transport e hbd`, with the lines, coboundaries and
isomorphisms of `o`. Each holds because the data of the transport that it mentions are those of
`σ`; they are the fields of `Orientation.transport`. -/

/-- `o.normalIso I s` is `Γ_I`-equivariant for the transported stratification: the condition
`normalIso_isHom` for `σ.transport e hbd`. -/
theorem isHom_normalIso_transport (I : Finset A) (s : S) :
    letI := ((σ.transport e hbd).isManifoldBoundaryPair_regStratumIic I s).chartedSpace
    EquivariantStructure.IsHom
      ((((𝒜.transport e hbd).regLocusOrientationSheafEquivariantStructure k I).restrict
          ((σ.transport e hbd).regStratumIic I s)
          ((σ.transport e hbd).mapsTo_regLocusAct_regStratumIic I s)).twist
        (Representation.trivial k ((α : I) → Γ α) (k ⊗[ℤ] o.line s)))
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf _)
        (restrictAction (Y := TopCat.of ((𝒜.transport e hbd).regLocus I))
          ((𝒜.transport e hbd).regLocusAct I) ((σ.transport e hbd).regStratumIic I s)
          ((σ.transport e hbd).mapsTo_regLocusAct_regStratumIic I s)))
      ((o.normalIso I s).hom ≫
        eqToHom
          (((σ.transport e hbd).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def
            k)) :=
  o.normalIso_isHom I s

/-- `o.normalIso` is compatible with the footprint maps of the transported stratification: the
condition `normalIso_footprintMap` for `σ.transport e hbd`. -/
theorem normalIso_footprintMap_transport {I J : Finset A} (h : I ⊆ J) (s : S) :
    letI := (𝒜.transport e hbd).regLocusChartedSpace J
    letI := (𝒜.transport e hbd).regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (ContinuousMap.subtypeVal
              ((σ.transport e hbd).regStratumIic J s ↓∩
                (𝒜.transport e hbd).regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal
              ((σ.transport e hbd).regStratumIic J s ↓∩
                (𝒜.transport e hbd).regLocusSlice h)))).map
            (o.normalIso J s).hom) ≫
      ((σ.transport e hbd).regStratumSliceNormalOrientationIso k h s).hom =
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        ((𝒜.transport e hbd).regLocusSliceInterNormalOrientationIso k h
          ((σ.transport e hbd).regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom ((𝒜.transport e hbd).regLocusSliceInterFootprint h
              ((σ.transport e hbd).regLocusSliceFootprint_mem_regStratumIic_iff h
                s)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom ((𝒜.transport e hbd).regLocusSliceInterFootprint h
            ((σ.transport e hbd).regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (o.normalIso I s).hom :=
  o.normalIso_footprintMap h s

/-- `o.normalIso` is compatible with the coboundaries of `o` and the boundary maps of the closed
strata of the transported stratification: the condition `normalIso_coboundary` for
`σ.transport e hbd`. -/
theorem normalIso_coboundary_transport (I : Finset A) {s t : S} (hst : s < t)
    (hdim : dim t = dim s + 1) :
    letI := (𝒜.transport e hbd).regLocusChartedSpace I
    (o.normalIso I s).hom =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) •
        ((sheafCompose_map _ (pre (ModuleCat.ofHom
            ((o.coboundary hst hdim).inv.hom.baseChange k)))).app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line t)))).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ.transport e hbd) (I := I) hst.le)))
              (g := ofHom (ContinuousMap.subtypeVal ((σ.transport e hbd).regStratumIic I t)))
              (by ext; rfl)).app _).inv ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line t)))
              (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic (σ := σ.transport e hbd) (I := I)
                  hst.le)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic (σ := σ.transport e hbd) (I := I)
                hst.le)))).map
            (o.normalIso I t).hom ≫
          (σ.transport e hbd).regStratumBoundaryMap I k hst hdim) :=
  o.normalIso_coboundary I hst hdim

/-- The **transport of orientation data** along a homeomorphism `e : X ≃ₜ X'` of the base: the
orientation data of `σ.transport e hbd` with the lines, coboundaries and isomorphisms
`normalIso I s` of `o`. The regular loci, closed strata, equivariant structures, slice
comparisons and boundary maps of the transport are those of `σ`, so each condition is that of
`o`. -/
@[expose] def transport : (σ.transport e hbd).Orientation k where
  line := o.line
  coboundary := o.coboundary
  normalIso := o.normalIso
  normalIso_isHom := o.isHom_normalIso_transport e hbd
  normalIso_footprintMap := o.normalIso_footprintMap_transport e hbd
  normalIso_coboundary := o.normalIso_coboundary_transport e hbd

/-- The lines of the transported data are those of `o`. -/
@[simp]
theorem line_transport : (o.transport e hbd).line = o.line :=
  (rfl)

/-- The coboundaries of the transported data are those of `o`. -/
@[simp]
theorem coboundary_transport {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    (o.transport e hbd).coboundary hst hdim = o.coboundary hst hdim :=
  (rfl)

/-- The isomorphisms of condition 3 of the transported data are those of `o`. -/
@[simp]
theorem normalIso_transport (I : Finset A) (s : S) :
    (o.transport e hbd).normalIso I s = o.normalIso I s :=
  (rfl)

/-- Transport along the identity of `X` gives the same orientation data. -/
@[simp]
theorem transport_refl : o.transport (Homeomorph.refl X) rfl = o :=
  (rfl)

/-- Transport along `e` and then along `e'` is transport along their composite. -/
theorem transport_trans {bd'' : Set X''} (e' : X' ≃ₜ X'') (hbd' : bd' = e' ⁻¹' bd'') :
    (o.transport e hbd).transport e' hbd' =
      o.transport (e.trans e') (hbd.trans (congrArg (e ⁻¹' ·) hbd')) :=
  (rfl)

/-- The identification `topLineIsoUnit` of the transported data, for a generator `b` of the
line, is that of `o`. -/
@[simp]
theorem topLineIsoUnit_transport {t : S} (b : Module.Basis Unit ℤ (o.line t)) :
    (o.transport e hbd).topLineIsoUnit b = o.topLineIsoUnit (k := k) b :=
  (rfl)

/-- **The model condition at a stratum of full dimension carries over to the transport.** For a
stratum `t` with `dim t = d` and a generator `b` of its line, `normalIso I t` of the transported
data is the evaluation at `1 ⊗ b ()` followed by `regStratumIicOrientationIso` of
`σ.transport e hbd` if and only if `normalIso I t` of `o` is the same composite for `σ`. -/
theorem normalIso_transport_eq_iff {t : S} (hdim : dim t = d) (b : Module.Basis Unit ℤ (o.line t))
    (I : Finset A) :
    (o.transport e hbd).normalIso I t =
        (Sheaf.sheafComposeIhomIsoOfIsoUnit ((o.transport e hbd).topLineIsoUnit b)).app _ ≪≫
          (σ.transport e hbd).regStratumIicOrientationIso I k hdim ↔
      o.normalIso I t =
        (Sheaf.sheafComposeIhomIsoOfIsoUnit (o.topLineIsoUnit (k := k) b)).app _ ≪≫
          σ.regStratumIicOrientationIso I k hdim :=
  -- The two sides also differ in the sheaf at which the evaluation `sheafComposeIhomIsoOfIsoUnit`
  -- is taken, the restriction of the orientation sheaf of the regular locus of the transport,
  -- which is that of `𝒜` only by definition; no rewrite reaches that implicit argument.
  Iff.rfl

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
