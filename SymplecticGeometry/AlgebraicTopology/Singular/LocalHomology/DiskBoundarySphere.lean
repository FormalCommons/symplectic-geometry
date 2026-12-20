/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ExcisionDegree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ULift
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Euclidean
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.SphereGenerator
import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere.ULift

/-!
# The orientation of the boundary sphere of a disc from the disc pair

Let `S = sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1` be the boundary sphere of the closed unit
disc `Dᵐ⁺¹`, with its manifold structure modelled on `EuclideanSpace ℝ (Fin m)`. The connecting
map `Hₘ₊₁(Dᵐ⁺¹, ∂Dᵐ⁺¹; ℤ) ⟶ Hₘ(∂Dᵐ⁺¹; ℤ)` of Tau Ceti's disc pair `TauCeti.diskBoundaryPair`
sends the fixed generator `TauCeti.diskFundamentalClass (m + 1)` to a class of the boundary, which
is a copy `ULift S` of `S`. This file shows that this class is a fundamental class, for every `m`,
and orients `S` by it.

The class is the image of Tau Ceti's standard generator of the reduced homology of the sphere
(`TauCeti.singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ`), so it is a fundamental
class by `TauCeti.isFundamentalClass_reducedSingularHomologyTopCatSphereIso_inv`, which holds for
any coefficients and in every degree, `m = 0` included.

The orientation is then Tau Ceti's `TauCeti.HomologicalOrientation.ofIsFundamentalClass`, whose
fundamental class is the class itself
(`TauCeti.HomologicalOrientation.fundamentalClass_ofIsFundamentalClass`). Since
`TauCeti.diskFundamentalClass` is not in general the class oriented by the coordinates of the disc,
neither is this orientation compared here with the outward-normal orientation of `S`.

Last, for an open set `W ⊆ S` and a map `g : W → F` to an oriented real normed space with compact
zero set `K`, the class of `S`, read in `Hₘ(F, F ∖ {0}; ℤ)` through excision to
`Hₘ(W, W ∖ K; ℤ)` and `g`, is the local degree of `g` at `0` times the local orientation at `0`;
for finite `K` and `F` of dimension `m`, the local degree adds up the local indices of `g`
at its zeros. These are the case of `S` of
`TauCeti.HomologicalOrientation.localHomologyMap_localHomologyIsoOfIsOpenEmbeddingOfPreimage_inv`
and of its finite form.

The first of these is stated in universe `0`. It holds in every universe `u`, starting from the
boundary of `TauCeti.diskFundamentalClass.{u} (m + 1)` and ending in `Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ULift.{u} ℤ)`
with the local orientation carried across universes as in
`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass`. The proof applies
the universe-`0` statement and moves each map across universes: the boundary of the disc generator
is `TauCeti.diskBoundarySphereClass` carried to universe `u`
(`TauCeti.singularHomologyδ_diskFundamentalClass_eq_diskBoundarySphereClass`, from
`TauCeti.singularHomologyδ_diskFundamentalClass_eq_uliftSingularHomologyIso_hom`), and the
quotient map, the excision and the push-forward are moved by the comparison
`TauCeti.uliftLocalHomologyMap` and its naturality.

## Main declarations

* `TauCeti.isFundamentalClass_singularHomologyδ_diskFundamentalClass`: the boundary of the disc
  generator is a fundamental class of `∂Dᵐ⁺¹`.
* `TauCeti.diskBoundarySphereClass`: that class carried to `S`, with
  `TauCeti.isFundamentalClass_diskBoundarySphereClass`, and
  `TauCeti.singularHomologyδ_diskFundamentalClass_eq_diskBoundarySphereClass`: the boundary of
  `TauCeti.diskFundamentalClass.{u} (m + 1)` is that class carried to universe `u`.
* `TauCeti.diskBoundarySphereOrientation`: the homological orientation of `S` that it gives, with
  `TauCeti.fundamentalClass_diskBoundarySphereOrientation`: its fundamental class is
  `TauCeti.diskBoundarySphereClass`.
* `TauCeti.localHomologyMap_diskBoundarySphereClass_eq_localDegree_smul`: the class of `S` in
  local homology through an open subset is a local degree, and
  `TauCeti.localHomologyMap_diskBoundarySphereClass_eq_sum_localIndex_smul`: its form as a sum of
  local indices.
* `TauCeti.localHomologyMap_singularHomologyδ_diskFundamentalClass_eq_localDegree_smul`: the
  same local degree in any universe `u`, read from the boundary of
  `TauCeti.diskFundamentalClass.{u} (m + 1)`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2 (local degrees) and Section 3.3
  (fundamental classes).
-/

public section

noncomputable section

open CategoryTheory Metric AlgebraicTopology

universe u

namespace TauCeti

/-- **The boundary of the disc generator is a fundamental class.** The connecting map
`Hₘ₊₁(Dᵐ⁺¹, ∂Dᵐ⁺¹; ℤ) ⟶ Hₘ(∂Dᵐ⁺¹; ℤ)` of the disc pair sends the fixed generator
`TauCeti.diskFundamentalClass (m + 1)` to a fundamental class of the sphere `∂Dᵐ⁺¹`, for every `m`,
including `m = 0`, where the sphere is two points. -/
theorem isFundamentalClass_singularHomologyδ_diskFundamentalClass (m : ℕ) :
    IsFundamentalClass (M := TopCat.diskBoundary.{u} (m + 1))
      (N := ModuleCat.of ℤ (ULift.{u} ℤ)) (n := m)
      (((diskBoundaryPair.{u} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{u} ℤ))
        (m + 1) m).hom (diskFundamentalClass.{u} (m + 1))) := by
  -- The boundary of the generator is the standard generator of the reduced homology of the
  -- sphere, read in its unreduced homology.
  have hδ := congrArg (fun φ ↦ φ.hom (ULift.up (1 : ℤ)))
    (singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) m)
  rw [diskFundamentalClass_def]
  refine (isFundamentalClass_iff _).2 fun x ↦
    (congrArg (ℤ ∙ singularHomologyToLocalHomology _ x m · = ⊤) hδ).mpr ?_
  -- The standard generator is a fundamental class of `TopCat.sphere m`, which is the boundary of
  -- the disc up to unfolding.
  exact (isFundamentalClass_iff _).1 (isFundamentalClass_reducedSingularHomologyTopCatSphereIso_inv
    _ m ((ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.span_singleton_apply_eq_top_iff.2
      Ideal.span_singleton_one)) x

/-- **The fundamental class of the boundary sphere of a disc**, from the disc pair: the image of
the fixed generator `TauCeti.diskFundamentalClass (m + 1)` of `Hₘ₊₁(Dᵐ⁺¹, ∂Dᵐ⁺¹; ℤ)` under the
connecting map to `Hₘ(∂Dᵐ⁺¹; ℤ)`, carried to the sphere `S` of `EuclideanSpace ℝ (Fin (m + 1))`
along the homeomorphism `ULift S ≃ₜ S` (`∂Dᵐ⁺¹` is `ULift S`). -/
def diskBoundarySphereClass (m : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) m : ModuleCat.{0} ℤ) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom (Homeomorph.ulift.{0, 0}
      (X := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toContinuousMap)).hom
    (((diskBoundaryPair.{0} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{0} ℤ))
      (m + 1) m).hom (diskFundamentalClass.{0} (m + 1)))

theorem diskBoundarySphereClass_def (m : ℕ) :
    diskBoundarySphereClass m =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (Homeomorph.ulift.{0, 0}
          (X := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toContinuousMap)).hom
        (((diskBoundaryPair.{0} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{0} ℤ))
          (m + 1) m).hom (diskFundamentalClass.{0} (m + 1))) :=
  (rfl)

/-- **The sphere class in any universe.** In universe `u`, the boundary of the disc generator
`TauCeti.diskFundamentalClass.{u} (m + 1)`, a class of `Hₘ(ULift S; ULift.{u} ℤ)`, is the universe
lift of `TauCeti.diskBoundarySphereClass m` sent by the comparison `TopCat.uliftSingularHomologyIso`
to the homology of `ULift S`, with coefficients changed from `ULift.{u} (ULift.{0} ℤ)` to
`ULift.{u} ℤ`. -/
theorem singularHomologyδ_diskFundamentalClass_eq_diskBoundarySphereClass (m : ℕ) :
    ((diskBoundaryPair.{u} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{u} ℤ))
        (m + 1) m) (diskFundamentalClass.{u} (m + 1)) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) m).map
          (ModuleCat.uliftFunctorObjULiftIso.{0, 0, u} ℤ).hom).app
          (TopCat.of (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))
        ((TopCat.uliftSingularHomologyIso.{0, 0, u}
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) m).hom (ULift.up (diskBoundarySphereClass m))) := by
  have hc := ConcreteCategory.congr_hom
    (TopCat.map_homologyMap_comp_uliftSingularHomologyIso_hom.{0, 0, u}
      (TopCat.ofHom (Homeomorph.ulift.{0, 0}
        (X := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toContinuousMap)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) m)
    (ULift.up (((diskBoundaryPair.{0} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{0} ℤ))
      (m + 1) m) (diskFundamentalClass.{0} (m + 1))))
  rw [singularHomologyδ_diskFundamentalClass_eq_uliftSingularHomologyIso_hom.{0, u} m,
    diskBoundaryPairULiftHom_snd, diskBoundarySphereClass_def]
  exact congrArg _ hc.symm

/-- The class `TauCeti.diskBoundarySphereClass m` is a fundamental class of the sphere
`S ⊆ EuclideanSpace ℝ (Fin (m + 1))`, for every `m`. -/
theorem isFundamentalClass_diskBoundarySphereClass (m : ℕ) :
    IsFundamentalClass (diskBoundarySphereClass m) := by
  rw [diskBoundarySphereClass_def]
  exact (isFundamentalClass_singularHomologyδ_diskFundamentalClass m).map_homeomorph
    Homeomorph.ulift

/-- **The orientation of the boundary sphere of a disc from the disc pair**: the homological
orientation of `S = sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, as a manifold modelled on
`EuclideanSpace ℝ (Fin m)`, whose local orientation at each point is the local image of
`TauCeti.diskBoundarySphereClass m`, the boundary of the disc generator
`TauCeti.diskFundamentalClass (m + 1)`. -/
def diskBoundarySphereOrientation (m : ℕ) :
    HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (EuclideanSpace ℝ (Fin m)) m :=
  HomologicalOrientation.ofIsFundamentalClass (isFundamentalClass_diskBoundarySphereClass m)

/-- The local orientation of `TauCeti.diskBoundarySphereOrientation m` at `x` is the image of
`TauCeti.diskBoundarySphereClass m` in the local homology of the sphere at `x`. -/
@[simp]
theorem coe_diskBoundarySphereOrientation_apply (m : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (diskBoundarySphereOrientation m x).val =
      singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x m
        (diskBoundarySphereClass m) :=
  HomologicalOrientation.coe_ofIsFundamentalClass_apply _ x

/-- **The fundamental class of the disc-pair orientation of the sphere** is the boundary of the
disc generator: the fundamental class of `TauCeti.diskBoundarySphereOrientation m` is the image of
`TauCeti.diskFundamentalClass (m + 1)` under the connecting map of the disc pair, carried to the
sphere, that is `TauCeti.diskBoundarySphereClass m`. -/
theorem fundamentalClass_diskBoundarySphereOrientation (m : ℕ) :
    (diskBoundarySphereOrientation m).fundamentalClass finrank_euclideanSpace_fin =
      diskBoundarySphereClass m :=
  HomologicalOrientation.fundamentalClass_ofIsFundamentalClass _ _

section LocalDegree

open _root_.Module Set Topology HomologicalOrientation

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
  (o' : HomologicalOrientation F F m)
  (W : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))

/-- **The sphere class in local homology is a local degree.** Let
`S = sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1` carry the orientation
`TauCeti.diskBoundarySphereOrientation m`, let `W ⊆ S` be open, and let `g : W → F` be a map to a
real normed space oriented by `o'` whose zero set `K` is compact. The class
`TauCeti.diskBoundarySphereClass m` of `S`, sent to `Hₘ(S, S ∖ K; ℤ)`, carried back by excision
to `Hₘ(W, W ∖ K; ℤ)` and pushed forward by `g` to `Hₘ(F, F ∖ {0}; ℤ)`, is the local degree of `g`
at `0`, for the orientation of `S` restricted to `W`, times `o' 0`. -/
theorem localHomologyMap_diskBoundarySphereClass_eq_localDegree_smul
    (g : C(W, F)) (hK : IsCompact (g ⁻¹' {0})) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g (subset_refl _) m
        ((localHomologyIsoOfIsOpenEmbeddingOfPreimage (ModuleCat.of ℤ (ULift.{0} ℤ))
            W.isOpenEmbedding' (Subtype.val_injective.preimage_image _)
            (hK.image continuous_subtypeVal).isClosed (image_subset_range _ _) m).inv
          (((TopPair.ofSubset ((Subtype.val '' (g ⁻¹' {0}))ᶜ :
              Set (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))).singularHomologyπ
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) m).hom
              (diskBoundarySphereClass m))) =
      ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localDegree o'
        finrank_euclideanSpace_fin g 0 • (o' 0).val := by
  rw [← fundamentalClass_diskBoundarySphereOrientation]
  exact localHomologyMap_localHomologyIsoOfIsOpenEmbeddingOfPreimage_inv _
    o' finrank_euclideanSpace_fin W.isOpenEmbedding' g hK

/-- **The sphere class in local homology as a sum of local indices.** In the situation of
`TauCeti.localHomologyMap_diskBoundarySphereClass_eq_localDegree_smul`,
when `F` has dimension `m` and the zero set of `g : W → F` is finite, the image of
`TauCeti.diskBoundarySphereClass m` in `Hₘ(F, F ∖ {0}; ℤ)` is the sum over the zeros of `g` of the
local indices of `g`, for the orientation of `S` restricted to `W`, times `o' 0`. -/
theorem localHomologyMap_diskBoundarySphereClass_eq_sum_localIndex_smul
    (hF : finrank ℝ F = m) (g : C(W, F)) (hK : (g ⁻¹' {0}).Finite) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g (subset_refl _) m
        ((localHomologyIsoOfIsOpenEmbeddingOfPreimage (ModuleCat.of ℤ (ULift.{0} ℤ))
            W.isOpenEmbedding' (Subtype.val_injective.preimage_image _)
            (hK.isCompact.image continuous_subtypeVal).isClosed (image_subset_range _ _) m).inv
          (((TopPair.ofSubset ((Subtype.val '' (g ⁻¹' {0}))ᶜ :
              Set (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))).singularHomologyπ
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) m).hom
              (diskBoundarySphereClass m))) =
      (∑ x ∈ hK.toFinset,
        ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localIndex o' g x) •
          (o' 0).val := by
  rw [← fundamentalClass_diskBoundarySphereOrientation]
  exact localHomologyMap_localHomologyIsoOfIsOpenEmbeddingOfPreimage_inv_eq_sum _
    o' finrank_euclideanSpace_fin W.isOpenEmbedding' hF g hK

end LocalDegree
section ULift

open Set Topology HomologicalOrientation

variable {m : ℕ} (W : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
  (g : C(W, EuclideanSpace ℝ (Fin m)))

/-- **The sphere class in local homology is a local degree, in any universe.** Let
`S = sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, let `W ⊆ S` be open, and let
`g : W → ℝᵐ` have zero set `K`. In universe `u`, the boundary of the disc generator
`TauCeti.diskFundamentalClass.{u} (m + 1)` lies in the homology of `∂Dᵐ⁺¹ = ULift S`. Send it to
`Hₘ(∂Dᵐ⁺¹, ∂Dᵐ⁺¹ ∖ T; ℤ)`, where `T` is `K` read in `∂Dᵐ⁺¹`, given as any closed set inside
`ULift W` whose preimage in `ULift W` is `K` (these conditions determine `T`, and they are those
of the excision; they make `K` compact, as `T` is closed in the compact `∂Dᵐ⁺¹`), carry it
back by excision to `Hₘ(ULift W, ULift W ∖ K; ℤ)`, and push it forward to `Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ℤ)`,
with `ℝᵐ` written `EuclideanSpace ℝ (ULift.{u} (Fin m))`, by `g` followed by the relabelling of
the coordinates. The result is the local degree of `g` at `0`, for the orientation
`TauCeti.diskBoundarySphereOrientation m` restricted to `W` and the standard orientation of `ℝᵐ`,
times the standard local orientation at `0` carried to universe `u` by
`TopPair.uliftSingularHomologyMap` of `LinearIsometry.uliftComplZeroPairHom`, as in
`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass`. This is
`TauCeti.localHomologyMap_diskBoundarySphereClass_eq_localDegree_smul`, which is stated in
universe `0`, carried to universe `u`; it holds for every `m`, including `m = 0`. -/
theorem localHomologyMap_singularHomologyδ_diskFundamentalClass_eq_localDegree_smul
    {T : Set (TopCat.diskBoundary.{u} (m + 1))}
    (hT : ULift.map Subtype.val ⁻¹' T = ULift.down ⁻¹' (g ⁻¹' {0})) (hTc : IsClosed T)
    (hTW : T ⊆ range (ULift.map ((↑) : W → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{u} ℤ))
        (⟨fun x ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m)) (g x.down), by fun_prop⟩ :
          C(ULift.{u} W, EuclideanSpace ℝ (ULift.{u} (Fin m))))
        (S := ULift.down ⁻¹' (g ⁻¹' {0})) (T := {0})
        (fun x hx ↦ by simpa using hx) m
      ((localHomologyIsoOfIsOpenEmbeddingOfPreimage (ModuleCat.of ℤ (ULift.{u} ℤ))
          W.isOpenEmbedding'.uliftMap hT hTc hTW m).inv
        ((TopPair.ofSubset Tᶜ).singularHomologyπ (ModuleCat.of ℤ (ULift.{u} ℤ)) m
          (((diskBoundaryPair.{u} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{u} ℤ))
            (m + 1) m) (diskFundamentalClass.{u} (m + 1))))) =
      ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localDegree
          (euclideanSpace m) finrank_euclideanSpace_fin g 0 •
        TopPair.uliftSingularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))
            ).toLinearIsometry.uliftComplZeroPairHom
          m (ULift.up.{u} (euclideanSpace m 0 : localHomology (A := ModuleCat.{0} ℤ)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin m))) m)) := by
  -- `T` is closed in the compact `∂Dᵐ⁺¹` and lies in the image of the open embedding
  -- `ULift W → ∂Dᵐ⁺¹`, so its preimage `ULift.down ⁻¹' K` is compact, and then so is `K`.
  have hK : IsCompact (g ⁻¹' {0}) := by
    have h := (W.isOpenEmbedding'.uliftMap.isInducing.isCompact_preimage_iff hTW).2
      hTc.isCompact
    rw [hT] at h
    rw [← image_preimage_eq (g ⁻¹' {0}) ULift.down_surjective]
    exact h.image continuous_uliftDown
  -- The conditions on `T` determine it: it is the zero set of `g`, read in `∂Dᵐ⁺¹ = ULift S`.
  obtain rfl : T = ULift.down ⁻¹' (Subtype.val '' (g ⁻¹' {0})) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := hTW hx
      exact ⟨y.down, (Set.ext_iff.1 hT y).1 hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      obtain rfl : ULift.map Subtype.val (ULift.up y) = x := ULift.ext hyx
      exact (Set.ext_iff.1 hT (ULift.up y)).2 hy
  have key :
      (ModuleCat.uliftFunctor.{u} ℤ).map
          ((TopPair.ofSubset ((Subtype.val '' (g ⁻¹' {0}))ᶜ :
              Set (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))).singularHomologyπ
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) m ≫
          (localHomologyIsoOfIsOpenEmbeddingOfPreimage (ModuleCat.of ℤ (ULift.{0} ℤ))
            W.isOpenEmbedding' (Subtype.val_injective.preimage_image _)
            (hK.image continuous_subtypeVal).isClosed (image_subset_range _ _) m).inv ≫
          localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g (subset_refl _) m) ≫
        TopPair.uliftSingularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))
            ).toLinearIsometry.uliftComplZeroPairHom
          m =
      (TopCat.uliftSingularHomologyIso.{0, 0, u}
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) m).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) m).map
          (ModuleCat.uliftFunctorObjULiftIso.{0, 0, u} ℤ).hom).app
          (TopCat.of (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))) ≫
        (TopPair.ofSubset ((ULift.down ⁻¹' (Subtype.val '' (g ⁻¹' {0})))ᶜ :
            Set (TopCat.of (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))))
          ).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{u} ℤ)) m ≫
        (localHomologyIsoOfIsOpenEmbeddingOfPreimage (ModuleCat.of ℤ (ULift.{u} ℤ))
          W.isOpenEmbedding'.uliftMap (S := ULift.down ⁻¹' (g ⁻¹' {0}))
          (T := ULift.down ⁻¹' (Subtype.val '' (g ⁻¹' {0})))
          (congrArg (ULift.down ⁻¹' ·) (Subtype.val_injective.preimage_image (g ⁻¹' {0})))
          ((hK.image continuous_subtypeVal).isClosed.preimage continuous_uliftDown)
          (fun _ hx ↦ by obtain ⟨y, -, hy⟩ := hx; exact ⟨ULift.up y, ULift.ext hy⟩) m).inv ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{u} ℤ))
          (⟨fun x ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
              (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m)) (g x.down), by fun_prop⟩ :
            C(ULift.{u} W, EuclideanSpace ℝ (ULift.{u} (Fin m))))
          (S := ULift.down ⁻¹' (g ⁻¹' {0})) (T := {0})
          (fun x hx ↦ by simpa using hx) m := by
    rw [LinearIsometry.uliftSingularHomologyMap_uliftComplZeroPairHom_eq_uliftLocalHomologyMap_comp,
      Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      map_localHomologyMap_comp_uliftLocalHomologyMap_assoc,
      map_localHomologyIsoOfIsOpenEmbeddingOfPreimage_inv_comp_uliftLocalHomologyMap_assoc,
      map_singularHomologyπ_comp_uliftLocalHomologyMap_assoc]
    -- The spaces of the two maps of local homology agree with those of `localHomologyMap_comp` only
    -- up to unfolding `TopCat.of`; the composite is the map of the statement by definition.
    erw [localHomologyMap_comp]
    rfl
  rw [singularHomologyδ_diskFundamentalClass_eq_diskBoundarySphereClass]
  refine (ConcreteCategory.congr_hom key (ULift.up (diskBoundarySphereClass m))).symm.trans ?_
  refine Eq.trans (congrArg (fun x ↦ TopPair.uliftSingularHomologyMap
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))).toLinearIsometry.uliftComplZeroPairHom m
        (ULift.up.{u} x))
    (localHomologyMap_diskBoundarySphereClass_eq_localDegree_smul (euclideanSpace m) W g hK)) ?_
  -- `ULift.up (d • x)` is `d • ULift.up x` by definition.
  refine Eq.symm ?_
  exact (map_zsmul (ConcreteCategory.hom (TopPair.uliftSingularHomologyMap
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))).toLinearIsometry.uliftComplZeroPairHom
      m)) _ _).symm

end ULift

end TauCeti

end
