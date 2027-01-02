/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
import SymplecticGeometry.Topology.Sheaves.Pullback.InvIsoPushforward

/-!
# The boundary isomorphism carried to another space, read back on the boundary

Let `M` be a Hausdorff space charted on the half-space of a nonzero functional `f`, with
manifold boundary `∂M` charted on `ker f`, and let `B` be a space charted on a model `J` of the
same dimension as `ker f`, with a homeomorphism `e : ∂M ≃ₜ B` and a map `ι : B → M` with
`ι (e y) = y`. `SymplecticGeometry.orientationSheafBoundaryIsoOfHomeomorph` carries the library's
boundary isomorphism `SymplecticGeometry.orientationSheafBoundaryIso : s^* 𝔬_M ≅ 𝔬_∂M`, `s` the
inclusion of `∂M`, to an isomorphism `ι^* 𝔬_M ≅ 𝔬_B`. This file reads it back on `∂M`: its
inverse image along `e`, followed by the transport
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq : e^* 𝔬_B ≅ 𝔬_∂M`, is the
identification `e^* ι^* ≅ s^*` of `TopCat.Sheaf.pullbackCompIsoOfEq` followed by
`orientationSheafBoundaryIso`.

The same then holds for a Hausdorff manifold with boundary `(Y, B)` of dimension `n ≥ 1`,
for `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` and the homeomorphism
`TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph : ∂Y ≃ₜ B`, since the former is
`orientationSheafBoundaryIsoOfHomeomorph` for the latter
(`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso_of_ne_zero`).

The proof is by adjunction along `TopCat.ofHom e.toContinuousMap`, the map along which both sides
pull back. There the transport along `e` is the adjoint transpose of the inverse of
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`, followed by
`TopCat.Sheaf.pushforwardEq`
(`homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom_eq_inv_comp_pushforwardEq`), and that
inverse cancels the last factor of `orientationSheafBoundaryIsoOfHomeomorph`. The factors that are
left end in a pushforward along `(TopCat.isoOfHomeo e).hom`; they are moved to
`TopCat.ofHom e.toContinuousMap` by
`TopCat.Sheaf.pullbackPushforwardAdjunction_homEquiv_eqToHom_comp` and
`TopCat.Sheaf.eqToHom_comp_pullbackCompIsoOfEq_hom_app`, and are then those of
`TopCat.Sheaf.homEquiv_symm_pullbackCompIsoOfEq_inv_app_comp_pullbackInvIsoPushforwardHom_hom_app`.

## Main results

* `SymplecticGeometry.pullback_map_orientationSheafBoundaryIsoOfHomeomorph_hom_comp`: the
  boundary isomorphism carried to `B`, read back on `∂M` along `e`, is
  `orientationSheafBoundaryIso`.
* `SymplecticGeometry.orientationSheafBoundaryIsoOfHomeomorph_hom_eq_of_homeomorph`: for a
  homeomorphism `θ : B ≃ₜ B'` and `ι' : B' → M` with `ι' ∘ θ = ι`, the boundary isomorphism carried
  to `B` along `e` is the one carried to `B'` along `θ ∘ e`, pulled back along `θ` and followed by
  the transport `θ^* 𝔬_B' ≅ 𝔬_B`. The proof reads both sides back on `∂M` and uses the
  composition of the transports, `orientationSheafPullbackIsoOfFinrankEq_hom_trans`.
* `TauCeti.IsManifoldBoundaryPair.boundaryOrientationSheafPullbackIso`: for a manifold with
  boundary `(Y, B)`, the transport `φ^* 𝔬_B ≅ 𝔬_∂Y` of the orientation sheaf of `B` along
  `φ = boundaryHomeomorph`, read in the charts of `B`.
* `TauCeti.IsManifoldBoundaryPair.pullback_map_orientationSheafBoundaryIso_hom_comp`: the same for
  a manifold with boundary `(Y, B)` and `boundaryHomeomorph`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

noncomputable section

open CategoryTheory Module Topology

open scoped Manifold

universe w

namespace SymplecticGeometry

variable {n : ℕ} (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} (hf : f ≠ 0) [ChartedSpace {x : E | 0 ≤ f x} M]
  (hn : finrank ℝ E = n + 1)
  {B : Type w} [TopologicalSpace B] [T2Space B]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [ChartedSpace H' B]
  (hE : finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) = finrank ℝ E')
  (e : (f.halfSpaceModelWithCorners hf).boundary M ≃ₜ B) {ι : C(B, M)}

/-- **The boundary isomorphism carried to `B`, read back on the boundary.** With `M`, `∂M`, `B`,
`e : ∂M ≃ₜ B` and `ι : B → M` as in `orientationSheafBoundaryIsoOfHomeomorph`, and `s` the
inclusion `∂M → M`, the inverse image along `e` of `orientationSheafBoundaryIsoOfHomeomorph`,
followed by the transport `e^* 𝔬_B ≅ 𝔬_∂M` of `orientationSheafPullbackIsoOfFinrankEq`, is the
identification `e^* ι^* ≅ s^*` of `TopCat.Sheaf.pullbackCompIsoOfEq` for `e ≫ ι = s`, followed by
`orientationSheafBoundaryIso : s^* 𝔬_M ≅ 𝔬_∂M`. -/
theorem pullback_map_orientationSheafBoundaryIsoOfHomeomorph_hom_comp (hι : ∀ y, ι (e y) = y) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom e.toContinuousMap)).map
        (orientationSheafBoundaryIsoOfHomeomorph k M hf hn J hE e hι).hom ≫
      (orientationSheafPullbackIsoOfFinrankEq k 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) J hE e).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (TopCat.ofHom_comp_ofHom_eq_ofHom_subtypeVal e hι)).hom.app
        (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) ≫
      (orientationSheafBoundaryIso k M hf hn).hom := by
  -- the factors of `orientationSheafBoundaryIsoOfHomeomorph` before the last one, which the
  -- inverse of `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` cancels
  have hΦ : (orientationSheafBoundaryIsoOfHomeomorph k M hf hn J hE e hι).hom ≫
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k _ J hE e).inv =
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (TopCat.ofHom_eq_isoOfHomeo_inv_comp_ofHom_subtypeVal e hι).symm).inv.app _ ≫
        (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B) e)).hom.app _) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B) e).hom).map
          (orientationSheafBoundaryIso k M hf hn).hom := by
    simp [orientationSheafBoundaryIsoOfHomeomorph_def]
  -- those factors, read in the pushforward along `TopCat.ofHom e.toContinuousMap`, are the
  -- adjoint transpose along that map of the identification `e^* ι^* ≅ s^*`
  have he := TopCat.isoOfHomeo_hom (X := TopCat.of _) (Y := TopCat.of B) e
  have hu := TopCat.Sheaf.pullbackPushforwardAdjunction_homEquiv_eqToHom_comp he
    ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
      (TopCat.ofHom_comp_ofHom_eq_ofHom_subtypeVal e hι)).hom.app
      (orientationSheaf k M (f.halfSpaceModelWithCorners hf)))
  open _root_.TopCat.Sheaf in
  rw [eqToHom_comp_pullbackCompIsoOfEq_hom_app he, ← (Equiv.symm_apply_eq _).1
      (homEquiv_symm_pullbackCompIsoOfEq_inv_app_comp_pullbackInvIsoPushforwardHom_hom_app
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of B) e)
        (TopCat.isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal e hι) _)] at hu
  rw [(Equiv.eq_symm_apply _).2
      (homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom_eq_inv_comp_pushforwardEq k _ J hE e),
    ← Adjunction.homEquiv_naturality_left_symm, reassoc_of% hΦ, NatTrans.naturality]
  simp only [← Category.assoc]
  rw [Adjunction.homEquiv_naturality_right_symm, hu, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id, Equiv.symm_apply_apply]

/-- **The boundary isomorphism carried to `B`, moved along a homeomorphism of `B`.** With `M`,
`∂M`, `B`, `e : ∂M ≃ₜ B` and `ι : B → M` as in `orientationSheafBoundaryIsoOfHomeomorph`, let `B'`
be a Hausdorff space charted on a model `J'` whose vector space also has the dimension of `ker f`,
`θ : B ≃ₜ B'` a homeomorphism and `ι' : B' → M` a continuous map with `ι' ∘ θ = ι`, and put
`e' = θ ∘ e`. Then `orientationSheafBoundaryIsoOfHomeomorph` for `e` and `ι` is the identification
`ι^* ≅ θ^* ι'^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, then `θ^*` of
`orientationSheafBoundaryIsoOfHomeomorph` for `e'` and `ι'`, then the transport
`θ^* 𝔬_B' ≅ 𝔬_B` of `orientationSheafPullbackIsoOfFinrankEq`. -/
theorem orientationSheafBoundaryIsoOfHomeomorph_hom_eq_of_homeomorph (hι : ∀ y, ι (e y) = y)
    {B' : Type w} [TopologicalSpace B'] [T2Space B']
    {E'' : Type w} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] (J' : ModelWithCorners ℝ E'' H'') [ChartedSpace H'' B']
    (hE' : finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) = finrank ℝ E'')
    (e' : (f.halfSpaceModelWithCorners hf).boundary M ≃ₜ B') {ι' : C(B', M)} (θ : B ≃ₜ B')
    (hθ : ∀ y, θ (e y) = e' y) (hιθ : ∀ b, ι' (θ b) = ι b) :
    (orientationSheafBoundaryIsoOfHomeomorph k M hf hn J hE e hι).hom =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom θ.toContinuousMap) (g := TopCat.ofHom ι') (h := TopCat.ofHom ι)
          (by ext b; simp [hιθ])).inv.app
          (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom θ.toContinuousMap)).map
          (orientationSheafBoundaryIsoOfHomeomorph k M hf hn J' hE' e'
            (fun y ↦ by rw [← hθ, hιθ, hι])).hom ≫
        (orientationSheafPullbackIsoOfFinrankEq k J J' (hE.symm.trans hE') θ).hom := by
  obtain rfl : e.trans θ = e' := Homeomorph.ext hθ
  -- compare the two sides after the inverse image along `e`, which is onto
  refine orientationSheaf_hom_ext_of_pullback_map k B J (TopCat.ofHom e.toContinuousMap)
    (fun b _ ↦ ⟨e.symm b, by simp⟩) ?_
  rw [← cancel_mono (orientationSheafPullbackIsoOfFinrankEq k 𝓘(ℝ, LinearMap.ker
      (f : E →ₗ[ℝ] ℝ)) J hE e).hom, pullback_map_orientationSheafBoundaryIsoOfHomeomorph_hom_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [orientationSheafPullbackIsoOfFinrankEq_hom_trans,
    TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc,
    pullback_map_orientationSheafBoundaryIsoOfHomeomorph_hom_comp,
    ← TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp_assoc
      (by ext b; simp [hιθ]) (TopCat.ofHom_comp_ofHom_eq_ofHom_subtypeVal e hι)]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

end SymplecticGeometry

open SymplecticGeometry

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ}

/-- **The orientation sheaf of `B`, transported to the manifold boundary.** Let `(Y, B)` be a
Hausdorff manifold with boundary of dimension `n`, with `f = halfSpaceFunctionalOrZero n.toNat`
nonzero, that is `n ≥ 1`, let `∂Y` be the manifold boundary of `Y` for the charts
`h.chartedSpace`, charted on `ker f`, and let `φ = boundaryHomeomorph : ∂Y ≃ₜ B`. This is the
isomorphism `φ^* 𝔬_B ≅ 𝔬_∂Y` of sheaves of `k`-modules on `∂Y`, `𝔬_B` being
`h.boundary.orientationSheaf k`: `φ^*` of the reading of `𝔬_B` in the charts
`h.boundary.chartedSpace` (`orientationSheaf_def`), followed by the transport
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `φ`. -/
def boundaryOrientationSheafPullbackIso (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    haveI := h.t2Space_boundary
    letI := h.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (h.boundaryHomeomorph hf).toContinuousMap)).obj
        (h.boundary.orientationSheaf k) ≅
      SymplecticGeometry.orientationSheaf k
        (((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y)
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} n.toNat :
          ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)) →ₗ[ℝ] ℝ)) :=
  haveI := h.t2Space_boundary
  letI := h.chartedSpace
  letI := h.boundary.chartedSpace
  (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom (h.boundaryHomeomorph hf).toContinuousMap)).mapIso
      (eqToIso (h.boundary.orientationSheaf_def k)) ≪≫
    orientationSheafPullbackIsoOfFinrankEq k _
      (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
      (finrank_ker_halfSpaceFunctionalOrZero_toNat n) (h.boundaryHomeomorph hf)

/-- `boundaryOrientationSheafPullbackIso` is `φ^*` of the reading `orientationSheaf_def` of the
orientation sheaf of `B` in its charts, followed by the transport
`orientationSheafPullbackIsoOfFinrankEq` along `φ = boundaryHomeomorph`. -/
theorem boundaryOrientationSheafPullbackIso_def (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    h.boundaryOrientationSheafPullbackIso k hf =
      haveI := h.t2Space_boundary
      letI := h.chartedSpace
      letI := h.boundary.chartedSpace
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (h.boundaryHomeomorph hf).toContinuousMap)).mapIso
          (eqToIso (h.boundary.orientationSheaf_def k)) ≪≫
        orientationSheafPullbackIsoOfFinrankEq k _
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
          (finrank_ker_halfSpaceFunctionalOrZero_toNat n) (h.boundaryHomeomorph hf) :=
  (rfl)

/-- The forward map of `boundaryOrientationSheafPullbackIso`: `φ^*` of `eqToHom` of
`orientationSheaf_def` for `B`, followed by the forward map of the transport
`orientationSheafPullbackIsoOfFinrankEq` along `φ = boundaryHomeomorph`. -/
theorem boundaryOrientationSheafPullbackIso_hom (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    (h.boundaryOrientationSheafPullbackIso k hf).hom =
      haveI := h.t2Space_boundary
      letI := h.chartedSpace
      letI := h.boundary.chartedSpace
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (h.boundaryHomeomorph hf).toContinuousMap)).map
          (eqToHom (h.boundary.orientationSheaf_def k)) ≫
        (orientationSheafPullbackIsoOfFinrankEq k _
          (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
          (finrank_ker_halfSpaceFunctionalOrZero_toNat n) (h.boundaryHomeomorph hf)).hom :=
  (rfl)

/-- **The boundary isomorphism of a manifold with boundary, read back on the manifold boundary.**
Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n`, with
`f = halfSpaceFunctionalOrZero n.toNat` nonzero, that is `n ≥ 1`, let `∂Y` be the manifold boundary
of `Y` for the charts `h.chartedSpace`, charted on `ker f`, with inclusion `s : ∂Y → Y`, and let
`φ = boundaryHomeomorph : ∂Y ≃ₜ B`. Then the inverse image along `φ` of
`orientationSheafBoundaryIso`, followed by the transport `φ^* 𝔬_B ≅ 𝔬_∂Y` of
`boundaryOrientationSheafPullbackIso`, is the
identification `φ^* i^* ≅ s^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, `i` the inclusion `B → Y`,
then `s^*` of the reading of `h.orientationSheaf k` in the half-space model of `f`
(`orientationSheaf_eq_halfSpaceModelWithCorners`), then the library's
`SymplecticGeometry.orientationSheafBoundaryIso` of `Y`. -/
theorem pullback_map_orientationSheafBoundaryIso_hom_comp (h : IsManifoldBoundaryPair Y B n)
    (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0) :
    haveI := h.t2Space_boundary
    letI := h.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (h.boundaryHomeomorph hf).toContinuousMap)).map
        (h.orientationSheafBoundaryIso k).hom ≫
      (h.boundaryOrientationSheafPullbackIso k hf).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (h.boundaryHomeomorph hf).toContinuousMap)
        (g := TopCat.ofHom (ContinuousMap.inclusion h.subset))
        (h := TopCat.ofHom (ContinuousMap.subtypeVal _))
        (TopCat.ofHom_comp_ofHom_eq_ofHom_subtypeVal _
          fun y ↦ Subtype.ext (h.coe_boundaryHomeomorph_apply hf y))).hom.app
        (h.orientationSheaf k) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal _))).map
        (eqToHom (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)) ≫
      (SymplecticGeometry.orientationSheafBoundaryIso k Y hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom := by
  have := h.t2Space_boundary
  let := h.chartedSpace
  let := h.boundary.chartedSpace
  rw [boundaryOrientationSheafPullbackIso_hom, ← Functor.map_comp_assoc,
    orientationSheafBoundaryIso_of_ne_zero k h hf]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, Functor.map_comp]
  rw [pullback_map_orientationSheafBoundaryIsoOfHomeomorph_hom_comp]
  exact TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc _ _ _

end TauCeti.IsManifoldBoundaryPair

end
