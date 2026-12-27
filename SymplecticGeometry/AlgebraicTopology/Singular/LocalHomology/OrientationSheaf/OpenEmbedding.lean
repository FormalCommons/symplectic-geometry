/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph

/-!
# The orientation sheaf isomorphism of an open embedding at interior points

Let `M` and `M'` be Hausdorff spaces charted with corners on the same `E`, with models `I` and
`I'`, and let `φ : M → M'` be an open embedding. Then `φ` is a local homeomorphism, and
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` identifies `φ^* 𝔬_M'` with
`𝔬_M`. This file reads that isomorphism, after the unit of the pullback adjunction, on germs at a
point `p` of the interior of `M`
(`pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ`):
in local homology, the germ at `p` of the image of a section of `𝔬_M'` is sent by the map of
local homology of `φ` to the germ of the section at `φ p`.

It is the counterpart for the orientation sheaves of manifolds with corners of
`SymplecticGeometry.pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_germ`. The
proof combines the stalk map of the isomorphism at interior points
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior`)
with `TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding`, which
for an open embedding makes the local homology isomorphism the map of local homology.

For a homeomorphism `f : M → M'`, the file also reads the isomorphism on stalks
(`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph`):
through `TopCat.Sheaf.stalkPullbackIso`, its stalk map at `x` is the inverse of the stalk
isomorphism `orientationSheafStalkIsoOfIsHomeomorph` of `f` at `x`. This is checked on germs,
where the unit followed by the isomorphism is the inverse of the transport
`orientationSheafPushforwardIsoOfIsHomeomorph`
(`homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`).

## Main results

* `pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ`: the
  unit followed by the isomorphism of an open embedding, on germs at interior points.
* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph`:
  for a homeomorphism, the stalk maps of the isomorphism invert those of the transport.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.6, Definition A.6.2 (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set TauCeti Topology

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] {M M' : Type w} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace M'] [T2Space M']
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') [ChartedSpace H' M']

/-- **The isomorphism of orientation sheaves of an open embedding, on germs at interior
points.** Let `φ : M → M'` be an open embedding, `p` a point of the interior of `M` and `q = φ p`.
A section of the orientation sheaf of `M'` over an open `V ∋ q`, sent to the orientation sheaf of
`M` over `φ⁻¹ V` by the unit of the pullback adjunction and
`orientationSheafPullbackIsoOfIsLocalHomeomorph` of `φ`, has a germ at `p`, read in
`H_d(M, M ∖ p)` through `orientationSheafStalkIsoOfMemInterior` (`d = dim E`), that the map of
local homology of `φ` sends to the germ of the section at `q`, read in `H_d(M', M' ∖ q)`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ
    (φ : C(M, M')) (hφ : IsOpenEmbedding φ) (V : Opens M') (p : I.interior M)
    (hpV : p.val ∈ (Opens.map (TopCat.ofHom φ)).obj V) (q : M') (hq : φ p = q)
    (hqI : q ∈ I'.interior M') (d : ℕ) (hd : Module.finrank ℝ E = d) :
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom φ) (orientationSheaf k M' I')).app
        (op V) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' φ hφ.isLocalHomeomorph).hom.hom.app
        (op ((Opens.map (TopCat.ofHom φ)).obj V)) ≫
      (orientationSheaf k M I).presheaf.germ _ p.val hpV ≫
      (orientationSheafStalkIsoOfMemInterior k M I p).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({p.val} : Set M)) hd) ≫
      localHomologyMap (ModuleCat.of k k) φ (S := {p.val}) (T := {q})
        (fun _ hx ↦ hφ.injective ((mem_singleton_iff.1 hx).trans hq.symm)) d =
    (orientationSheaf k M' I').presheaf.germ V q (hq ▸ hpV) ≫
      (orientationSheafStalkIsoOfMemInterior k M' I' ⟨q, hqI⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({q} : Set M')) hd) := by
  subst hq hd
  simp only [eqToHom_refl, Category.comp_id]
  have hS :=
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
      k I I' φ hφ.isLocalHomeomorph p
  rw [TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _ _ hφ,
    TauCeti.localHomologyIsoOfIsOpenEmbedding_hom] at hS
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    ← TopCat.Sheaf.germ_stalkPullbackIso_hom_assoc]
  exact whisker_eq _ hS

/-- **The stalk maps of the isomorphism of orientation sheaves of a homeomorphism.** For a
homeomorphism `f : M → M'` and a point `x` of `M`, the stalk map at `x` of the isomorphism
`f^* 𝔬_M' ≅ 𝔬_M` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`, read on its source through
`TopCat.Sheaf.stalkPullbackIso`, is the inverse of the stalk isomorphism
`orientationSheafStalkIsoOfIsHomeomorph` of `f` at `x`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafPullbackIsoOfIsLocalHomeomorph
    (f : C(M, M')) (hf : IsHomeomorph f) (hf' : IsLocalHomeomorph f) (x : M) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom f)
        (orientationSheaf k M' I') x).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) x).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf').hom.hom =
    (orientationSheafStalkIsoOfIsHomeomorph k I I' f hf x).inv := by
  refine (Iso.comp_hom_eq_id _).1 (TopCat.Presheaf.stalk_hom_ext _ fun V hxV ↦ ?_)
  have hP := homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k I I' f hf
  have h := TopCat.Sheaf.germ_stalkPullbackIso_hom_stalkFunctor_map_homEquiv_symm
    (TopCat.ofHom f) (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).inv x V hxV
  rw [← hP, Equiv.symm_apply_apply, hP] at h
  have hid : (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).inv.hom.app (op V) ≫
      (orientationSheafPushforwardIsoOfIsHomeomorph k I I' f hf).hom.hom.app (op V) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
      ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
  -- term steps: the germ of `𝔬_M` over `f⁻¹ V` is typed in the pushforward `f_* 𝔬_M` in `h`, and
  -- `rw` with the lemmas below then builds ill-typed motives
  exact (((Category.assoc _ _ _).symm.trans (eq_whisker h _)).trans ((Category.assoc _ _ _).trans
    ((whisker_eq _ (germ_orientationSheafStalkIsoOfIsHomeomorph_hom k I I' f hf V x hxV)).trans
      ((Category.assoc _ _ _).symm.trans ((eq_whisker hid _).trans (Category.id_comp _)))))).trans
    (Category.comp_id _).symm

end SymplecticGeometry

end
