/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Sphere
public import SymplecticGeometry.AlgebraicTopology.Singular.ULift
import SymplecticGeometry.AlgebraicTopology.Singular.MayerVietoris.ULift
import SymplecticGeometry.AlgebraicTopology.Sphere.Equator
import SymplecticGeometry.Topology.Category.TopCat.RestrictMapsTo
import SymplecticGeometry.Topology.ContinuousMap.Basic

/-!
# The generators of the homology of spheres across universes

Let `E : Type v` and `F : Type (max v u)` be real inner product spaces, `f : E →ₗᵢ[ℝ] F` a linear
isometry, and `b`, `c` orthonormal bases of `E` and `F`, indexed by `Fin (n + 1)`, with
`f (b i) = c i`. Tau Ceti identifies the reduced homology of the unit sphere of `E` in degree `n`
with the coefficient module `M : ModuleCat.{v} k` by the basis `b`
(`TauCeti.reducedSingularHomologySphereIso`), and that of the unit sphere of `F` with the lifted
module by `c`. This file shows that the comparison of singular homology across universes
`TopCat.uliftSingularHomologyIso`, followed by the map `LinearIsometry.uliftUnitSphereHom` that
`f` induces from the lift of the unit sphere of `E` to the unit sphere of `F`, carries the first
generator, read in ordinary homology, to the second, with sign `+1`
(`TauCeti.map_reducedSingularHomologySphereIso_inv_ι_comp_uliftSingularHomologyIso_hom`).

The proof is by induction on `n`, along the definition of the generators. In degree zero the
generator is the class `[-b 0] - [b 0]`, and the comparison carries the class of a point to the
class of its lift (`TopCat.map_singularHomology₀Section_comp_uliftSingularHomologyIso_hom`). In
positive degree the generator is carried by the Mayer–Vietoris connecting morphism of the cover of
the sphere by the complements of the poles `± b (Fin.last _)`, followed by the projection onto the
equator, to the generator of the equator
(`TauCeti.reducedSingularHomologySphereIso_inv_ι_mayerVietorisδ_homologyMap`); this composite is a
monomorphism (`TauCeti.mono_mayerVietorisδ_comp_homologyMap_equatorHomotopyEquiv`). The
comparison commutes with both steps, the map of spheres taking the poles of `E` to those of `F`
and the equators to each other
(`TauCeti.map_mayerVietorisδ_homologyMap_comp_uliftSingularHomologyIso_hom`); on the equators
this uses that the projection onto the equator commutes with a linear isometry
(`TauCeti.equatorHomotopyEquiv_comp_restrict_unitSphereMap`, from
`SymplecticGeometry.AlgebraicTopology.Sphere.Equator`). The structure of the induction
follows Tau Ceti's `TauCeti.reducedSingularHomologySphereIso_hom_naturality` and
`TauCeti.reducedSingularHomologySphereSuccIso_hom_naturality`, which compare the generators along
a linear isometry within one universe.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, the homology of
  spheres by the Mayer–Vietoris sequence.
-/

public section

open CategoryTheory Limits Metric AlgebraicTopology

universe w v u u' v'

namespace TauCeti

-- Fix the scalar field when synthesizing torsion-freeness for the cover of a sphere by the
-- complements of two antipodal points, as Tau Ceti's `TauCeti.AlgebraicTopology.Singular.Sphere`
-- does.
local instance {E : Type*} [AddCommGroup E] [Module ℝ E] : HasUniqueDiv E :=
  .of_isTorsionFree ℝ E

section Suspension

variable {C : Type u'} [Category.{v'} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The suspension isomorphism `H̃ₖ₊₁(S) ≅ H̃ₖ(S ∩ pᗮ)`, read in ordinary homology: followed by the
inclusion of reduced homology, it is the inclusion of reduced homology followed by the
Mayer–Vietoris connecting morphism of the cover of `S` by the complements of `p` and `-p` and by
the map induced by the projection onto the equator. -/
lemma reducedSingularHomologySphereSuccIso_hom_comp_ι (p : sphere (0 : E) 1) (k : ℕ) :
    (reducedSingularHomologySphereSuccIso R p k).hom ≫
        (reducedSingularHomologyι R k).app (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) =
      (reducedSingularHomologyι R (k + 1)).app (TopCat.of (sphere (0 : E) 1)) ≫
        TopCat.mayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero p) (k + 1) k rfl ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (equatorHomotopyEquiv p).toFun)) R k := by
  have hι := (reducedSingularHomologyι R k).naturality
    (TopCat.ofHom (equatorHomotopyEquiv p).toFun)
  rw [reducedSingularHomologySphereSuccIso_hom, Category.assoc]
  -- The naturality square of the inclusion ends in ordinary homology, which is the source of the
  -- connecting morphism only up to unfolding, so the squares are composed as terms.
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hι).trans
    (TopCat.reducedMayerVietorisδ_comp_ι_assoc ..)))

/-- `reducedSingularHomologySphereSuccIso_hom_comp_ι` followed by a further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
lemma reducedSingularHomologySphereSuccIso_hom_comp_ι_assoc (p : sphere (0 : E) 1) (k : ℕ)
    {Z : _} (g' : _ ⟶ Z) :
    (reducedSingularHomologySphereSuccIso R p k).hom ≫
        (reducedSingularHomologyι R k).app (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) ≫ g' =
      (reducedSingularHomologyι R (k + 1)).app (TopCat.of (sphere (0 : E) 1)) ≫
        TopCat.mayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero p) (k + 1) k rfl ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (equatorHomotopyEquiv p).toFun)) R k ≫
          g' :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (reducedSingularHomologySphereSuccIso_hom_comp_ι ..) g').trans <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
      Category.assoc _ _ _

/-- The generator of the homology of a sphere selected by an orthonormal basis `b`, read in
ordinary homology, is carried by the Mayer–Vietoris connecting morphism of the cover of the sphere
by the complements of `± b (Fin.last _)`, followed by the projection onto the equator, to the
generator of the equator selected by the remaining basis vectors `b.orthogonalLast`. -/
lemma reducedSingularHomologySphereIso_inv_ι_mayerVietorisδ_homologyMap {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 2)) ℝ E) :
    (reducedSingularHomologySphereIso R b).inv ≫
        (reducedSingularHomologyι R (n + 1)).app (TopCat.of (sphere (0 : E) 1)) ≫
        TopCat.mayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero ⟨b (Fin.last _), by simp⟩)
          (n + 1) n rfl ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopCat.ofHom (equatorHomotopyEquiv ⟨b (Fin.last _), by simp⟩).toFun)) R n =
      (reducedSingularHomologySphereIso R b.orthogonalLast).inv ≫
        (reducedSingularHomologyι R n).app _ := by
  rw [← reducedSingularHomologySphereSuccIso_hom_comp_ι, reducedSingularHomologySphereIso_succ,
    Iso.trans_inv]
  -- The suspension isomorphism ends in reduced homology, and the inclusion into ordinary homology
  -- in its `toSSet` form only up to unfolding, so the cancellation is composed as a term.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))

/-- `reducedSingularHomologySphereIso_inv_ι_mayerVietorisδ_homologyMap` followed by a
further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
lemma reducedSingularHomologySphereIso_inv_ι_mayerVietorisδ_homologyMap_assoc {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 2)) ℝ E) {Z : _} (g' : _ ⟶ Z) :
    (reducedSingularHomologySphereIso R b).inv ≫
        (reducedSingularHomologyι R (n + 1)).app (TopCat.of (sphere (0 : E) 1)) ≫
        TopCat.mayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero ⟨b (Fin.last _), by simp⟩)
          (n + 1) n rfl ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopCat.ofHom (equatorHomotopyEquiv ⟨b (Fin.last _), by simp⟩).toFun)) R n ≫ g' =
      (reducedSingularHomologySphereIso R b.orthogonalLast).inv ≫
        (reducedSingularHomologyι R n).app _ ≫ g' :=
  ((Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
   (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
   Category.assoc _ _ _).symm.trans <|
    (eq_whisker (reducedSingularHomologySphereIso_inv_ι_mayerVietorisδ_homologyMap ..) g').trans <|
      Category.assoc _ _ _


/-- The Mayer–Vietoris connecting morphism of the cover of a sphere by the complements of `p` and
`-p`, followed by the map induced by the projection onto the equator, is a monomorphism out of
ordinary homology in positive degree. -/
lemma mono_mayerVietorisδ_comp_homologyMap_equatorHomotopyEquiv (p : sphere (0 : E) 1)
    (k : ℕ) :
    Mono (TopCat.mayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
        isOpen_compl_singleton isOpen_compl_singleton
        (compl_singleton_union_compl_singleton_neg one_ne_zero p) (k + 1) k rfl ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (equatorHomotopyEquiv p).toFun)) R k) := by
  have hι : IsIso ((reducedSingularHomologyι R (k + 1)).app (TopCat.of (sphere (0 : E) 1))) := by
    have := ((reducedSingularHomologySuccIso R k).app (TopCat.of (sphere (0 : E) 1))).isIso_hom
    rwa [Iso.app_hom, reducedSingularHomologySuccIso_hom] at this
  have hm := (inferInstance : Mono ((reducedSingularHomologySphereSuccIso R p k).hom ≫
    (reducedSingularHomologyι R k).app (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))))
  rw [reducedSingularHomologySphereSuccIso_hom_comp_ι] at hm
  exact (@mono_comp_iff_of_isIso _ _ _ _ _ _ hι _).1 hm

end Suspension

section ULift

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : Type (max v u)}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The map from the universe lift of the unit sphere of `E` to the unit sphere of `F` that a
linear isometry `f : E →ₗᵢ[ℝ] F` induces. -/
noncomputable def _root_.LinearIsometry.uliftUnitSphereHom (f : E →ₗᵢ[ℝ] F) :
    TopCat.uliftFunctor.{u}.obj (TopCat.of (sphere (0 : E) 1)) ⟶ TopCat.of (sphere (0 : F) 1) :=
  TopCat.ofHom ((⟨f.unitSphereMap, f.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : F) 1)).comp
    (TopCat.of (sphere (0 : E) 1)).uliftFunctorObjHomeo.{u}.symm.toContinuousMap)

/-- On points, `LinearIsometry.uliftUnitSphereHom` is `f.unitSphereMap` at the point of the unit
sphere of `E` that a point of its universe lift comes from.

The left side names the type of continuous maps explicitly, as
`TopCat.uliftFunctorObjSubtypeHom_apply` does, so that its key for `simp` matches the term in a
goal. -/
@[simp]
lemma _root_.LinearIsometry.uliftUnitSphereHom_apply (f : E →ₗᵢ[ℝ] F)
    (x : TopCat.uliftFunctor.{u}.obj (TopCat.of (sphere (0 : E) 1))) :
    @DFunLike.coe C(TopCat.uliftFunctor.{u}.obj (TopCat.of (sphere (0 : E) 1)), sphere (0 : F) 1)
        _ _ _ (ConcreteCategory.hom f.uliftUnitSphereHom) x =
      f.unitSphereMap ((TopCat.of (sphere (0 : E) 1)).uliftFunctorObjHomeo.symm x) :=
  (rfl)

variable {k : Type w} [Ring k] (M : ModuleCat.{v} k)

/-- The suspension step across universes. Let `f : E →ₗᵢ[ℝ] F` be a linear isometry taking the
pole `p` to the pole `q`. The universe lift of the Mayer–Vietoris connecting morphism of the cover
of the unit sphere of `E` by the complements of `± p`, followed by the projection onto the
equator, then the comparison `TopCat.uliftSingularHomologyIso` and the map of lifted spheres
induced by the restriction `f.orthogonalComplementSingletonMap` of `f`, is the comparison followed
by the map of lifted spheres induced by `f`, the connecting morphism of the cover of the unit
sphere of `F` by the complements of `± q`, and the projection onto its equator. -/
@[reassoc]
theorem map_mayerVietorisδ_homologyMap_comp_uliftSingularHomologyIso_hom (f : E →ₗᵢ[ℝ] F)
    {p : sphere (0 : E) 1} {q : sphere (0 : F) 1} (hpq : f p = q) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map
        (TopCat.mayerVietorisδ M (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero p) (n + 1) n rfl ≫
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (equatorHomotopyEquiv p).toFun)) M n) ≫
        ((TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)).uliftSingularHomologyIso M n).hom ≫
        SSet.homologyMap
          (TopCat.toSSet.map (f.orthogonalComplementSingletonMap hpq).uliftUnitSphereHom) _ n =
      ((TopCat.of (sphere (0 : E) 1)).uliftSingularHomologyIso M (n + 1)).hom ≫
        SSet.homologyMap (TopCat.toSSet.map f.uliftUnitSphereHom.{v, u}) _ (n + 1) ≫
        TopCat.mayerVietorisδ ((ModuleCat.uliftFunctor.{u} k).obj M)
          (X := TopCat.of (sphere (0 : F) 1)) isOpen_compl_singleton isOpen_compl_singleton
          (compl_singleton_union_compl_singleton_neg one_ne_zero q) (n + 1) n rfl ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (equatorHomotopyEquiv q).toFun)) _ n := by
  set M' := (ModuleCat.uliftFunctor.{u} k).obj M
  set e := (TopCat.of (sphere (0 : E) 1)).uliftFunctorObjHomeo.{u}
  have hp := f.mapsTo_unitSphereMap_compl_singleton hpq
  have hn := f.mapsTo_unitSphereMap_compl_singleton (p := -p) (q := -q) (by simp [hpq])
  have hU : Set.MapsTo f.uliftUnitSphereHom.{v, u} (e.symm ⁻¹' {p}ᶜ) {q}ᶜ := fun x hx ↦ by
    rw [f.uliftUnitSphereHom_apply]
    exact hp hx
  have hV : Set.MapsTo f.uliftUnitSphereHom.{v, u} (e.symm ⁻¹' {-p}ᶜ) {-q}ᶜ := fun x hx ↦ by
    rw [f.uliftUnitSphereHom_apply]
    exact hn hx
  -- The equator square, read through the lifts of the spaces.
  have hC : TopCat.uliftFunctorObjSubtypeHom
        ((TopCat.mapsTo_uliftFunctorObjHomeo_preimage_symm (X := TopCat.of (sphere (0 : E) 1))
          {p}ᶜ).inter_inter
          (TopCat.mapsTo_uliftFunctorObjHomeo_preimage_symm (X := TopCat.of (sphere (0 : E) 1))
            {-p}ᶜ)) ≫
        TopCat.restrictMapsTo f.uliftUnitSphereHom (hU.inter_inter hV) ≫
        TopCat.ofHom (equatorHomotopyEquiv q).toFun =
      TopCat.uliftFunctor.{u}.map (TopCat.ofHom (equatorHomotopyEquiv p).toFun) ≫
        (f.orthogonalComplementSingletonMap hpq).uliftUnitSphereHom := by
    ext x
    obtain ⟨x, rfl⟩ :=
      (TopCat.of ↥(({p}ᶜ : Set (sphere (0 : E) 1)) ∩ {-p}ᶜ)).uliftFunctorObjHomeo.{u}.surjective x
    simp only [CategoryTheory.comp_apply, LinearIsometry.uliftUnitSphereHom_apply]
    rw [TopCat.uliftFunctorObjHomeo_symm_naturality_apply, TopCat.uliftFunctorObjSubtypeHom_apply]
    have := DFunLike.congr_fun
      (equatorHomotopyEquiv_comp_restrict_unitSphereMap f hpq) x
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this
    simp only [Homeomorph.symm_apply_apply, TopCat.hom_ofHom]
    -- Both sides are now the radial projection of `f x` onto the equator of `q`; it remains to
    -- identify the two restrictions of `f` at `x`.
    refine (congrArg (fun y ↦ (((equatorHomotopyEquiv q).toFun y : (ℝ ∙ (q : F))ᗮ) : F))
      (Subtype.ext ?_)).trans
      (congrArg (fun z : sphere (0 : (ℝ ∙ (q : F))ᗮ) 1 ↦ ((z : (ℝ ∙ (q : F))ᗮ) : F)) this)
    rw [TopCat.coe_restrictMapsTo_apply, Set.MapsTo.val_restrict_apply,
      f.uliftUnitSphereHom_apply, Homeomorph.symm_apply_apply]
  have hC' := congrArg (fun φ ↦ SSet.homologyMap (TopCat.toSSet.map φ) M' n) hC
  simp only [Functor.map_comp, SSet.homologyMap_comp] at hC'
  symm
  rw [← TopCat.mayerVietorisδ_naturality_assoc M'
      (isOpen_compl_singleton.preimage e.symm.continuous)
      (isOpen_compl_singleton.preimage e.symm.continuous)
      (by rw [← Set.preimage_union, compl_singleton_union_compl_singleton_neg one_ne_zero p,
        Set.preimage_univ])
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero q) _ hU hV (n + 1) n rfl,
    ← TopCat.map_mayerVietorisδ_comp_uliftSingularHomologyIso_hom_assoc
      (X := TopCat.of (sphere (0 : E) 1)) isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) M (n + 1) n rfl,
    ContinuousMap.mk_restrict_eq_restrictMapsTo, ← TopCat.restrictMapsTo_def, hC',
    ← TopCat.map_homologyMap_comp_uliftSingularHomologyIso_hom_assoc,
    ← Functor.map_comp_assoc]

/-- **The generators of the homology of spheres correspond across universes.** Let
`f : E →ₗᵢ[ℝ] F` be a linear isometry from a real inner product space `E : Type v` to one
`F : Type (max v u)`, and let `b` and `c` be orthonormal bases of `E` and `F`, indexed by
`Fin (n + 1)`, with `f (b i) = c i` for every `i`. Then the universe lift of the generator of
`H̃ₙ(S(E); M)` selected by `b`, read in ordinary homology, followed by the comparison
`TopCat.uliftSingularHomologyIso` and by the map `f.uliftUnitSphereHom` induced by `f` from the
lift of the unit sphere of `E` to the unit sphere of `F`, is the generator of `H̃ₙ(S(F); M')`
selected by `c`, read in ordinary homology, where `M'` is the universe lift of `M`. For `c` one may
take `b.map e`, for a linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
theorem map_reducedSingularHomologySphereIso_inv_ι_comp_uliftSingularHomologyIso_hom {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (c : OrthonormalBasis (Fin (n + 1)) ℝ F)
    (f : E →ₗᵢ[ℝ] F) (hf : ∀ i, f (b i) = c i) :
    (ModuleCat.uliftFunctor.{u} k).map ((reducedSingularHomologySphereIso M b).inv ≫
        (reducedSingularHomologyι M n).app (TopCat.of (sphere (0 : E) 1))) ≫
        ((TopCat.of (sphere (0 : E) 1)).uliftSingularHomologyIso M n).hom ≫
        SSet.homologyMap (TopCat.toSSet.map f.uliftUnitSphereHom.{v, u}) _ n =
      (reducedSingularHomologySphereIso ((ModuleCat.uliftFunctor.{u} k).obj M) c).inv ≫
        (reducedSingularHomologyι _ n).app (TopCat.of (sphere (0 : F) 1)) := by
  induction n generalizing E F with
  | zero =>
    rw [reducedSingularHomologySphereIso_inv_ι, reducedSingularHomologySphereIso_inv_ι,
      Functor.map_sub, Preadditive.sub_comp]
    -- The comparison and the map of spheres carry the class of a point to the class of its image.
    -- Singular homology is the homology of the singular simplicial set only up to unfolding, so
    -- the two steps are composed as terms.
    congr 1 <;>
    · refine (TopCat.map_singularHomology₀Section_comp_uliftSingularHomologyIso_hom_assoc
        _ M _ _).trans ((singularHomology₀Section_naturality _ _ _).trans
          (congrArg _ (Subtype.ext ?_)))
      simp [hf]
  | succ n ih =>
    have hpq : f (⟨b (Fin.last _), by simp⟩ : sphere (0 : E) 1) =
        (⟨c (Fin.last _), by simp⟩ : sphere (0 : F) 1) :=
      hf _
    have hf' (i : Fin (n + 1)) :
        f.orthogonalComplementSingletonMap hpq (b.orthogonalLast i) = c.orthogonalLast i :=
      Subtype.ext (by simp [hf])
    have hm := mono_mayerVietorisδ_comp_homologyMap_equatorHomotopyEquiv
      ((ModuleCat.uliftFunctor.{u} k).obj M) ⟨c (Fin.last _), by simp⟩ n
    refine (@cancel_mono _ _ _ _ _ _ hm _ _).1 ?_
    -- The composites meet ordinary homology in its two definitionally equal forms, so the steps
    -- are composed as terms.
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (map_mayerVietorisδ_homologyMap_comp_uliftSingularHomologyIso_hom M f hpq n).symm)).trans
      ((Category.assoc _ _ _).symm.trans ((((Functor.map_comp _ _ _).symm.trans
        (congrArg (ModuleCat.uliftFunctor.{u} k).map ((Category.assoc _ _ _).trans
          (reducedSingularHomologySphereIso_inv_ι_mayerVietorisδ_homologyMap M b)))) =≫ _).trans
        ((ih _ _ _ hf').trans ((Category.assoc _ _ _).trans
          (reducedSingularHomologySphereIso_inv_ι_mayerVietorisδ_homologyMap _ c)).symm))))

/-- `map_reducedSingularHomologySphereIso_inv_ι_comp_uliftSingularHomologyIso_hom` followed by a
further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
theorem map_reducedSingularHomologySphereIso_inv_ι_comp_uliftSingularHomologyIso_hom_assoc {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (c : OrthonormalBasis (Fin (n + 1)) ℝ F)
    (f : E →ₗᵢ[ℝ] F) (hf : ∀ i, f (b i) = c i) {Z : _} (g' : _ ⟶ Z) :
    (ModuleCat.uliftFunctor.{u} k).map ((reducedSingularHomologySphereIso M b).inv ≫
        (reducedSingularHomologyι M n).app (TopCat.of (sphere (0 : E) 1))) ≫
        ((TopCat.of (sphere (0 : E) 1)).uliftSingularHomologyIso M n).hom ≫
        SSet.homologyMap (TopCat.toSSet.map f.uliftUnitSphereHom.{v, u}) _ n ≫ g' =
      (reducedSingularHomologySphereIso ((ModuleCat.uliftFunctor.{u} k).obj M) c).inv ≫
        (reducedSingularHomologyι _ n).app (TopCat.of (sphere (0 : F) 1)) ≫ g' :=
  ((Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
   Category.assoc _ _ _).symm.trans <|
    (eq_whisker
      (map_reducedSingularHomologySphereIso_inv_ι_comp_uliftSingularHomologyIso_hom (hf := hf) ..)
        g').trans <|
      Category.assoc _ _ _

end ULift

end TauCeti

end
