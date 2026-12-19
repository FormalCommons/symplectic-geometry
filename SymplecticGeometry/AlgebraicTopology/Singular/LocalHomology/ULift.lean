/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
public import SymplecticGeometry.AlgebraicTopology.Singular.SphereULift
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients

/-!
# Local homology generators across universes

Let `E : Type v` and `F : Type (max v u)` be real inner product spaces and `f : E →ₗᵢ[ℝ] F` a
linear isometry. It induces a map of pairs `LinearIsometry.uliftComplZeroPairHom` from the universe
lift of `(E, E ∖ {0})` to `(F, F ∖ {0})`, compatibly with the maps of pairs of continuous linear
equivalences (`LinearIsometry.uliftFunctor_map_complZeroPairIso_hom_comp_uliftComplZeroPairHom`).
This file shows that the comparison of relative singular homology across universes
`TopPair.uliftSingularHomologyIso`, followed by this map, carries the local homology generators
at `0` to each other, with sign `+1`:

* in dimension `n + 1`, for orthonormal bases `b` of `E` and `c` of `F` with `f (b i) = c i`, the
  generator of `Hₙ₊₁(E, E ∖ {0}; M)` selected by the orientation of `b` in the identity chart
  (`TauCeti.singularHomologyComplSingletonIsoOfOrientation`) goes to the generator of
  `Hₙ₊₁(F, F ∖ {0}; M')` selected by the orientation of `c`, where `M'` is the universe lift of the
  coefficient module `M`
  (`map_singularHomologyComplSingletonIsoOfOrientation_inv_comp_uliftSingularHomologyIso_hom`);
* in every dimension, the class of the point `0` goes to the class of the point `0`
  (`TauCeti.map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom`),
  a case of the same statement for any pair and any point
  (`TopPair.map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom`).

For `E = EuclideanSpace ℝ (ULift.{v} (Fin (n + 1)))`, `F = EuclideanSpace ℝ (ULift.{max v u}
(Fin (n + 1)))` and the isometry that relabels the coordinates, this says that Tau Ceti's standard
generators `TauCeti.stdULiftLocalHomologyIso` correspond
(`TauCeti.map_stdULiftLocalHomologyIso_inv_comp_uliftSingularHomologyIso_hom`); with coefficients
`ULift ℤ`, the comparison and the map of pairs followed by the change of coefficients from
`ULift (ULift ℤ)` to `ULift ℤ`, named `LinearIsometry.uliftComplZeroHomologyMap`, send the
generator at `1` to the generator at `1`
(`TauCeti.uliftComplZeroHomologyMap_up_stdULiftLocalHomologyIso_inv`). For any linear isometry
`f`, this map sends the class of the point `0` to the class of the point `0`
(`LinearIsometry.uliftComplZeroHomologyMap_up_singularHomology₀Section_apply`), and after the
universe lift of the map in homology of a continuous linear equivalence `e` it is the map of the
composite of `f` with `e`
(`LinearIsometry.map_singularHomologyMap_complZeroPairIso_hom_comp_uliftComplZeroHomologyMap`).

The proof in positive dimension follows the definition of the generators: the generator selected
by an orientation is read off, through the connecting morphism of the pair and radial projection
onto the unit sphere (`TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom`), from the
generator of the homology of the unit sphere. The comparison commutes with the connecting
morphism (`TopPair.map_singularHomologyδ_comp_uliftSingularHomologyIso_hom`), radial projection
commutes with `f`, and the generators of the spheres correspond across universes
(`TauCeti.map_reducedSingularHomologySphereIso_inv_ι_comp_uliftSingularHomologyIso_hom`). The
structure of the argument is that of Tau Ceti's
`singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyMap_diskBoundaryPairToComplZero`,
which reads the disk generator through the same connecting morphism and sphere generator.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (local homology
  and the homology of spheres) and Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module

universe w v u v' u₁ u₂

namespace TauCeti

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : Type (max v u)}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The map of pairs from the universe lift of `(E, E ∖ {0})` to `(F, F ∖ {0})` that a linear
isometry `f : E →ₗᵢ[ℝ] F` induces: the isomorphism `TopPair.uliftFunctorObjOfSubsetIso` with the
pair of the lift of `E` and the preimage of `E ∖ {0}`, followed by the map of pairs that `f` induces
on the lift of `E`. -/
def _root_.LinearIsometry.uliftComplZeroPairHom (f : E →ₗᵢ[ℝ] F) :
    TopPair.uliftFunctor.{v, u}.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))) ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F)) :=
  (TopPair.uliftFunctorObjOfSubsetIso ({0}ᶜ : Set (TopCat.of E))).hom ≫
    TopPair.ofSubsetMap
      (TopCat.ofHom ((⟨f, f.continuous⟩ : C(E, F)).comp
        (TopCat.of E).uliftFunctorObjHomeo.{u}.symm.toContinuousMap))
      fun _ hx h ↦ hx (f.injective (h.trans f.map_zero.symm))

/-- The definition of `LinearIsometry.uliftComplZeroPairHom`. -/
lemma _root_.LinearIsometry.uliftComplZeroPairHom_def (f : E →ₗᵢ[ℝ] F) :
    f.uliftComplZeroPairHom =
      (TopPair.uliftFunctorObjOfSubsetIso ({0}ᶜ : Set (TopCat.of E))).hom ≫
        TopPair.ofSubsetMap (B' := ({0}ᶜ : Set (TopCat.of F)))
          (TopCat.ofHom ((⟨f, f.continuous⟩ : C(E, F)).comp
            (TopCat.of E).uliftFunctorObjHomeo.{u}.symm.toContinuousMap))
          fun _ hx h ↦ hx (f.injective (h.trans f.map_zero.symm)) :=
  (rfl)

/-- On the ambient spaces, `LinearIsometry.uliftComplZeroPairHom` is `f` at the point that a point
of the universe lift comes from. -/
lemma _root_.LinearIsometry.uliftComplZeroPairHom_fst_apply (f : E →ₗᵢ[ℝ] F)
    (x : TopCat.uliftFunctor.{u}.obj (TopCat.of E)) :
    TopPair.Hom.fst f.uliftComplZeroPairHom x = f ((TopCat.of E).uliftFunctorObjHomeo.symm x) := by
  simp only [f.uliftComplZeroPairHom_def, TopPair.Hom.fst_comp,
    TopPair.uliftFunctorObjOfSubsetIso_hom_fst, Category.id_comp]
  exact TopPair.ofSubsetMap_fst_apply _ _ x

/-- On the punctured spaces, `LinearIsometry.uliftComplZeroPairHom` is `f` at the point that a
point of the universe lift comes from. -/
lemma _root_.LinearIsometry.coe_uliftComplZeroPairHom_snd_apply (f : E →ₗᵢ[ℝ] F)
    (x : TopCat.uliftFunctor.{u}.obj (TopCat.of ({0}ᶜ : Set E))) :
    (TopPair.Hom.snd f.uliftComplZeroPairHom x).val =
      f ((TopCat.of ({0}ᶜ : Set E)).uliftFunctorObjHomeo.symm x) := by
  rw [f.uliftComplZeroPairHom_def]
  refine (TopPair.ofSubsetMap_snd_apply _ _ (TopPair.Hom.snd
    (TopPair.uliftFunctorObjOfSubsetIso ({0}ᶜ : Set (TopCat.of E))).hom x)).trans ?_
  rw [TopPair.coe_uliftFunctorObjOfSubsetIso_hom_snd_apply]
  simp

/-- `LinearIsometry.uliftComplZeroPairHom` after the universe lift of the map of pairs of a
continuous linear equivalence: if `g ∘ e = f`, then lifting the map of pairs of `e` and following it
by the map of pairs of `g` is the map of pairs of `f`. -/
lemma _root_.LinearIsometry.uliftFunctor_map_complZeroPairIso_hom_comp_uliftComplZeroPairHom
    {E' : Type v} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (e : E ≃L[ℝ] E')
    (g : E' →ₗᵢ[ℝ] F) (f : E →ₗᵢ[ℝ] F) (h : ∀ x, g (e x) = f x) :
    TopPair.uliftFunctor.{v, u}.map e.complZeroPairIso.hom ≫ g.uliftComplZeroPairHom =
      f.uliftComplZeroPairHom := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  obtain ⟨x, rfl⟩ :=
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).fst.uliftFunctorObjHomeo.{u}.surjective x
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, g.uliftComplZeroPairHom_fst_apply,
    f.uliftComplZeroPairHom_fst_apply, TopPair.uliftFunctor_map_fst,
    TopCat.uliftFunctorObjHomeo_symm_naturality_apply,
    Homeomorph.symm_apply_apply, ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply, h]
  exact congrArg f ((TopCat.uliftFunctorObjHomeo.{u} _).symm_apply_apply x).symm

/-- Radial projection onto the unit sphere commutes with `LinearIsometry.uliftComplZeroPairHom`
and `LinearIsometry.uliftUnitSphereHom`. -/
lemma _root_.LinearIsometry.uliftComplZeroPairHom_snd_comp_complSingletonHomotopyEquivSphere
    (f : E →ₗᵢ[ℝ] F) :
    TopPair.Hom.snd f.uliftComplZeroPairHom ≫
        TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : F)).toFun =
      TopCat.uliftFunctor.{u}.map (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun) ≫
        f.uliftUnitSphereHom := by
  ext x
  obtain ⟨x, rfl⟩ := (TopCat.of ({0}ᶜ : Set E)).uliftFunctorObjHomeo.{u}.surjective x
  simp only [CategoryTheory.comp_apply, LinearIsometry.uliftUnitSphereHom_apply]
  rw [TopCat.uliftFunctorObjHomeo_symm_naturality_apply, Homeomorph.symm_apply_apply]
  simp only [TopCat.hom_ofHom, LinearIsometry.coe_unitSphereMap_apply]
  -- The points of the punctured spaces are typed through the pairs, which have them as subspaces
  -- only after unfolding `TopPair.ofSubset`.
  erw [coe_complSingletonHomotopyEquivSphere_apply, coe_complSingletonHomotopyEquivSphere_apply]
  rw [f.coe_uliftComplZeroPairHom_snd_apply, Homeomorph.symm_apply_apply]
  simp

section Refl

variable {C : Type u₁} [Category.{u₂} C] [HasCoproducts.{v} C] [Abelian C] (R : C)

/-- The inverse of the oriented local homology isomorphism `Hₙ₊₁(E, E ∖ {p}; R) ≅ R` of the
identity chart at `p`, followed by the reduced connecting morphism of the pair and radial
projection about `p` onto the unit sphere, is the inverse of the isomorphism
`H̃ₙ(Sⁿ; R) ≅ R` selected by the same orientation. -/
@[reassoc]
lemma singularHomologyComplSingletonIsoOfOrientation_refl_inv_reducedSingularHomologyδ {p : E}
    (hp : p ∈ (OpenPartialHomeomorph.refl E).source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl E) hp o
        hE).inv ≫
      (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of E))).reducedSingularHomologyδ R n ≫
        (reducedSingularHomologyFunctor R n).map
          (TopCat.ofHom (complSingletonHomotopyEquivSphere p).toFun) =
      (reducedSingularHomologySphereIsoOfOrientation R o hE).inv := by
  rw [← cancel_mono (reducedSingularHomologySphereIsoOfOrientation R o hE).hom, Iso.inv_hom_id,
    Category.assoc, Category.assoc,
    ← singularHomologyComplSingletonIsoOfOrientation_refl_hom R hp, Iso.inv_hom_id]

end Refl

variable {k : Type w} [Ring k] (M : ModuleCat.{v} k)

-- The pair `(V, V ∖ {0})` has the punctured space as its subspace only up to unfolding
-- `TopPair.ofSubset`, so `TopPair.reducedSingularHomologyδ_comp_ι` is restated at the punctured
-- space, followed by a map out of it, for `rw`.
private lemma reducedSingularHomologyδ_ι_homologyMap_complZero {V : Type v'}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (N : ModuleCat.{v'} k) (n : ℕ)
    {Y : TopCat.{v'}} (g : TopCat.of ({0}ᶜ : Set V) ⟶ Y) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))).reducedSingularHomologyδ N n ≫
        (reducedSingularHomologyι N n).app (TopCat.of ({0}ᶜ : Set V)) ≫
          ((AlgebraicTopology.singularHomologyFunctor _ n).obj N).map g =
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))).singularHomologyδ N (n + 1) n ≫
        SSet.homologyMap (TopCat.toSSet.map g) N n :=
  TopPair.reducedSingularHomologyδ_comp_ι_assoc _ _ _ _

/-- **Local homology generators across universes.** Let `f : E →ₗᵢ[ℝ] F` be a linear isometry
from a real inner product space `E : Type v` to one `F : Type (max v u)`, both of dimension
`n + 1`, and let `b` and `c` be orthonormal bases of `E` and `F`, of orientations `o` and `o'`,
with `f (b i) = c i` for every `i`. Then the universe lift of the generator of
`Hₙ₊₁(E, E ∖ {0}; M)` selected by `o`, followed by the comparison
`TopPair.uliftSingularHomologyIso` and the map of pairs `f.uliftComplZeroPairHom`, is the generator
of `Hₙ₊₁(F, F ∖ {0}; M')` selected by `o'`, where `M'` is the universe lift of `M`. -/
@[reassoc]
theorem map_singularHomologyComplSingletonIsoOfOrientation_inv_comp_uliftSingularHomologyIso_hom
    {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (c : OrthonormalBasis (Fin (n + 1)) ℝ F)
    (f : E →ₗᵢ[ℝ] F) (hf : ∀ i, f (b i) = c i) {o : Orientation ℝ E (Fin (n + 1))}
    {o' : Orientation ℝ F (Fin (n + 1))} (hb : b.toBasis.orientation = o)
    (hc : c.toBasis.orientation = o') (hE : finrank ℝ E = n + 1) (hF : finrank ℝ F = n + 1) :
    (ModuleCat.uliftFunctor.{u} k).map
        (singularHomologyComplSingletonIsoOfOrientation M (OpenPartialHomeomorph.refl E)
          (OpenPartialHomeomorph.mem_refl_source 0) o hE).inv ≫
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).uliftSingularHomologyIso M (n + 1)).hom ≫
        TopPair.singularHomologyMap f.uliftComplZeroPairHom _ (n + 1) =
      (singularHomologyComplSingletonIsoOfOrientation ((ModuleCat.uliftFunctor.{u} k).obj M)
        (OpenPartialHomeomorph.refl F) (OpenPartialHomeomorph.mem_refl_source 0) o' hF).inv := by
  have hι := (reducedSingularHomologyι M n).naturality
    (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun)
  have hι' := (reducedSingularHomologyι ((ModuleCat.uliftFunctor.{u} k).obj M) n).naturality
    (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : F)).toFun)
  -- The generator of `E`, followed by the connecting morphism and radial projection, is the
  -- generator of the sphere of `E`, read in ordinary homology.
  have hgen : (singularHomologyComplSingletonIsoOfOrientation M (OpenPartialHomeomorph.refl E)
        (OpenPartialHomeomorph.mem_refl_source 0) o hE).inv ≫
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomologyδ M (n + 1) n ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun)) M n =
      (reducedSingularHomologySphereIso M b).inv ≫ (reducedSingularHomologyι M n).app _ := by
    rw [← reducedSingularHomologySphereIsoOfOrientation_eq M o hE b hb,
      ← singularHomologyComplSingletonIsoOfOrientation_refl_inv_reducedSingularHomologyδ_assoc M
        (OpenPartialHomeomorph.mem_refl_source 0),
      hι, reducedSingularHomologyδ_ι_homologyMap_complZero]
    -- The two sides differ only in how the homology of the punctured space is written, as that of
    -- the subspace of the pair or as that of the space.
    rfl
  -- The same composite for `F`, after the comparison and the map of pairs.
  have key : (ModuleCat.uliftFunctor.{u} k).map
        (singularHomologyComplSingletonIsoOfOrientation M (OpenPartialHomeomorph.refl E)
          (OpenPartialHomeomorph.mem_refl_source 0) o hE).inv ≫
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).uliftSingularHomologyIso M (n + 1)).hom ≫
        TopPair.singularHomologyMap f.uliftComplZeroPairHom _ (n + 1) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).reducedSingularHomologyδ
          ((ModuleCat.uliftFunctor.{u} k).obj M) n ≫
        (reducedSingularHomologyFunctor ((ModuleCat.uliftFunctor.{u} k).obj M) n).map
          (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : F)).toFun) =
      (reducedSingularHomologySphereIso ((ModuleCat.uliftFunctor.{u} k).obj M) c).inv := by
    rw [← cancel_mono ((reducedSingularHomologyι ((ModuleCat.uliftFunctor.{u} k).obj M) n).app _),
      Category.assoc, Category.assoc, Category.assoc, Category.assoc, hι',
      reducedSingularHomologyδ_ι_homologyMap_complZero]
    have h₁ := reassoc_of% (TopPair.singularHomologyδ_naturality
      (R := (ModuleCat.uliftFunctor.{u} k).obj M) (f := f.uliftComplZeroPairHom) (n + 1) n)
    have h₂ : SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f.uliftComplZeroPairHom))
          ((ModuleCat.uliftFunctor.{u} k).obj M) n ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : F)).toFun))
          ((ModuleCat.uliftFunctor.{u} k).obj M) n =
        SSet.homologyMap (TopCat.toSSet.map (TopCat.uliftFunctor.{u}.map
          (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun)))
          ((ModuleCat.uliftFunctor.{u} k).obj M) n ≫
        SSet.homologyMap (TopCat.toSSet.map f.uliftUnitSphereHom)
          ((ModuleCat.uliftFunctor.{u} k).obj M) n := by
      rw [← SSet.homologyMap_comp, ← Functor.map_comp,
        f.uliftComplZeroPairHom_snd_comp_complSingletonHomotopyEquivSphere, Functor.map_comp,
        SSet.homologyMap_comp]
    -- The composites meet the homology of the punctured spaces in their two definitionally equal
    -- forms, as subspaces of pairs and as spaces, so the steps are composed as terms.
    refine Eq.trans (b := (ModuleCat.uliftFunctor.{u} k).map
        ((singularHomologyComplSingletonIsoOfOrientation M (OpenPartialHomeomorph.refl E)
          (OpenPartialHomeomorph.mem_refl_source 0) o hE).inv ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomologyδ M (n + 1) n ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun)) M n) ≫
      ((TopCat.of (sphere (0 : E) 1)).uliftSingularHomologyIso M n).hom ≫
      SSet.homologyMap (TopCat.toSSet.map f.uliftUnitSphereHom)
        ((ModuleCat.uliftFunctor.{u} k).obj M) n) ?_ ?_
    swap
    · exact (congrArg (fun φ ↦ (ModuleCat.uliftFunctor.{u} k).map φ ≫
          ((TopCat.of (sphere (0 : E) 1)).uliftSingularHomologyIso M n).hom ≫
          SSet.homologyMap (TopCat.toSSet.map f.uliftUnitSphereHom.{v, u}) _ n) hgen).trans
        (map_reducedSingularHomologySphereIso_inv_ι_comp_uliftSingularHomologyIso_hom M b c f hf)
    calc _ = (ModuleCat.uliftFunctor.{u} k).map
            (singularHomologyComplSingletonIsoOfOrientation M (OpenPartialHomeomorph.refl E)
              (OpenPartialHomeomorph.mem_refl_source 0) o hE).inv ≫
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).uliftSingularHomologyIso M (n + 1)).hom ≫
          (TopPair.uliftFunctor.{v, u}.obj
            (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E)))).singularHomologyδ
            ((ModuleCat.uliftFunctor.{u} k).obj M) (n + 1) n ≫
          SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f.uliftComplZeroPairHom))
            ((ModuleCat.uliftFunctor.{u} k).obj M) n ≫
          SSet.homologyMap (TopCat.toSSet.map
            (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : F)).toFun))
            ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
          congrArg (fun φ ↦ _ ≫ _ ≫ φ) (h₁ _).symm
      _ = (ModuleCat.uliftFunctor.{u} k).map
            (singularHomologyComplSingletonIsoOfOrientation M (OpenPartialHomeomorph.refl E)
              (OpenPartialHomeomorph.mem_refl_source 0) o hE).inv ≫
          (ModuleCat.uliftFunctor.{u} k).map
            ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomologyδ M (n + 1) n) ≫
          ((TopCat.of ({0}ᶜ : Set E)).uliftSingularHomologyIso M n).hom ≫
          SSet.homologyMap (TopCat.toSSet.map (TopCat.uliftFunctor.{u}.map
            (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun)))
            ((ModuleCat.uliftFunctor.{u} k).obj M) n ≫
          SSet.homologyMap (TopCat.toSSet.map f.uliftUnitSphereHom)
            ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
          (congrArg (fun φ ↦ _ ≫ _ ≫ _ ≫ φ) h₂).trans (congrArg (fun φ ↦ _ ≫ φ)
            ((Category.assoc _ _ _).symm.trans
              ((TopPair.map_singularHomologyδ_comp_uliftSingularHomologyIso_hom_assoc.{w, v, u}
                (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))) M (n + 1) n rfl _).trans
                (Category.assoc _ _ _))).symm)
      _ = (ModuleCat.uliftFunctor.{u} k).map
            (singularHomologyComplSingletonIsoOfOrientation M (OpenPartialHomeomorph.refl E)
              (OpenPartialHomeomorph.mem_refl_source 0) o hE).inv ≫
          (ModuleCat.uliftFunctor.{u} k).map
            ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomologyδ M (n + 1) n) ≫
          (ModuleCat.uliftFunctor.{u} k).map (SSet.homologyMap (TopCat.toSSet.map
            (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun)) M n) ≫
          ((TopCat.of (sphere (0 : E) 1)).uliftSingularHomologyIso M n).hom ≫
          SSet.homologyMap (TopCat.toSSet.map f.uliftUnitSphereHom)
            ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
          congrArg (fun φ ↦ _ ≫ _ ≫ φ)
            (TopCat.map_homologyMap_comp_uliftSingularHomologyIso_hom_assoc _ M n _).symm
      _ = (ModuleCat.uliftFunctor.{u} k).map
            ((singularHomologyComplSingletonIsoOfOrientation M (OpenPartialHomeomorph.refl E)
              (OpenPartialHomeomorph.mem_refl_source 0) o hE).inv ≫
            (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomologyδ M (n + 1) n ≫
            SSet.homologyMap (TopCat.toSSet.map
              (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun)) M n) ≫
          ((TopCat.of (sphere (0 : E) 1)).uliftSingularHomologyIso M n).hom ≫
          SSet.homologyMap (TopCat.toSSet.map f.uliftUnitSphereHom)
            ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
          ((congrArg (fun φ ↦ _ ≫ φ) (Functor.map_comp_assoc _ _ _ _).symm).trans
            (Functor.map_comp_assoc _ _ _ _).symm)
  rw [← cancel_mono (singularHomologyComplSingletonIsoOfOrientation _
      (OpenPartialHomeomorph.refl F) (OpenPartialHomeomorph.mem_refl_source 0) o' hF).hom,
    Iso.inv_hom_id, singularHomologyComplSingletonIsoOfOrientation_refl_hom _
      (OpenPartialHomeomorph.mem_refl_source _),
    reducedSingularHomologySphereIsoOfOrientation_eq _ o' hF c hc]
  simp only [Category.assoc] at key ⊢
  rw [reassoc_of% key, Iso.inv_hom_id]

/-- **The class of the origin across universes.** For a linear isometry `f : E →ₗᵢ[ℝ] F` from a
real inner product space `E : Type v` to one `F : Type (max v u)`, the universe lift of the class
in `H₀(E, E ∖ {0}; M)` of the point `0`, followed by the comparison
`TopPair.uliftSingularHomologyIso` and the map of pairs `f.uliftComplZeroPairHom`, is the class in
`H₀(F, F ∖ {0}; M')` of the point `0`, where `M'` is the universe lift of `M`. -/
@[reassoc]
theorem map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom
    (f : E →ₗᵢ[ℝ] F) :
    (ModuleCat.uliftFunctor.{u} k).map (singularHomology₀Section M (0 : TopCat.of E) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomologyπ M 0) ≫
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).uliftSingularHomologyIso M 0).hom ≫
        TopPair.singularHomologyMap f.uliftComplZeroPairHom _ 0 =
      singularHomology₀Section ((ModuleCat.uliftFunctor.{u} k).obj M) (0 : TopCat.of F) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyπ _ 0 := by
  -- The class of a point lives in the homology of the space, which is the source of the map to
  -- relative homology only up to unfolding, so the steps are composed as terms.
  refine
    (TopPair.map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom_assoc
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))) M (0 : TopCat.of E) _).trans ?_
  refine (congrArg (_ ≫ ·)
    (TopPair.singularHomologyπ_naturality (R := (ModuleCat.uliftFunctor.{u} k).obj M)
      (f := f.uliftComplZeroPairHom) 0).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (singularHomology₀Section_naturality (R := (ModuleCat.uliftFunctor.{u} k).obj M)
      (TopPair.Hom.fst f.uliftComplZeroPairHom) _)).trans ?_)
  rw [f.uliftComplZeroPairHom_fst_apply]
  exact congrArg (fun x ↦ singularHomology₀Section _ x ≫ _)
    ((congrArg f (Homeomorph.symm_apply_apply _ _)).trans f.map_zero)

/-- The map `Hₘ(E, E ∖ {0}; ULift.{v} ℤ) ⟶ Hₘ(F, F ∖ {0}; ULift.{max v u} ℤ)`, on the universe lift
of its source, that a linear isometry `f : E →ₗᵢ[ℝ] F` induces: the comparison of relative
singular homology across universes `TopPair.uliftSingularHomologyIso`, the map of pairs
`f.uliftComplZeroPairHom`, and the change of coefficients from `ULift.{u} (ULift.{v} ℤ)` to
`ULift.{max v u} ℤ` that unwraps and wraps again. -/
def _root_.LinearIsometry.uliftComplZeroHomologyMap (f : E →ₗᵢ[ℝ] F) (m : ℕ) :
    (ModuleCat.uliftFunctor.{u} ℤ).obj
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomology
          (ModuleCat.of ℤ (ULift.{v} ℤ)) m) ⟶
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology
        (ModuleCat.of ℤ (ULift.{max v u} ℤ)) m :=
  ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).uliftSingularHomologyIso
      (ModuleCat.of ℤ (ULift.{v} ℤ)) m).hom ≫
    TopPair.singularHomologyMap f.uliftComplZeroPairHom _ m ≫
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap
        (ModuleCat.ofHom ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans
          ULift.moduleEquiv.symm).toLinearMap :
          (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶
            ModuleCat.of ℤ (ULift.{max v u} ℤ)) m

/-- The definition of `LinearIsometry.uliftComplZeroHomologyMap`. -/
lemma _root_.LinearIsometry.uliftComplZeroHomologyMap_def (f : E →ₗᵢ[ℝ] F) (m : ℕ) :
    f.uliftComplZeroHomologyMap m =
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).uliftSingularHomologyIso
          (ModuleCat.of ℤ (ULift.{v} ℤ)) m).hom ≫
        TopPair.singularHomologyMap f.uliftComplZeroPairHom _ m ≫
          (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap
            (ModuleCat.ofHom ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans
              ULift.moduleEquiv.symm).toLinearMap :
              (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶
                ModuleCat.of ℤ (ULift.{max v u} ℤ)) m :=
  (rfl)

/-- **The class of the origin under `LinearIsometry.uliftComplZeroHomologyMap`.** For a linear
isometry `f : E →ₗᵢ[ℝ] F`, the map `f.uliftComplZeroHomologyMap 0` sends the universe lift of the
class of the point `0` in `H₀(E, E ∖ {0}; ULift.{v} ℤ)` to the class of the point `0` in
`H₀(F, F ∖ {0}; ULift.{max v u} ℤ)`. -/
theorem _root_.LinearIsometry.uliftComplZeroHomologyMap_up_singularHomology₀Section_apply
    (f : E →ₗᵢ[ℝ] F) :
    f.uliftComplZeroHomologyMap 0 (ULift.up.{u}
        ((singularHomology₀Section (ModuleCat.of ℤ (ULift.{v} ℤ)) (0 : TopCat.of E) ≫
          (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomologyπ _ 0) (ULift.up 1))) =
      (singularHomology₀Section (ModuleCat.of ℤ (ULift.{max v u} ℤ)) (0 : TopCat.of F) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyπ _ 0) (ULift.up 1) := by
  -- The steps below are stated for any change of coefficients `c`: the one of the definition is
  -- typed through an ascription, which `rw` does not see through.
  have key : ∀ {Z : ModuleCat.{max v u} ℤ} (c : (ModuleCat.uliftFunctor.{u} ℤ).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶ Z),
      (ModuleCat.uliftFunctor.{u} ℤ).map (singularHomology₀Section
        (ModuleCat.of ℤ (ULift.{v} ℤ)) (0 : TopCat.of E) ≫
          (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomologyπ _ 0) ≫
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).uliftSingularHomologyIso
          (ModuleCat.of ℤ (ULift.{v} ℤ)) 0).hom ≫
        TopPair.singularHomologyMap f.uliftComplZeroPairHom _ 0 ≫
        TopPair.singularHomologyCoefficientMap c (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))) 0 =
      c ≫ singularHomology₀Section Z (0 : TopCat.of F) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyπ Z 0 := by
    intro Z c
    rw [map_singularHomology₀Section_singularHomologyπ_comp_uliftSingularHomologyIso_hom_assoc,
      ← localHomologyPointClass_def, ← localHomologyPointClass_def]
    exact localHomologyPointClass_coefficient_naturality c _ _
  rw [f.uliftComplZeroHomologyMap_def]
  -- The universe lift of a linear map acts on `ULift.up x` as the map on `x`, and the change of
  -- coefficients sends `ULift.up (ULift.up 1)` to `ULift.up 1`, both by definition: the latter is
  -- built from `ULift.moduleEquiv`, which only wraps and unwraps.
  exact (ConcreteCategory.congr_hom (key _) (ULift.up (ULift.up 1))).trans
    (ConcreteCategory.comp_apply _ _ _)

/-- `LinearIsometry.uliftComplZeroHomologyMap` after the universe lift of the map in homology of
the map of pairs of a continuous linear equivalence: if `g ∘ e = f`, then lifting the map in
homology of `e` and following it by the map of `g` is the map of `f`. -/
@[reassoc]
lemma
  _root_.LinearIsometry.map_singularHomologyMap_complZeroPairIso_hom_comp_uliftComplZeroHomologyMap
    {E' : Type v} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (e : E ≃L[ℝ] E')
    (g : E' →ₗᵢ[ℝ] F) (f : E →ₗᵢ[ℝ] F) (h : ∀ x, g (e x) = f x) (m : ℕ) :
    (ModuleCat.uliftFunctor.{u} ℤ).map
        (TopPair.singularHomologyMap e.complZeroPairIso.hom (ModuleCat.of ℤ (ULift.{v} ℤ)) m) ≫
      g.uliftComplZeroHomologyMap m = f.uliftComplZeroHomologyMap m := by
  have h₁ : TopPair.singularHomologyMap (TopPair.uliftFunctor.{v, u}.map e.complZeroPairIso.hom)
        ((ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ))) m ≫
        TopPair.singularHomologyMap g.uliftComplZeroPairHom _ m =
      TopPair.singularHomologyMap f.uliftComplZeroPairHom _ m := by
    rw [← TopPair.singularHomologyMap_comp,
      g.uliftFunctor_map_complZeroPairIso_hom_comp_uliftComplZeroPairHom e f h]
  rw [g.uliftComplZeroHomologyMap_def, f.uliftComplZeroHomologyMap_def]
  -- The change of coefficients is typed through an ascription, which `rw` does not see through,
  -- so the remaining steps are composed as terms.
  exact (TopPair.map_singularHomologyMap_comp_uliftSingularHomologyIso_hom_assoc _ _ _ _).trans
    (congrArg (_ ≫ ·) ((reassoc_of% h₁) _))

section Euclidean

/-- **Tau Ceti's standard local generators across universes.** The universe lift of the generator
of `Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0}; M)` selected by the standard orientation, for
`ℝⁿ⁺¹ = EuclideanSpace ℝ (ULift.{v} (Fin (n + 1)))`, followed by the comparison
`TopPair.uliftSingularHomologyIso` and the map of pairs induced by the linear isometry onto
`EuclideanSpace ℝ (ULift.{max v u} (Fin (n + 1)))` that relabels the coordinates, is the generator
selected by the standard orientation there, with coefficients in the universe lift of `M`. The
sign is `+1`. -/
@[reassoc]
theorem map_stdULiftLocalHomologyIso_inv_comp_uliftSingularHomologyIso_hom (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (stdULiftLocalHomologyIso.{v} M n).inv ≫
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{v} (Fin (n + 1)))))))
        |>.uliftSingularHomologyIso M (n + 1)).hom ≫
        TopPair.singularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift.trans Equiv.ulift.symm :
            ULift.{v} (Fin (n + 1)) ≃ ULift.{max v u} (Fin (n + 1)))
          ).toLinearIsometry.uliftComplZeroPairHom _ (n + 1) =
      (stdULiftLocalHomologyIso.{max v u} ((ModuleCat.uliftFunctor.{u} k).obj M) n).inv :=
  map_singularHomologyComplSingletonIsoOfOrientation_inv_comp_uliftSingularHomologyIso_hom M
    ((EuclideanSpace.basisFun (ULift.{v} (Fin (n + 1))) ℝ).reindex Equiv.ulift)
    ((EuclideanSpace.basisFun (ULift.{max v u} (Fin (n + 1))) ℝ).reindex Equiv.ulift) _
    (fun i ↦ by simp) rfl rfl _ _

/-- **Tau Ceti's standard local generators with integer coefficients across universes.** The
map `LinearIsometry.uliftComplZeroHomologyMap` of the linear isometry that relabels the
coordinates of `EuclideanSpace ℝ (ULift.{v} (Fin (n + 1)))` onto those of
`EuclideanSpace ℝ (ULift.{max v u} (Fin (n + 1)))` sends the universe lift of the generator
`(stdULiftLocalHomologyIso (ModuleCat.of ℤ (ULift ℤ)) n).inv 1` of
`Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0}; ULift.{v} ℤ)` to the same generator in the larger universe. The sign is
`+1`. -/
theorem uliftComplZeroHomologyMap_up_stdULiftLocalHomologyIso_inv (n : ℕ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.trans Equiv.ulift.symm :
        ULift.{v} (Fin (n + 1)) ≃ ULift.{max v u} (Fin (n + 1)))
        ).toLinearIsometry.uliftComplZeroHomologyMap (n + 1)
        (ULift.up.{u} ((stdULiftLocalHomologyIso.{v} (ModuleCat.of ℤ (ULift.{v} ℤ)) n).inv 1)) =
      (stdULiftLocalHomologyIso.{max v u} (ModuleCat.of ℤ (ULift.{max v u} ℤ)) n).inv 1 := by
  have h₁ := ConcreteCategory.congr_hom
    (map_stdULiftLocalHomologyIso_inv_comp_uliftSingularHomologyIso_hom.{0, v, u}
      (ModuleCat.of ℤ (ULift.{v} ℤ)) n) (ULift.up 1)
  have h₂ := ConcreteCategory.congr_hom
    (singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality
      (ModuleCat.ofHom ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans
        ULift.moduleEquiv.symm).toLinearMap :
        (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶
          ModuleCat.of ℤ (ULift.{max v u} ℤ))
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (ULift.{max v u} (Fin (n + 1)))))
      (OpenPartialHomeomorph.mem_refl_source 0) (stdULiftOrientation.{max v u} n)
      (finrank_euclideanSpace_ulift_fin (n + 1))) (ULift.up 1)
  rw [LinearIsometry.uliftComplZeroHomologyMap_def]
  -- The universe lift of a linear map acts on `ULift.up x` as the map on `x`, and the change of
  -- coefficients sends `ULift.up 1` to `1`, both by definition, so the steps are composed as
  -- terms.
  exact (congrArg (ConcreteCategory.hom (TopPair.singularHomologyCoefficientMap
    (ModuleCat.ofHom ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans
      ULift.moduleEquiv.symm).toLinearMap :
      (ModuleCat.uliftFunctor.{u} ℤ).obj (ModuleCat.of ℤ (ULift.{v} ℤ)) ⟶
        ModuleCat.of ℤ (ULift.{max v u} ℤ)) _ (n + 1))) h₁).trans h₂

end Euclidean

end TauCeti

end
