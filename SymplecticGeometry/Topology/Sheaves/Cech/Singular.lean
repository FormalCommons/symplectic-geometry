/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Algebra.Homology.ComplexShape.Signs
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
public import TauCeti.Topology.Category.TopCat.Cech.Nerve
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.SubsetPullback
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Twisted.Direct.Small
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import SymplecticGeometry.AlgebraicTopology.AlternatingCofaceMapComplex

/-!
# The twisted Čech–singular double complex

For a topological space `Y`, a local system `L` of `R`-modules on `Y` and a family of opens
`U : ι → Opens Y`, this file builds the double complex whose term in bidegree `(p, q)` is the
product, over tuples `a : Fin (p + 1) → ι`, of the singular `q`-cochains of
`U (a 0) ∩ ⋯ ∩ U (a p)` with values in the restriction of `L`. In other words, it is the Čech
complex of the cover with values in the presheaf `V ↦ C^q(V; L|V)`. No covering hypothesis is
needed for the construction.

## Coefficients

The singular cochains are Tau Ceti's `TauCeti.LocalCoefficientSystem.cochainComplex`, from
`Cohomology/Twisted/Direct`: a cochain assigns to each singular simplex an element of the fibre
of `L` at its first vertex. These are the cochains with values in `L` itself, which is what the
sheaf of locally constant sections of `L` gives on the Čech side. Tau Ceti's other twisted
cohomology, `TauCeti.LocalCoefficientSystem.twistedCohomology`, takes values in a fixed module
`M` and applies `Hom(-, M)` to chains twisted by `L`, so it uses coefficients in the dual system
of `L` instead. For a commutative ring `R` and `M = R`, Tau Ceti's
`TauCeti.LocalCoefficientSystem.cohomologyDualIso` identifies it with the cohomology of these
cochains with values in the dual system of `L`, with no hypothesis on the fibres. Restriction to
a subset is Tau Ceti's `TauCeti.LocalCoefficientSystem.subsetCochainComplexPullback`, between
the complexes `TauCeti.LocalCoefficientSystem.restrictCochainComplex`.

## Main definitions

* `SymplecticGeometry.cechSingularCosimplicial L U`: the cosimplicial cochain complex whose term
  in degree `[p]` is the product above, over Tau Ceti's intersections
  `TauCeti.TopCat.openCoverTupleIntersection U a`, with restrictions as cosimplicial maps.
* `SymplecticGeometry.cechSingularBicomplex L U`: its alternating coface map complex, a
  `HomologicalComplex₂` indexed by `ℕ × ℕ`, whose first differential is the Čech differential
  (the alternating sum of the restrictions, `cechSingularBicomplex_d_π`) and whose second is the
  singular coboundary of each factor. Its columns are used through the projections
  `cechSingularBicomplexπ` to the factors, the maps `cechSingularBicomplexLift` built from
  factors, and the extensionality lemma `cechSingularBicomplex_hom_ext`. The projections are
  chain maps, so they commute with the second differential; on elements, Tau Ceti's
  `HomologicalComplex.Hom.comm_apply` says so. A single term of bidegree `(p, q)` is the product
  of the modules of `q`-cochains of the intersections, since evaluation in a degree preserves
  products: `cechSingularBicomplexXLift` builds maps from a module into it out of their
  components, and `cechSingularBicomplex_X_X_ext` and `cechSingularBicomplex_X_X_hom_ext` compare
  its elements and such maps through the components `(cechSingularBicomplexπ L U p a).f q`.
* `SymplecticGeometry.cechSingularBicomplexRowIso L U q`: the row of the double complex in
  singular degree `q` is, with identity components, the alternating coface map complex of the
  cosimplicial module of degree `q` cochains. It is the general comparison
  `AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso` for evaluation in
  degree `q`, and lets results on alternating coface map complexes, such as Tau Ceti's
  `CategoryTheory.CosimplicialObject.Augmented.ExtraCodegeneracy.homotopyEquiv`, apply to a row.
* `SymplecticGeometry.cechSingularTotal L U`: its total complex, with the sign `(-1) ^ p` on the
  singular differential in bidegree `(p, q)`.
* `SymplecticGeometry.cechSingularAugmentation L U`: the chain map from the cochains of `Y` to the
  total complex, restriction to each `U i` in Čech degree zero. It is Tau Ceti's
  `HomologicalComplex₂.totalCoaugmentation` of the column map `cechSingularCoaugmentation`, which
  vanishes after the Čech differential (`cechSingularCoaugmentation_d`).
* `SymplecticGeometry.cechSingularSmallCoaugmentation L U`: the same column map out of the cochains
  on simplices small for `U` (`TauCeti.LocalCoefficientSystem.smallCochainComplexOfFamily`),
  restricting them to every `U i`. It also vanishes after the Čech differential
  (`cechSingularSmallCoaugmentation_d`), and `cechSingularCoaugmentation` factors through it by
  restriction of all cochains to the small ones
  (`cochainComplexToSmallOfFamily_comp_cechSingularSmallCoaugmentation`).
  It is the cochain counterpart of Tau Ceti's
  `TauCeti.TopCat.openCoverSmallSingularAugmentation`
  (`AlgebraicTopology/Singular/Cech/SmallChains.lean`) for small chains.
* `SymplecticGeometry.cechSingularBicomplexCoefficientMap U η` and
  `SymplecticGeometry.cechSingularTotalCoefficientMap U η`: for a morphism `η : L ⟶ K` of local
  systems, the maps of double and total complexes that apply, on the factor of each tuple `a`, Tau
  Ceti's `TauCeti.LocalCoefficientSystem.cochainComplexCoefficientMap` of the restriction of `η`
  to `openCoverTupleIntersection U a`. They are functorial in `η`, and the coaugmentation and the
  augmentation are natural in `η`
  (`cochainComplexCoefficientMap_comp_cechSingularCoaugmentation`,
  `cochainComplexCoefficientMap_comp_cechSingularAugmentation`), through Tau Ceti's
  `TauCeti.LocalCoefficientSystem.cochainComplexPullback_coefficient_naturality` on each factor.
* `SymplecticGeometry.cechSingularBicomplexRefinement L U V r h` and
  `SymplecticGeometry.cechSingularTotalRefinement L U V r h`: for a family `V : κ → Opens Y` and
  `r : κ → ι` with `V j ≤ U (r j)`, the maps of double and total complexes from `U` to `V` that
  restrict the factor of `r ∘ b` to the factor of `b`. They commute with the coaugmentations and
  augmentations, are the identity for `r = id`, and compose along `r ∘ s`.
* `SymplecticGeometry.cechSingularBicomplexPullback L U V f r h` and
  `SymplecticGeometry.cechSingularTotalPullback L U V f r h`: for a continuous map `f : X ⟶ Y`, a
  family `V : κ → Opens X` and `r : κ → ι` with `V j` in the preimage of `U (r j)`, the maps of
  double and total complexes from `U` with values in `L` to `V` with values in the pullback of
  `L` along `f`, that pull the factor of `r ∘ b` back to the factor of `b` along the restriction
  of `f` (`TauCeti.LocalCoefficientSystem.restrictCochainComplexPullback`). With Tau Ceti's
  `TauCeti.LocalCoefficientSystem.cochainComplexPullback` on the cochains of `Y`, they commute
  with the coaugmentations and augmentations. Along `𝟙 Y` they are the refinement maps followed by
  the coefficient maps of `TauCeti.LocalCoefficientSystem.pullbackIdIso`, and along a composite
  they compose up to the coefficient maps of `TauCeti.LocalCoefficientSystem.pullbackCompIso`.

## Implementation notes

The complex is unnormalized, like Tau Ceti's `TauCeti.TopCat.openCoverSingularBicomplex` and
`TauCeti.TopCat.openCoverSingularTotal` (`AlgebraicTopology/Singular/Cech/DoubleComplex.lean`),
the analogous construction for chains with constant coefficients, which this file follows: there
the Čech nerve of the cover is fed into singular chains and then into
`alternatingFaceMapComplex` and `HomologicalComplex₂.total`; here a cosimplicial object of
cochain complexes is fed into Mathlib's `AlgebraicTopology.alternatingCofaceMapComplex` and
`HomologicalComplex₂.total`. The tuples `a` may repeat indices.

Mathlib's `CategoryTheory.cechComplexFunctor`, applied to the presheaf `V ↦ C(V; L|V)` on
`Opens Y`, would give a complex isomorphic to this one but not equal to it: its term at a tuple `a`
is the presheaf at the categorical product `∏ᶜ fun j ↦ U (a j)` in `Opens Y`, which `limit`
chooses and which equals `openCoverTupleIntersection U a` only propositionally. Its columns would
then be cochains of other subspaces than the intersections, joined to them by `eqToHom`, and the
coaugmentation would start from the cochains of the subspace `⊤` rather than from those of `Y`.
So the cosimplicial object is written out here, over the intersections themselves, and the double
complex is the unfolded body of its alternating coface map complex (`cechSingularBicomplex_eq`).
The formula for the Čech differential, `cechSingularBicomplex_d_π`, and its proof follow Tau
Ceti's `TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π`.

The refinement maps, their identity and composition lemmas, and the map of total complexes
follow Tau Ceti's `TauCeti.TopCat.openCoverSingularBicomplexMap`,
`TauCeti.TopCat.openCoverSingularTotalMap` and their `_id` and `_comp` lemmas. Tau Ceti obtains its
map from the functoriality of the Čech nerve; here the map is assembled factor by factor with
`cechSingularBicomplexLift`, and it commutes with the Čech differential by
`cechSingularBicomplex_d_π`. The pullback maps along a continuous map are built in the same way,
also following `TauCeti.TopCat.openCoverSingularBicomplexMap` and
`TauCeti.TopCat.openCoverSingularTotalMap`, which allow a map of spaces; their identity and
composition lemmas mirror Tau Ceti's `TauCeti.LocalCoefficientSystem.cochainComplexPullback_id`
and `TauCeti.LocalCoefficientSystem.cochainComplexPullback_comp`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.H, for cohomology with
  local coefficients.
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §8, for the
  analogous Čech–de Rham double complex of an open cover.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace TauCeti TauCeti.TopCat
open scoped Simplicial

universe u v w

namespace TauCeti.TopCat

/-- The intersection of the members selected by a tuple `a` lies in each of them. -/
lemma openCoverTupleIntersection_subset {X : TopCat.{v}} {ι : Type v}
    (U : ι → Opens X) {J : Type} (a : J → ι) (j : J) :
    openCoverTupleIntersection U a ⊆ (U (a j) : Set X) :=
  fun x hx ↦ (mem_openCoverTupleIntersection U a x).1 hx j

/-- If every member `V j` of a family of opens of `X` lies in the preimage under `f` of the
member `U (r j)` of a family of opens of `Y`, the intersection of the members of `V` selected by a
tuple `b` lies in the preimage of that of the members of `U` selected by `r ∘ b`. -/
lemma openCoverTupleIntersection_subset_preimage_of_le {X Y : TopCat.{u}} {ι κ : Type u}
    {U : ι → Opens Y} {V : κ → Opens X} {f : X ⟶ Y} {r : κ → ι}
    (h : ∀ j, V j ≤ (Opens.map f).obj (U (r j))) {J : Type} (b : J → κ) :
    openCoverTupleIntersection V b ⊆ f ⁻¹' openCoverTupleIntersection U (r ∘ b) :=
  fun x hx ↦ (mem_openCoverTupleIntersection U (r ∘ b) (f x)).2 fun j ↦
    h (b j) ((mem_openCoverTupleIntersection V b x).1 hx j)

/-- If every member `V j` of a family lies in the member `U (r j)` of another, the intersection
of the members of `V` selected by a tuple `b` lies in that of the members of `U` selected by
`r ∘ b`: the case `f = 𝟙 X` of `openCoverTupleIntersection_subset_preimage_of_le`, stated without
the identity, so that the sets in it are those that the restriction lemmas match. -/
lemma openCoverTupleIntersection_subset_comp_of_le {X : TopCat.{u}} {ι κ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {r : κ → ι} (h : ∀ j, V j ≤ U (r j)) {J : Type}
    (b : J → κ) :
    openCoverTupleIntersection V b ⊆ openCoverTupleIntersection U (r ∘ b) :=
  by simpa using openCoverTupleIntersection_subset_preimage_of_le (f := 𝟙 X) (by simpa using h) b

end TauCeti.TopCat

namespace SymplecticGeometry

open LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} R Y)
variable {ι : Type v} (U : ι → Opens Y)

/-- Restriction from the factor of a tuple `a` depends only on `a`, not on the proof of the
inclusion of intersections. -/
private lemma pi_π_comp_subsetCochainComplexPullback_congr {m n : ℕ} {a a' : Fin m → ι}
    (h : a = a') {b : Fin n → ι}
    (ha : openCoverTupleIntersection U b ⊆ openCoverTupleIntersection U a)
    (ha' : openCoverTupleIntersection U b ⊆ openCoverTupleIntersection U a') :
    Pi.π (fun a : Fin m → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a)) a ≫
        subsetCochainComplexPullback L ha =
      Pi.π (fun a : Fin m → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a)) a' ≫
        subsetCochainComplexPullback L ha' := by
  subst h
  rfl

/-- The cosimplicial cochain complex of the Čech–singular construction: in degree `[p]` the
product, over `a : Fin (p + 1) → ι`, of the singular cochains of
`openCoverTupleIntersection U a` with values in `L`; a map `α : [m] ⟶ [n]` sends the factor of
`b ∘ α` to the factor of `b` by restriction. -/
abbrev cechSingularCosimplicial :
    CosimplicialObject (CochainComplex (ModuleCat.{max v w} R) ℕ) where
  obj n := ∏ᶜ fun a : Fin (n.len + 1) → ι ↦
    restrictCochainComplex L (openCoverTupleIntersection U a)
  map {m n} α := Pi.lift fun b ↦ Pi.π _ (b ∘ α.toOrderHom) ≫
    subsetCochainComplexPullback L (openCoverTupleIntersection_subset_comp U b α.toOrderHom)
  map_id n := by
    refine Pi.hom_ext _ _ fun b ↦ ?_
    rw [Pi.lift_comp_π, Category.id_comp]
    refine (pi_π_comp_subsetCochainComplexPullback_congr L U (b := b) rfl _
      (subset_refl _)).trans ?_
    rw [subsetCochainComplexPullback_refl, Category.comp_id]
  map_comp {m n p} α β := by
    refine Pi.hom_ext _ _ fun b ↦ ?_
    rw [Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      Category.assoc, subsetCochainComplexPullback_comp]
    exact pi_π_comp_subsetCochainComplexPullback_congr L U rfl _ _

lemma cechSingularCosimplicial_obj (n : SimplexCategory) :
    (cechSingularCosimplicial L U).obj n =
      ∏ᶜ fun a : Fin (n.len + 1) → ι ↦
        restrictCochainComplex L (openCoverTupleIntersection U a) := (rfl)

/-- The factor of `b` of a cosimplicial map `α` is restriction from the factor of `b ∘ α`. -/
@[reassoc]
lemma cechSingularCosimplicial_map_π {m n : SimplexCategory} (α : m ⟶ n)
    (b : Fin (n.len + 1) → ι) :
    (cechSingularCosimplicial L U).map α ≫ Pi.π _ b =
      Pi.π (fun a : Fin (m.len + 1) → ι ↦
          restrictCochainComplex L (openCoverTupleIntersection U a)) (b ∘ α.toOrderHom) ≫
        subsetCochainComplexPullback L
          (openCoverTupleIntersection_subset_comp U b α.toOrderHom) :=
  Pi.lift_comp_π _ _

/-- The twisted Čech–singular double complex of the family `U` with values in `L`: in bidegree
`(p, q)` the product over `a : Fin (p + 1) → ι` of the singular `q`-cochains of
`U (a 0) ∩ ⋯ ∩ U (a p)` with values in `L`. The first (Čech) differential is the alternating sum
of the restrictions, the second is the singular coboundary. It is the alternating coface map
complex of `cechSingularCosimplicial`, unfolded so that its columns are the products themselves
(`cechSingularBicomplex_eq`, `cechSingularBicomplex_X`). -/
def cechSingularBicomplex :
    HomologicalComplex₂ (ModuleCat.{max v w} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  CochainComplex.of (fun p ↦ (cechSingularCosimplicial L U).obj ⦋p⦌)
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD _)
    (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared _)

/-- The double complex is the alternating coface map complex of the cosimplicial cochain
complex `cechSingularCosimplicial`. -/
lemma cechSingularBicomplex_eq :
    cechSingularBicomplex L U =
      (AlgebraicTopology.alternatingCofaceMapComplex _).obj (cechSingularCosimplicial L U) :=
  (rfl)

/-- The column of the double complex in Čech degree `p`. -/
lemma cechSingularBicomplex_X (p : ℕ) :
    (cechSingularBicomplex L U).X p =
      ∏ᶜ fun a : Fin (p + 1) → ι ↦
        restrictCochainComplex L (openCoverTupleIntersection U a) := (rfl)

/-- The projection from the column of Čech degree `p` to the factor of the tuple `a`: the
singular cochains of `openCoverTupleIntersection U a`. -/
def cechSingularBicomplexπ (p : ℕ) (a : Fin (p + 1) → ι) :
    (cechSingularBicomplex L U).X p ⟶ restrictCochainComplex L (openCoverTupleIntersection U a) :=
  Pi.π (fun a : Fin (p + 1) → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a)) a

/-- The projection `cechSingularBicomplexπ` is the projection `Pi.π` of the product that
`cechSingularBicomplex_X` identifies with the column. -/
lemma cechSingularBicomplexπ_eq (p : ℕ) (a : Fin (p + 1) → ι) :
    cechSingularBicomplexπ L U p a = eqToHom (cechSingularBicomplex_X L U p) ≫
      Pi.π (fun a : Fin (p + 1) → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a))
        a := by
  -- Here `cechSingularBicomplex` unfolds, so `cechSingularBicomplex_X L U p` is `rfl`, and
  -- `eqToHom` of it is the identity; a `rw` would leave a goal that is ill-typed at reducible
  -- transparency.
  exact (Category.id_comp _).symm

/-- The map into the column of Čech degree `p` whose factor at each tuple `a` is `φ a`. -/
def cechSingularBicomplexLift (p : ℕ) {Z : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (φ : ∀ a : Fin (p + 1) → ι, Z ⟶ restrictCochainComplex L (openCoverTupleIntersection U a)) :
    Z ⟶ (cechSingularBicomplex L U).X p :=
  Pi.lift φ

/-- The factor of `cechSingularBicomplexLift L U p φ` at the tuple `a` is `φ a`. -/
@[reassoc (attr := simp)]
lemma cechSingularBicomplexLift_π (p : ℕ) {Z : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (φ : ∀ a : Fin (p + 1) → ι, Z ⟶ restrictCochainComplex L (openCoverTupleIntersection U a))
    (a : Fin (p + 1) → ι) :
    cechSingularBicomplexLift L U p φ ≫ cechSingularBicomplexπ L U p a = φ a :=
  Pi.lift_comp_π φ a

/-- The map `cechSingularBicomplexLift` is `Pi.lift` into the product that
`cechSingularBicomplex_X` identifies with the column. -/
lemma cechSingularBicomplexLift_eq (p : ℕ) {Z : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (φ : ∀ a : Fin (p + 1) → ι, Z ⟶ restrictCochainComplex L (openCoverTupleIntersection U a)) :
    cechSingularBicomplexLift L U p φ =
      Pi.lift φ ≫ eqToHom (cechSingularBicomplex_X L U p).symm := by
  -- Here `cechSingularBicomplex` unfolds, so `cechSingularBicomplex_X L U p` is `rfl`, and
  -- `eqToHom` of it is the identity; a `rw` would leave a goal that is ill-typed at reducible
  -- transparency.
  exact (Category.comp_id _).symm

/-- Maps into a column of the double complex agree if they agree on every factor. -/
@[ext]
lemma cechSingularBicomplex_hom_ext {p : ℕ} {Z : CochainComplex (ModuleCat.{max v w} R) ℕ}
    {f g : Z ⟶ (cechSingularBicomplex L U).X p}
    (h : ∀ a, f ≫ cechSingularBicomplexπ L U p a = g ≫ cechSingularBicomplexπ L U p a) :
    f = g :=
  Pi.hom_ext _ _ h

/-- The map from a module `M` into the term of bidegree `(p, q)` of the double complex whose
component at each tuple `a` is `φ a`. Evaluation in degree `q` preserves products, so this term
is the product of the modules of `q`-cochains of the intersections. -/
def cechSingularBicomplexXLift (p q : ℕ) {M : ModuleCat.{max v w} R}
    (φ : ∀ a : Fin (p + 1) → ι,
      M ⟶ (restrictCochainComplex L (openCoverTupleIntersection U a)).X q) :
    M ⟶ ((cechSingularBicomplex L U).X p).X q :=
  Pi.lift φ ≫ (PreservesProduct.iso (HomologicalComplex.eval _ _ q)
    (fun a : Fin (p + 1) → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a))).inv

/-- The map `cechSingularBicomplexXLift` is `Pi.lift` into the product of the modules of
`q`-cochains, followed by the inverse of the comparison of Mathlib's `PreservesProduct.iso` for
evaluation in degree `q`, into the term that `cechSingularBicomplex_X` identifies with the
evaluation of the product. -/
lemma cechSingularBicomplexXLift_eq (p q : ℕ) {M : ModuleCat.{max v w} R}
    (φ : ∀ a : Fin (p + 1) → ι,
      M ⟶ (restrictCochainComplex L (openCoverTupleIntersection U a)).X q) :
    cechSingularBicomplexXLift L U p q φ =
      (Pi.lift φ ≫ (PreservesProduct.iso (HomologicalComplex.eval _ _ q)
          (fun a : Fin (p + 1) → ι ↦
            restrictCochainComplex L (openCoverTupleIntersection U a))).inv) ≫
        eqToHom (congrArg (fun K ↦ HomologicalComplex.X K q)
          (cechSingularBicomplex_X L U p).symm) := by
  -- Here `cechSingularBicomplex` unfolds, so `cechSingularBicomplex_X L U p` is `rfl`, and
  -- `eqToHom` of it is the identity; a `rw` would leave a goal that is ill-typed at reducible
  -- transparency.
  exact (Category.comp_id _).symm

/-- The component of `cechSingularBicomplexXLift L U p q φ` at the tuple `a` is `φ a`. -/
@[reassoc (attr := simp)]
lemma cechSingularBicomplexXLift_π (p q : ℕ) {M : ModuleCat.{max v w} R}
    (φ : ∀ a : Fin (p + 1) → ι,
      M ⟶ (restrictCochainComplex L (openCoverTupleIntersection U a)).X q)
    (a : Fin (p + 1) → ι) :
    cechSingularBicomplexXLift L U p q φ ≫ (cechSingularBicomplexπ L U p a).f q = φ a := by
  rw [cechSingularBicomplexXLift]
  -- The term of bidegree `(p, q)` is the evaluation of the product only where
  -- `cechSingularBicomplex` unfolds, so the composite is well typed for `rw` only at default
  -- transparency; the steps are therefore given as terms.
  refine (Category.assoc _ _ _).trans ((congrArg (Pi.lift φ ≫ ·) ?_).trans (Pi.lift_comp_π φ a))
  exact (Iso.inv_comp_eq _).2 (piComparison_comp_π (HomologicalComplex.eval _ _ q)
    (fun a : Fin (p + 1) → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a)) a).symm

/-- The component of `cechSingularBicomplexXLift L U p q φ` at the tuple `a`, on elements. -/
@[simp]
lemma cechSingularBicomplexXLift_π_apply (p q : ℕ) {M : ModuleCat.{max v w} R}
    (φ : ∀ a : Fin (p + 1) → ι,
      M ⟶ (restrictCochainComplex L (openCoverTupleIntersection U a)).X q)
    (a : Fin (p + 1) → ι) (m : M) :
    (cechSingularBicomplexπ L U p a).f q (cechSingularBicomplexXLift L U p q φ m) = φ a m := by
  rw [← ModuleCat.comp_apply, cechSingularBicomplexXLift_π]

/-- Two elements of the term of bidegree `(p, q)` of the double complex are equal if their
components at every tuple are. -/
lemma cechSingularBicomplex_X_X_ext {p q : ℕ} {x y : ((cechSingularBicomplex L U).X p).X q}
    (h : ∀ a, (cechSingularBicomplexπ L U p a).f q x = (cechSingularBicomplexπ L U p a).f q y) :
    x = y :=
  Concrete.Pi.map_ext _ (HomologicalComplex.eval _ _ q) x y h

/-- Maps from a module into the term of bidegree `(p, q)` of the double complex agree if they
agree after the component at every tuple. -/
@[ext]
lemma cechSingularBicomplex_X_X_hom_ext {p q : ℕ} {M : ModuleCat.{max v w} R}
    {f g : M ⟶ ((cechSingularBicomplex L U).X p).X q}
    (h : ∀ a,
      f ≫ (cechSingularBicomplexπ L U p a).f q = g ≫ (cechSingularBicomplexπ L U p a).f q) :
    f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun m ↦ cechSingularBicomplex_X_X_ext L U fun a ↦ by
    rw [← ModuleCat.comp_apply, h, ModuleCat.comp_apply])

/-- The Čech differential is the alternating sum of the coface maps. -/
private lemma cechSingularBicomplex_d (p : ℕ) :
    (cechSingularBicomplex L U).d p (p + 1) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (cechSingularCosimplicial L U).δ i :=
  CochainComplex.of_d (fun p ↦ (cechSingularCosimplicial L U).obj ⦋p⦌)
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD _) p

/-- On the factor of `b`, the Čech differential is the alternating sum of the restrictions from
the factors of the tuples `b ∘ δ i` that forget one index. -/
@[reassoc]
lemma cechSingularBicomplex_d_π (p : ℕ) (b : Fin (p + 2) → ι) :
    (cechSingularBicomplex L U).d p (p + 1) ≫ cechSingularBicomplexπ L U (p + 1) b =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        (cechSingularBicomplexπ L U p (b ∘ (SimplexCategory.δ i).toOrderHom) ≫
          subsetCochainComplexPullback L
            (openCoverTupleIntersection_subset_comp U b (SimplexCategory.δ i).toOrderHom)) := by
  rw [cechSingularBicomplex_d]
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  -- This unfolds `cechSingularBicomplexπ` to the `Pi.π` of `cechSingularCosimplicial_map_π`. An
  -- equation between the two is well typed only where `cechSingularBicomplex` unfolds.
  exact (Preadditive.zsmul_comp _ _ _).trans (congrArg _ (cechSingularCosimplicial_map_π L U _ b))

/-- The Čech differential on elements: the component at `b` of the differential of `x` is the
alternating sum of the restrictions of the components of `x` at the tuples `b ∘ δ i`. -/
lemma cechSingularBicomplex_d_f_apply (p q : ℕ) (b : Fin (p + 2) → ι)
    (x : ((cechSingularBicomplex L U).X p).X q) :
    (cechSingularBicomplexπ L U (p + 1) b).f q (((cechSingularBicomplex L U).d p (p + 1)).f q x) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        (subsetCochainComplexPullback L
            (openCoverTupleIntersection_subset_comp U b (SimplexCategory.δ i).toOrderHom)).f q
          ((cechSingularBicomplexπ L U p (b ∘ (SimplexCategory.δ i).toOrderHom)).f q x) := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, cechSingularBicomplex_d_π,
    ← HomologicalComplex.eval_map, Functor.map_sum]
  simp

/-- The row of the double complex in singular degree `q` is the alternating coface map complex
of the cosimplicial module `cechSingularCosimplicial L U ⋙ HomologicalComplex.eval _ _ q` of
degree `q` cochains. The components are identities (`cechSingularBicomplexRowIso_hom_f`,
`cechSingularBicomplexRowIso_inv_f`). -/
def cechSingularBicomplexRowIso (q : ℕ) :
    ((HomologicalComplex.eval _ _ q).mapHomologicalComplex _).obj (cechSingularBicomplex L U) ≅
      (AlgebraicTopology.alternatingCofaceMapComplex _).obj
        (cechSingularCosimplicial L U ⋙ HomologicalComplex.eval _ _ q) :=
  (AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (HomologicalComplex.eval _ _ q)).app (cechSingularCosimplicial L U)

/-- The components of `cechSingularBicomplexRowIso` are identities: the `eqToHom` of the
equation `cechSingularBicomplex_X`, which holds by definition. -/
@[simp]
lemma cechSingularBicomplexRowIso_hom_f (q p : ℕ) :
    (cechSingularBicomplexRowIso L U q).hom.f p =
      eqToHom (congrArg (fun K ↦ HomologicalComplex.X K q) (cechSingularBicomplex_X L U p)) :=
  -- Here `cechSingularBicomplex` unfolds, so the equation is `rfl` and its `eqToHom` is the
  -- identity.
  (AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso_hom_app_f _ _ p).trans
    (eqToHom_refl _ _).symm

/-- The components of the inverse of `cechSingularBicomplexRowIso` are identities: the `eqToHom`
of the equation `cechSingularBicomplex_X`, which holds by definition. -/
@[simp]
lemma cechSingularBicomplexRowIso_inv_f (q p : ℕ) :
    (cechSingularBicomplexRowIso L U q).inv.f p =
      eqToHom (congrArg (fun K ↦ HomologicalComplex.X K q) (cechSingularBicomplex_X L U p)).symm :=
  -- Here `cechSingularBicomplex` unfolds, so the equation is `rfl` and its `eqToHom` is the
  -- identity.
  (AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso_inv_app_f _ _ p).trans
    (eqToHom_refl _ _).symm

/-- The total complex of the twisted Čech–singular double complex. -/
abbrev cechSingularTotal : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  (cechSingularBicomplex L U).total (ComplexShape.up ℕ)

/-- The coaugmentation of the Čech–singular construction: restriction of the cochains of `Y` to
every member `U (a 0)` of the family, into the column of Čech degree zero. -/
def cechSingularCoaugmentation : L.cochainComplex ⟶ (cechSingularBicomplex L U).X 0 :=
  cechSingularBicomplexLift L U 0 fun a ↦ cochainComplexPullback
    (TopCat.ofHom (ContinuousMap.subtypeVal (openCoverTupleIntersection U a))) L

/-- On the factor of `a`, the coaugmentation is restriction to
`openCoverTupleIntersection U a = U (a 0)`. -/
@[reassoc (attr := simp)]
lemma cechSingularCoaugmentation_π (a : Fin 1 → ι) :
    cechSingularCoaugmentation L U ≫ cechSingularBicomplexπ L U 0 a =
      cochainComplexPullback
        (TopCat.ofHom (ContinuousMap.subtypeVal (openCoverTupleIntersection U a))) L :=
  cechSingularBicomplexLift_π L U 0 _ a

/-- The coaugmentation followed by the Čech differential vanishes: on the factor of `b`, both
terms restrict the cochains of `Y` to `U (b 0) ∩ U (b 1)`. -/
@[reassoc (attr := simp)]
lemma cechSingularCoaugmentation_d :
    cechSingularCoaugmentation L U ≫ (cechSingularBicomplex L U).d 0 1 = 0 := by
  ext b
  simp [cechSingularBicomplex_d_π, Fin.sum_univ_two,
    cochainComplexPullback_comp_subsetCochainComplexPullback]

/-- The augmentation of the total complex: the coaugmentation, placed in Čech degree zero. -/
def cechSingularAugmentation : L.cochainComplex ⟶ cechSingularTotal L U :=
  (cechSingularBicomplex L U).totalCoaugmentation (cechSingularCoaugmentation L U)
    (cechSingularCoaugmentation_d L U)

/-- The augmentation is Tau Ceti's coaugmentation of the total complex induced by
`cechSingularCoaugmentation`. -/
lemma cechSingularAugmentation_eq :
    cechSingularAugmentation L U =
      (cechSingularBicomplex L U).totalCoaugmentation (cechSingularCoaugmentation L U)
        (cechSingularCoaugmentation_d L U) := (rfl)

/-- In each degree, the augmentation is the coaugmentation followed by the inclusion of the
column of Čech degree zero into the total complex. -/
lemma cechSingularAugmentation_f (n : ℕ) :
    (cechSingularAugmentation L U).f n = (cechSingularCoaugmentation L U).f n ≫
      (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) 0 n n (zero_add n) := by
  rw [cechSingularAugmentation_eq, HomologicalComplex₂.totalCoaugmentation_f]

/-- The coaugmentation of the Čech–singular construction by the small cochains: restriction of
the cochains on simplices small for the family `U` to every member `U (a 0)`, into the column
of Čech degree zero. -/
def cechSingularSmallCoaugmentation :
    smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y)) ⟶ (cechSingularBicomplex L U).X 0 :=
  cechSingularBicomplexLift L U 0 fun a ↦ smallCochainComplexOfFamilyToSubset L
    (fun i ↦ (U i : Set Y)) (openCoverTupleIntersection_subset U a 0)

/-- On the factor of `a`, the coaugmentation by the small cochains is restriction to
`openCoverTupleIntersection U a = U (a 0)`. -/
@[reassoc (attr := simp)]
lemma cechSingularSmallCoaugmentation_π (a : Fin 1 → ι) :
    cechSingularSmallCoaugmentation L U ≫ cechSingularBicomplexπ L U 0 a =
      smallCochainComplexOfFamilyToSubset L (fun i ↦ (U i : Set Y))
        (openCoverTupleIntersection_subset U a 0) :=
  cechSingularBicomplexLift_π L U 0 _ a

/-- The coaugmentation by the small cochains on elements: the component at `a` of the image of a
small cochain `c` takes, on a simplex of `U (a 0)`, the value of `c` on that simplex pushed
into `Y`. -/
lemma cochainComplexEval_cechSingularSmallCoaugmentation (a : Fin 1 → ι) (n : ℕ)
    (c : (smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y))).X n)
    (τ : (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))) _⦋n⦌) :
    cochainComplexEval _ n τ
        ((cechSingularBicomplexπ L U 0 a).f n ((cechSingularSmallCoaugmentation L U).f n c)) =
      smallCochainComplexOfFamilyEval L (fun i ↦ (U i : Set Y)) n
        ⟨(TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.subtypeVal (openCoverTupleIntersection U a)))).app _ τ,
          TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex Y (fun i ↦ (U i : Set Y))
            (openCoverTupleIntersection_subset U a 0) τ⟩ c := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, cechSingularSmallCoaugmentation_π,
    cochainComplexEval_smallCochainComplexOfFamilyToSubset]

/-- Restricting the cochains of `Y` to the small simplices and then coaugmenting is the
coaugmentation `cechSingularCoaugmentation` of all cochains. -/
@[reassoc (attr := simp)]
lemma cochainComplexToSmallOfFamily_comp_cechSingularSmallCoaugmentation :
    cochainComplexToSmallOfFamily L (fun i ↦ (U i : Set Y)) ≫
        cechSingularSmallCoaugmentation L U =
      cechSingularCoaugmentation L U := by
  ext a
  simp

/-- The coaugmentation by the small cochains followed by the Čech differential vanishes. -/
@[reassoc (attr := simp)]
lemma cechSingularSmallCoaugmentation_d :
    cechSingularSmallCoaugmentation L U ≫ (cechSingularBicomplex L U).d 0 1 = 0 := by
  rw [← cancel_epi (cochainComplexToSmallOfFamily L (fun i ↦ (U i : Set Y))),
    cochainComplexToSmallOfFamily_comp_cechSingularSmallCoaugmentation_assoc,
    cechSingularCoaugmentation_d, comp_zero]

section CoefficientMap

/-! ### Naturality in the local system -/

variable {L} {K N : LocalCoefficientSystem.{u, v, w} R Y} (η : L ⟶ K) (θ : K ⟶ N)

/-- The map of cosimplicial cochain complexes induced by a morphism `η : L ⟶ K` of local
systems: on the factor of each tuple `a`, the coefficient map of the restriction of `η` to
`openCoverTupleIntersection U a`. -/
def cechSingularCosimplicialCoefficientMap :
    cechSingularCosimplicial L U ⟶ cechSingularCosimplicial K U where
  app n := Limits.Pi.map fun a ↦ cochainComplexCoefficientMap
    ((LocalCoefficientSystem.pullback (X := TopCat.of ↥(openCoverTupleIntersection U a))
      (ContinuousMap.subtypeVal _)).map η)
  naturality m n α := by
    refine Pi.hom_ext _ _ fun b ↦ ?_
    simp [subsetCochainComplexPullback_coefficient_naturality]

/-- In each simplicial degree, the map of cosimplicial cochain complexes induced by `η` is the
product, over the tuples `a`, of the coefficient maps of the restrictions of `η` to
`openCoverTupleIntersection U a`. -/
lemma cechSingularCosimplicialCoefficientMap_app (n : SimplexCategory) :
    (cechSingularCosimplicialCoefficientMap U η).app n =
      Limits.Pi.map fun a : Fin (n.len + 1) → ι ↦ cochainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback (X := TopCat.of ↥(openCoverTupleIntersection U a))
          (ContinuousMap.subtypeVal _)).map η) := (rfl)

/-- On the factor of a tuple `a`, the map of cosimplicial cochain complexes induced by `η` is the
coefficient map of the restriction of `η` to `openCoverTupleIntersection U a`. -/
@[reassoc (attr := simp)]
lemma cechSingularCosimplicialCoefficientMap_app_π (n : SimplexCategory)
    (a : Fin (n.len + 1) → ι) :
    (cechSingularCosimplicialCoefficientMap U η).app n ≫ Pi.π _ a =
      Pi.π (fun a : Fin (n.len + 1) → ι ↦
          restrictCochainComplex L (openCoverTupleIntersection U a)) a ≫
        cochainComplexCoefficientMap
          ((LocalCoefficientSystem.pullback (X := TopCat.of ↥(openCoverTupleIntersection U a))
            (ContinuousMap.subtypeVal _)).map η) := by
  rw [cechSingularCosimplicialCoefficientMap_app, Limits.Pi.map_π]

/-- The map of double complexes induced by a morphism `η : L ⟶ K` of local systems: on the
factor of each tuple `a`, the coefficient map of the restriction of `η` to
`openCoverTupleIntersection U a` (`cechSingularBicomplexCoefficientMap_f_π`). -/
def cechSingularBicomplexCoefficientMap :
    cechSingularBicomplex L U ⟶ cechSingularBicomplex K U :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map
    (cechSingularCosimplicialCoefficientMap U η)

/-- The map of double complexes induced by `η` is the image of the map of cosimplicial cochain
complexes under `AlgebraicTopology.alternatingCofaceMapComplex`, through the identifications
`cechSingularBicomplex_eq` of source and target with the alternating coface map complexes. -/
lemma cechSingularBicomplexCoefficientMap_eq :
    cechSingularBicomplexCoefficientMap U η =
      eqToHom (cechSingularBicomplex_eq L U) ≫
        (AlgebraicTopology.alternatingCofaceMapComplex _).map
          (cechSingularCosimplicialCoefficientMap U η) ≫
        eqToHom (cechSingularBicomplex_eq K U).symm := by
  rw [cechSingularBicomplexCoefficientMap]
  -- `cechSingularBicomplex_eq` holds by `rfl`, so both `eqToHom`s are identities by definition;
  -- `eqToHom_refl` does not apply, as the two sides of that equation differ syntactically.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- On the factor of a tuple `a`, the map of double complexes induced by `η` is the coefficient
map of the restriction of `η` to `openCoverTupleIntersection U a`. -/
@[reassoc (attr := simp)]
lemma cechSingularBicomplexCoefficientMap_f_π (p : ℕ) (a : Fin (p + 1) → ι) :
    (cechSingularBicomplexCoefficientMap U η).f p ≫ cechSingularBicomplexπ K U p a =
      cechSingularBicomplexπ L U p a ≫ cochainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback (X := TopCat.of ↥(openCoverTupleIntersection U a))
          (ContinuousMap.subtypeVal _)).map η) := by
  -- The column of Čech degree `p` is the object of `cechSingularCosimplicial` at `[p]`, and the
  -- map is its component there; an equation between the two is well typed only where
  -- `cechSingularBicomplex` unfolds.
  exact cechSingularCosimplicialCoefficientMap_app_π U η ⦋p⦌ a

variable (L) in
/-- The identity of `L` induces the identity of the double complex. -/
@[simp]
lemma cechSingularBicomplexCoefficientMap_id :
    cechSingularBicomplexCoefficientMap U (𝟙 L) = 𝟙 _ := by
  ext p a : 2
  simp

/-- The map of double complexes induced by a composite is the composite of the maps. -/
@[reassoc]
lemma cechSingularBicomplexCoefficientMap_comp :
    cechSingularBicomplexCoefficientMap U (η ≫ θ) =
      cechSingularBicomplexCoefficientMap U η ≫ cechSingularBicomplexCoefficientMap U θ := by
  ext p a : 2
  simp [cochainComplexCoefficientMap_comp]

/-- The map of total complexes induced by a morphism `η : L ⟶ K` of local systems. -/
def cechSingularTotalCoefficientMap : cechSingularTotal L U ⟶ cechSingularTotal K U :=
  HomologicalComplex₂.total.map (cechSingularBicomplexCoefficientMap U η) (ComplexShape.up ℕ)

/-- The map of total complexes induced by `η` is the total map of the map of double
complexes. -/
lemma cechSingularTotalCoefficientMap_eq :
    cechSingularTotalCoefficientMap U η =
      HomologicalComplex₂.total.map (cechSingularBicomplexCoefficientMap U η)
        (ComplexShape.up ℕ) := (rfl)

/-- On the summand of bidegree `(p, q)`, the map of total complexes induced by `η` is the map of
double complexes in that bidegree. -/
@[reassoc (attr := simp)]
lemma ιTotal_cechSingularTotalCoefficientMap (p q n : ℕ) (h : p + q = n) :
    (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) p q n h ≫
        (cechSingularTotalCoefficientMap U η).f n =
      ((cechSingularBicomplexCoefficientMap U η).f p).f q ≫
        (cechSingularBicomplex K U).ιTotal (ComplexShape.up ℕ) p q n h := by
  rw [cechSingularTotalCoefficientMap_eq, HomologicalComplex₂.ιTotal_map]

variable (L) in
/-- The identity of `L` induces the identity of the total complex. -/
@[simp]
lemma cechSingularTotalCoefficientMap_id :
    cechSingularTotalCoefficientMap U (𝟙 L) = 𝟙 _ := by
  rw [cechSingularTotalCoefficientMap_eq, cechSingularBicomplexCoefficientMap_id,
    HomologicalComplex₂.total.map_id]

/-- The map of total complexes induced by a composite is the composite of the maps. -/
@[reassoc]
lemma cechSingularTotalCoefficientMap_comp :
    cechSingularTotalCoefficientMap U (η ≫ θ) =
      cechSingularTotalCoefficientMap U η ≫ cechSingularTotalCoefficientMap U θ := by
  rw [cechSingularTotalCoefficientMap_eq, cechSingularBicomplexCoefficientMap_comp,
    HomologicalComplex₂.total.map_comp, cechSingularTotalCoefficientMap_eq,
    cechSingularTotalCoefficientMap_eq]

/-- The coaugmentation is natural in the local system: the coefficient map of `η` on the cochains
of `Y`, followed by the coaugmentation of `K`, is the coaugmentation of `L` followed by the map
of double complexes in Čech degree zero. -/
@[reassoc]
lemma cochainComplexCoefficientMap_comp_cechSingularCoaugmentation :
    cochainComplexCoefficientMap η ≫ cechSingularCoaugmentation K U =
      cechSingularCoaugmentation L U ≫ (cechSingularBicomplexCoefficientMap U η).f 0 := by
  ext a : 1
  simp [cochainComplexPullback_coefficient_naturality]

/-- The augmentation is natural in the local system: the coefficient map of `η` on the cochains
of `Y`, followed by the augmentation of `K`, is the augmentation of `L` followed by the map of
total complexes. -/
@[reassoc]
lemma cochainComplexCoefficientMap_comp_cechSingularAugmentation :
    cochainComplexCoefficientMap η ≫ cechSingularAugmentation K U =
      cechSingularAugmentation L U ≫ cechSingularTotalCoefficientMap U η := by
  simp only [cechSingularAugmentation_eq, cechSingularTotalCoefficientMap_eq,
    HomologicalComplex₂.comp_totalCoaugmentation,
    HomologicalComplex₂.totalCoaugmentation_total_map,
    cochainComplexCoefficientMap_comp_cechSingularCoaugmentation]

end CoefficientMap

section Refinement

variable {κ : Type v} (V : κ → Opens Y) (r : κ → ι) (h : ∀ j, V j ≤ U (r j))

/-- The refinement map of twisted Čech–singular double complexes, from the family `U` to a
family `V` with `V j ≤ U (r j)` for every `j`: its factor at a tuple `b` of indices of `V` is
restriction from the factor of the tuple `r ∘ b` of indices of `U`
(`cechSingularBicomplexRefinement_π`). -/
def cechSingularBicomplexRefinement : cechSingularBicomplex L U ⟶ cechSingularBicomplex L V where
  f p := cechSingularBicomplexLift L V p fun b ↦ cechSingularBicomplexπ L U p (r ∘ b) ≫
    subsetCochainComplexPullback L (openCoverTupleIntersection_subset_comp_of_le h b)
  comm' := by
    rintro p _ rfl
    ext b : 1
    simp only [Category.assoc, cechSingularBicomplex_d_π, cechSingularBicomplexLift_π_assoc,
      cechSingularBicomplexLift_π, Preadditive.comp_sum, Preadditive.comp_zsmul,
      cechSingularBicomplex_d_π_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp,
      subsetCochainComplexPullback_comp, Function.comp_assoc]

/-- On the factor of a tuple `b` of indices of `V`, the refinement map is restriction from the
factor of `r ∘ b`. -/
@[reassoc (attr := simp)]
lemma cechSingularBicomplexRefinement_π (p : ℕ) (b : Fin (p + 1) → κ) :
    (cechSingularBicomplexRefinement L U V r h).f p ≫ cechSingularBicomplexπ L V p b =
      cechSingularBicomplexπ L U p (r ∘ b) ≫
        subsetCochainComplexPullback L (openCoverTupleIntersection_subset_comp_of_le h b) :=
  cechSingularBicomplexLift_π L V p _ b

/-- The refinement map of double complexes along the identity of `U` is the identity. -/
@[simp]
lemma cechSingularBicomplexRefinement_id :
    cechSingularBicomplexRefinement L U U id (fun _ ↦ le_rfl) = 𝟙 _ := by
  ext p a : 2
  simp

/-- Refinement maps of double complexes compose: refining `U` to `V` along `r` and then `V` to
`W` along `s` is refining `U` to `W` along `r ∘ s`. -/
lemma cechSingularBicomplexRefinement_comp {τ : Type v} (W : τ → Opens Y) (s : τ → κ)
    (hs : ∀ k, W k ≤ V (s k)) :
    cechSingularBicomplexRefinement L U W (r ∘ s) (fun k ↦ (hs k).trans (h (s k))) =
      cechSingularBicomplexRefinement L U V r h ≫
        cechSingularBicomplexRefinement L V W s hs := by
  ext p a : 2
  simp only [cechSingularBicomplexRefinement_π, HomologicalComplex.comp_f, Category.assoc,
    cechSingularBicomplexRefinement_π_assoc, subsetCochainComplexPullback_comp, Function.comp_assoc]

/-- The refinement map commutes with the coaugmentations: restricting the cochains of `Y` to the
members of `U` and then to those of `V` is restricting them to the members of `V`. -/
@[reassoc (attr := simp)]
lemma cechSingularCoaugmentation_comp_cechSingularBicomplexRefinement :
    cechSingularCoaugmentation L U ≫ (cechSingularBicomplexRefinement L U V r h).f 0 =
      cechSingularCoaugmentation L V := by
  ext a : 1
  simp

/-- The refinement map of twisted Čech–singular total complexes, induced by
`cechSingularBicomplexRefinement`. -/
def cechSingularTotalRefinement : cechSingularTotal L U ⟶ cechSingularTotal L V :=
  HomologicalComplex₂.total.map (cechSingularBicomplexRefinement L U V r h) (ComplexShape.up ℕ)

/-- The refinement map of total complexes is the map of total complexes induced by the refinement
map of double complexes. -/
lemma cechSingularTotalRefinement_def :
    cechSingularTotalRefinement L U V r h =
      HomologicalComplex₂.total.map (cechSingularBicomplexRefinement L U V r h)
        (ComplexShape.up ℕ) := (rfl)

/-- On the summand of bidegree `(p, q)`, the refinement map of total complexes is the refinement
map of double complexes in that bidegree. -/
@[reassoc (attr := simp)]
lemma ιTotal_cechSingularTotalRefinement (p q n : ℕ) (hn : p + q = n) :
    (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) p q n hn ≫
        (cechSingularTotalRefinement L U V r h).f n =
      ((cechSingularBicomplexRefinement L U V r h).f p).f q ≫
        (cechSingularBicomplex L V).ιTotal (ComplexShape.up ℕ) p q n hn := by
  rw [cechSingularTotalRefinement_def, HomologicalComplex₂.ιTotal_map]

/-- The refinement map of total complexes along the identity of `U` is the identity. -/
@[simp]
lemma cechSingularTotalRefinement_id :
    cechSingularTotalRefinement L U U id (fun _ ↦ le_rfl) = 𝟙 _ := by
  rw [cechSingularTotalRefinement_def, cechSingularBicomplexRefinement_id,
    HomologicalComplex₂.total.map_id]

/-- Refinement maps of total complexes compose: refining `U` to `V` along `r` and then `V` to `W`
along `s` is refining `U` to `W` along `r ∘ s`. -/
lemma cechSingularTotalRefinement_comp {τ : Type v} (W : τ → Opens Y) (s : τ → κ)
    (hs : ∀ k, W k ≤ V (s k)) :
    cechSingularTotalRefinement L U W (r ∘ s) (fun k ↦ (hs k).trans (h (s k))) =
      cechSingularTotalRefinement L U V r h ≫ cechSingularTotalRefinement L V W s hs := by
  rw [cechSingularTotalRefinement_def, cechSingularBicomplexRefinement_comp,
    HomologicalComplex₂.total.map_comp, cechSingularTotalRefinement_def,
    cechSingularTotalRefinement_def]

/-- The refinement map of total complexes commutes with the augmentations from the cochains of
`Y`. -/
@[reassoc (attr := simp)]
lemma cechSingularAugmentation_comp_cechSingularTotalRefinement :
    cechSingularAugmentation L U ≫ cechSingularTotalRefinement L U V r h =
      cechSingularAugmentation L V := by
  simp only [cechSingularAugmentation_eq, cechSingularTotalRefinement_def,
    HomologicalComplex₂.totalCoaugmentation_total_map,
    cechSingularCoaugmentation_comp_cechSingularBicomplexRefinement]

end Refinement

section Pullback

/-! ### Naturality in the space -/

variable {X : TopCat.{v}} {κ : Type v} (V : κ → Opens X) (f : X ⟶ Y) (r : κ → ι)
  (h : ∀ j, V j ≤ (Opens.map f).obj (U (r j)))

/-- The pullback map of twisted Čech–singular double complexes along a continuous map
`f : X ⟶ Y`, from the family `U` of opens of `Y` with values in `L` to a family `V` of opens of
`X` with values in the pullback of `L` along `f`, where `V j` lies in the preimage of `U (r j)`
for every `j`: its factor at a tuple `b` of indices of `V` is the pullback, along the
restriction of `f`, of the factor of the tuple `r ∘ b` of indices of `U`
(`cechSingularBicomplexPullback_π`). -/
def cechSingularBicomplexPullback :
    cechSingularBicomplex L U ⟶
      cechSingularBicomplex ((LocalCoefficientSystem.pullback f.hom).obj L) V where
  f p := cechSingularBicomplexLift _ V p fun b ↦ cechSingularBicomplexπ L U p (r ∘ b) ≫
    restrictCochainComplexPullback L f (openCoverTupleIntersection_subset_preimage_of_le h b)
  comm' := by
    rintro p _ rfl
    ext b : 1
    simp only [Category.assoc, cechSingularBicomplex_d_π, cechSingularBicomplexLift_π_assoc,
      cechSingularBicomplexLift_π, Preadditive.comp_sum, Preadditive.comp_zsmul,
      cechSingularBicomplex_d_π_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp,
      subsetCochainComplexPullback_comp_restrictCochainComplexPullback,
      restrictCochainComplexPullback_comp_subsetCochainComplexPullback, Function.comp_assoc]

/-- On the factor of a tuple `b` of indices of `V`, the pullback map is the pullback along the
restriction of `f` of the factor of `r ∘ b`. -/
@[reassoc (attr := simp)]
lemma cechSingularBicomplexPullback_π (p : ℕ) (b : Fin (p + 1) → κ) :
    (cechSingularBicomplexPullback L U V f r h).f p ≫
        cechSingularBicomplexπ ((LocalCoefficientSystem.pullback f.hom).obj L) V p b =
      cechSingularBicomplexπ L U p (r ∘ b) ≫
        restrictCochainComplexPullback L f (openCoverTupleIntersection_subset_preimage_of_le h b) :=
  cechSingularBicomplexLift_π _ V p _ b

/-- The pullback map commutes with the coaugmentations: Tau Ceti's pullback of the cochains of
`Y` along `f`, followed by the coaugmentation of `V`, is the coaugmentation of `U` followed by
the pullback map in Čech degree zero. -/
@[reassoc]
lemma cochainComplexPullback_comp_cechSingularCoaugmentation :
    cochainComplexPullback f L ≫
        cechSingularCoaugmentation ((LocalCoefficientSystem.pullback f.hom).obj L) V =
      cechSingularCoaugmentation L U ≫ (cechSingularBicomplexPullback L U V f r h).f 0 := by
  ext a : 1
  simp

/-- The pullback map of double complexes along the identity of `Y` is the refinement map followed
by the identification of `L` with its pullback along the identity. -/
lemma cechSingularBicomplexPullback_id_eq {V : κ → Opens Y}
    (h : ∀ j, V j ≤ (Opens.map (𝟙 Y)).obj (U (r j))) :
    cechSingularBicomplexPullback L U V (𝟙 Y) r h =
      cechSingularBicomplexRefinement L U V r (fun j ↦ (h j).trans_eq (Opens.map_id_obj _)) ≫
        cechSingularBicomplexCoefficientMap V
          (K := (LocalCoefficientSystem.pullback (𝟙 Y : Y ⟶ Y).hom).obj L)
          ((LocalCoefficientSystem.pullbackIdIso (R := R) Y).inv.app L) := by
  ext p b : 2
  rw [cechSingularBicomplexPullback_π, HomologicalComplex.comp_f, Category.assoc,
    cechSingularBicomplexCoefficientMap_f_π, cechSingularBicomplexRefinement_π_assoc]
  -- The subset hypothesis is about the preimage under the identity, which is the subset itself
  -- only once unfolded, so `restrictCochainComplexPullback_id` applies by unification.
  exact congrArg (_ ≫ ·) (restrictCochainComplexPullback_id L _)

/-- The pullback map of double complexes along the identity of `Y`, from `U` to itself, is the
identification of `L` with its pullback along the identity. -/
lemma cechSingularBicomplexPullback_id :
    cechSingularBicomplexPullback L U U (𝟙 Y) id (fun j ↦ (Opens.map_id_obj (U j)).ge) =
      cechSingularBicomplexCoefficientMap U
        (K := (LocalCoefficientSystem.pullback (𝟙 Y : Y ⟶ Y).hom).obj L)
        ((LocalCoefficientSystem.pullbackIdIso (R := R) Y).inv.app L) := by
  rw [cechSingularBicomplexPullback_id_eq, cechSingularBicomplexRefinement_id, Category.id_comp]

/-- Pullback maps of double complexes compose: pulling back along `e ≫ f`, followed by the
identification of the pullback of `L` along `e ≫ f` with its pullback along `f` and then `e`,
is pulling back along `f` and then along `e`. -/
@[reassoc]
lemma cechSingularBicomplexPullback_comp {T : TopCat.{v}} {τ : Type v} (W : τ → Opens T)
    (e : T ⟶ X) (s : τ → κ) (hs : ∀ k, W k ≤ (Opens.map e).obj (V (s k))) :
    cechSingularBicomplexPullback L U W (e ≫ f) (r ∘ s)
        (fun k ↦ (hs k).trans ((Opens.map e).monotone (h (s k)))) ≫
      cechSingularBicomplexCoefficientMap W
        (L := (LocalCoefficientSystem.pullback (e ≫ f).hom).obj L)
        (K := (LocalCoefficientSystem.pullback e.hom).obj
          ((LocalCoefficientSystem.pullback f.hom).obj L))
        ((LocalCoefficientSystem.pullbackCompIso e.hom f.hom).hom.app L) =
    cechSingularBicomplexPullback L U V f r h ≫
      cechSingularBicomplexPullback ((LocalCoefficientSystem.pullback f.hom).obj L) V W e s hs := by
  ext p b : 2
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    cechSingularBicomplexCoefficientMap_f_π, cechSingularBicomplexPullback_π_assoc,
    cechSingularBicomplexPullback_π, cechSingularBicomplexPullback_π_assoc,
    ← restrictCochainComplexPullback_comp]
  -- The tuples `(r ∘ s) ∘ b` and `r ∘ (s ∘ b)` agree by definition.
  rfl

/-- The pullback map of twisted Čech–singular total complexes along `f`, induced by
`cechSingularBicomplexPullback`. -/
def cechSingularTotalPullback :
    cechSingularTotal L U ⟶ cechSingularTotal ((LocalCoefficientSystem.pullback f.hom).obj L) V :=
  HomologicalComplex₂.total.map (cechSingularBicomplexPullback L U V f r h) (ComplexShape.up ℕ)

/-- The pullback map of total complexes is the map of total complexes induced by the pullback map
of double complexes. -/
lemma cechSingularTotalPullback_def :
    cechSingularTotalPullback L U V f r h =
      HomologicalComplex₂.total.map (cechSingularBicomplexPullback L U V f r h)
        (ComplexShape.up ℕ) := (rfl)

/-- On the summand of bidegree `(p, q)`, the pullback map of total complexes is the pullback map
of double complexes in that bidegree. -/
@[reassoc (attr := simp)]
lemma ιTotal_cechSingularTotalPullback (p q n : ℕ) (hn : p + q = n) :
    (cechSingularBicomplex L U).ιTotal (ComplexShape.up ℕ) p q n hn ≫
        (cechSingularTotalPullback L U V f r h).f n =
      ((cechSingularBicomplexPullback L U V f r h).f p).f q ≫
        (cechSingularBicomplex ((LocalCoefficientSystem.pullback f.hom).obj L) V).ιTotal
          (ComplexShape.up ℕ) p q n hn := by
  rw [cechSingularTotalPullback_def, HomologicalComplex₂.ιTotal_map]

/-- The pullback map of total complexes commutes with the augmentations: Tau Ceti's pullback of
the cochains of `Y` along `f`, followed by the augmentation of `V`, is the augmentation of `U`
followed by the pullback map of total complexes. -/
@[reassoc]
lemma cochainComplexPullback_comp_cechSingularAugmentation :
    cochainComplexPullback f L ≫
        cechSingularAugmentation ((LocalCoefficientSystem.pullback f.hom).obj L) V =
      cechSingularAugmentation L U ≫ cechSingularTotalPullback L U V f r h := by
  simp only [cechSingularAugmentation_eq, cechSingularTotalPullback_def,
    HomologicalComplex₂.comp_totalCoaugmentation,
    HomologicalComplex₂.totalCoaugmentation_total_map,
    cochainComplexPullback_comp_cechSingularCoaugmentation L U V f r h]

/-- The pullback map of total complexes along the identity of `Y` is the refinement map followed
by the identification of `L` with its pullback along the identity. -/
lemma cechSingularTotalPullback_id_eq {V : κ → Opens Y}
    (h : ∀ j, V j ≤ (Opens.map (𝟙 Y)).obj (U (r j))) :
    cechSingularTotalPullback L U V (𝟙 Y) r h =
      cechSingularTotalRefinement L U V r (fun j ↦ (h j).trans_eq (Opens.map_id_obj _)) ≫
        cechSingularTotalCoefficientMap V
          (K := (LocalCoefficientSystem.pullback (𝟙 Y : Y ⟶ Y).hom).obj L)
          ((LocalCoefficientSystem.pullbackIdIso (R := R) Y).inv.app L) := by
  rw [cechSingularTotalPullback_def, cechSingularBicomplexPullback_id_eq,
    HomologicalComplex₂.total.map_comp, cechSingularTotalRefinement_def,
    cechSingularTotalCoefficientMap_eq]

/-- The pullback map of total complexes along the identity of `Y`, from `U` to itself, is the
identification of `L` with its pullback along the identity. -/
lemma cechSingularTotalPullback_id :
    cechSingularTotalPullback L U U (𝟙 Y) id (fun j ↦ (Opens.map_id_obj (U j)).ge) =
      cechSingularTotalCoefficientMap U
        (K := (LocalCoefficientSystem.pullback (𝟙 Y : Y ⟶ Y).hom).obj L)
        ((LocalCoefficientSystem.pullbackIdIso (R := R) Y).inv.app L) := by
  rw [cechSingularTotalPullback_id_eq, cechSingularTotalRefinement_id, Category.id_comp]

/-- Pullback maps of total complexes compose: pulling back along `e ≫ f`, followed by the
identification of the pullback of `L` along `e ≫ f` with its pullback along `f` and then `e`,
is pulling back along `f` and then along `e`. -/
@[reassoc]
lemma cechSingularTotalPullback_comp {T : TopCat.{v}} {τ : Type v} (W : τ → Opens T)
    (e : T ⟶ X) (s : τ → κ) (hs : ∀ k, W k ≤ (Opens.map e).obj (V (s k))) :
    cechSingularTotalPullback L U W (e ≫ f) (r ∘ s)
        (fun k ↦ (hs k).trans ((Opens.map e).monotone (h (s k)))) ≫
      cechSingularTotalCoefficientMap W
        (L := (LocalCoefficientSystem.pullback (e ≫ f).hom).obj L)
        (K := (LocalCoefficientSystem.pullback e.hom).obj
          ((LocalCoefficientSystem.pullback f.hom).obj L))
        ((LocalCoefficientSystem.pullbackCompIso e.hom f.hom).hom.app L) =
    cechSingularTotalPullback L U V f r h ≫
      cechSingularTotalPullback ((LocalCoefficientSystem.pullback f.hom).obj L) V W e s hs := by
  rw [cechSingularTotalPullback_def, cechSingularTotalCoefficientMap_eq,
    ← HomologicalComplex₂.total.map_comp, cechSingularBicomplexPullback_comp,
    HomologicalComplex₂.total.map_comp, cechSingularTotalPullback_def,
    cechSingularTotalPullback_def]

end Pullback

end SymplecticGeometry
