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

* `TauCeti.LocalCoefficientSystem.cechSingularCosimplicial L U`: the cosimplicial cochain complex
  whose term in degree `[p]` is the product above, over Tau Ceti's intersections
  `TauCeti.TopCat.openCoverTupleIntersection U a`, with restrictions as cosimplicial maps.
* `TauCeti.LocalCoefficientSystem.cechSingularBicomplex L U`: its alternating coface map complex, a
  `HomologicalComplex₂` indexed by `ℕ × ℕ`, whose first differential is the Čech differential
  (the alternating sum of the restrictions, `cechSingularBicomplex_d_π`) and whose second is the
  singular coboundary of each factor. Its columns are used through the projections
  `cechSingularBicomplexπ` to the factors, the maps `cechSingularBicomplexLift` built from
  factors, and the extensionality lemma `cechSingularBicomplex_hom_ext`. The projections are
  chain maps, so they commute with the second differential; on elements, Tau Ceti's
  `HomologicalComplex.Hom.comm_apply` says so. A single term of bidegree `(p, q)` is the product
  of the modules of `q`-cochains of the intersections, since evaluation in a degree preserves
  products: `cechSingularBicomplex_X_X_ext` and `cechSingularBicomplex_X_X_hom_ext` compare
  its elements and maps into it through the components `(cechSingularBicomplexπ L U p a).f q`.
* `TauCeti.LocalCoefficientSystem.cechSingularCosimplicialMap L U L' V r φ hφ`: the map of
  cosimplicial cochain complexes from `U` with values in `L` to a family `V` of opens of another
  space with values in `L'`, assembled factor by factor from a reindexing `r` of tuples and maps
  `φ p b` from the factor of `r ∘ b` to the factor of `b` that commute with restriction
  (`cechSingularCosimplicialMap_app_π`).
  `TauCeti.LocalCoefficientSystem.cechSingularBicomplexMap L U L' V r φ hφ` is its image under the
  alternating coface map complex (`cechSingularBicomplexMap_eq`, `cechSingularBicomplexMap_π`), so
  that Mathlib's `AlgebraicTopology.AlternatingCofaceMapComplex.map` gives the commutation with the
  Čech differential. The coefficient, refinement and pullback maps of
  `SymplecticGeometry.Topology.Sheaves.Cech.Singular.Functoriality` are built with them.
* `TauCeti.LocalCoefficientSystem.cechSingularBicomplexRowIso L U q`: the row of the double complex
  in singular degree `q` is, with identity components, the alternating coface map complex of the
  cosimplicial module of degree `q` cochains. It is the general comparison
  `AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso` for evaluation in
  degree `q`, and lets results on alternating coface map complexes, such as Tau Ceti's
  `CategoryTheory.CosimplicialObject.Augmented.ExtraCodegeneracy.homotopyEquiv`, apply to a row. Its
  components keep the factor at each tuple (`cechSingularBicomplexRowIso_hom_f_pi_π_f`,
  `cechSingularBicomplexRowIso_inv_f_cechSingularBicomplexπ_f`, with their `_assoc` and `_apply`
  forms; the first is a simp lemma). Elements of the terms of the cosimplicial module are compared
  through their factors by `cechSingularCosimplicial_obj_X_ext`, and `cechSingularCosimplicialXLift`
  builds maps from a module into such a term out of their components.
* `TauCeti.LocalCoefficientSystem.cechSingularTotal L U`: its total complex, with the sign
  `(-1) ^ p` on the singular differential in bidegree `(p, q)`.
* `TauCeti.LocalCoefficientSystem.cechSingularAugmentation L U`: the chain map from the cochains of
  `Y` to the total complex, restriction to each `U i` in Čech degree zero. It is Tau Ceti's
  `HomologicalComplex₂.totalCoaugmentation` of the column map `cechSingularCoaugmentation`, which
  vanishes after the Čech differential (`cechSingularCoaugmentation_d`).
* `TauCeti.LocalCoefficientSystem.cechSingularSmallCoaugmentation L U`: the same column map out of
  the cochains on simplices small for `U`
  (`TauCeti.LocalCoefficientSystem.smallCochainComplexOfFamily`), restricting them to every `U i`.
  It also vanishes after the Čech differential (`cechSingularSmallCoaugmentation_d`), and
  `cechSingularCoaugmentation` factors through it by restriction of all cochains to the small ones
  (`cochainComplexToSmallOfFamily_comp_cechSingularSmallCoaugmentation`). It is the cochain
  counterpart of Tau Ceti's `TauCeti.TopCat.openCoverSmallSingularAugmentation`
  (`AlgebraicTopology/Singular/Cech/SmallChains.lean`) for small chains. Its counterpart
  `cechSingularCosimplicialSmallCoaugmentation` is the same restriction, into the term of degree
  `⦋0⦌` of the cosimplicial object
  (`cechSingularSmallCoaugmentation_f_comp_cechSingularBicomplexRowIso_hom_f`).

## Implementation notes

The complex is unnormalized, like Tau Ceti's `TauCeti.TopCat.openCoverSingularBicomplex` and
`TauCeti.TopCat.openCoverSingularTotal` (`AlgebraicTopology/Singular/Cech/DoubleComplex.lean`),
the analogous construction for chains with constant coefficients, which this file follows: there
the Čech nerve of the cover is fed into singular chains and then into
`alternatingFaceMapComplex` and `HomologicalComplex₂.total`; here a cosimplicial object of
cochain complexes is fed into Mathlib's `AlgebraicTopology.alternatingCofaceMapComplex` and
`HomologicalComplex₂.total`. The tuples `a` may repeat indices.

Mathlib's `CategoryTheory.cechComplexFunctor`
(`Mathlib/CategoryTheory/Sites/SheafCohomology/Cech.lean`), applied to the presheaf
`V ↦ C(V; L|V)` on `Opens Y`, gives a complex isomorphic to this one but not equal to it: its term
at a tuple `a` is the presheaf at the categorical product `∏ᶜ fun j ↦ U (a j)` in `Opens Y`, which
`limit` chooses and which equals `openCoverTupleIntersection U a` only propositionally. Its columns
are cochains of other subspaces than the intersections, joined to them by `eqToHom`, and Tau
Ceti's augmentation `TauCeti.CategoryTheory.cechAugmentation`, taken at `isTerminalTop`, starts
from the cochains of the subspace `⊤` rather than from those of `Y`.
So the cosimplicial object is written out here, over the intersections themselves, and the double
complex is the unfolded body of its alternating coface map complex (`cechSingularBicomplex_eq`).
The isomorphism with Mathlib's complex is `cechComplexRestrictCochainComplexPresheafIso`,
`cechTotalComplexRestrictIntCochainComplexPresheafIso` compares the totals over `ℤ`, and
`restrictCochainComplexTopIso_hom_comp_cechAugmentation_f_zero_comp` says that the first
isomorphism takes that augmentation to `cechSingularCoaugmentation`; all three are in
`SymplecticGeometry.Topology.Sheaves.Cech.Singular.Hypercohomology`.
The formula for the Čech differential, `cechSingularBicomplex_d_π`, and its proof follow Tau
Ceti's `TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π`.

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

end TauCeti.TopCat

namespace TauCeti.LocalCoefficientSystem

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

/-- Two elements of the term of bidegree `(p, q)` of the double complex are equal if their
components at every tuple are. -/
lemma cechSingularBicomplex_X_X_ext {p q : ℕ} {x y : ((cechSingularBicomplex L U).X p).X q}
    (h : ∀ a, (cechSingularBicomplexπ L U p a).f q x = (cechSingularBicomplexπ L U p a).f q y) :
    x = y :=
  Concrete.Pi.map_ext _ (HomologicalComplex.eval _ _ q) x y h

/-- Two elements of `((cechSingularCosimplicial L U).obj ⦋p⦌).X q` are equal if their components
at every tuple are. -/
lemma cechSingularCosimplicial_obj_X_ext {p q : ℕ}
    {x y : ((cechSingularCosimplicial L U).obj ⦋p⦌).X q}
    (h : ∀ a : Fin (p + 1) → ι,
      (Pi.π (fun a : Fin (p + 1) → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a))
          a).f q x =
        (Pi.π (fun a : Fin (p + 1) → ι ↦
          restrictCochainComplex L (openCoverTupleIntersection U a)) a).f q y) :
    x = y :=
  Concrete.Pi.map_ext _ (HomologicalComplex.eval _ _ q) x y h

/-- The map from a module `M` into `((cechSingularCosimplicial L U).obj ⦋p⦌).X q` whose component
at each tuple `a` is `φ a`. Evaluation in degree `q` preserves products, so this term is the
product of the modules of `q`-cochains of the intersections. -/
def cechSingularCosimplicialXLift (p q : ℕ) {M : ModuleCat.{max v w} R}
    (φ : ∀ a : Fin (p + 1) → ι,
      M ⟶ (restrictCochainComplex L (openCoverTupleIntersection U a)).X q) :
    M ⟶ ((cechSingularCosimplicial L U).obj ⦋p⦌).X q :=
  Pi.lift φ ≫ inv (piComparison (HomologicalComplex.eval _ _ q)
    (fun a : Fin (p + 1) → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a)))

/-- The component of `cechSingularCosimplicialXLift L U p q φ` at the tuple `a` is `φ a`. -/
@[reassoc (attr := simp)]
lemma cechSingularCosimplicialXLift_π (p q : ℕ) {M : ModuleCat.{max v w} R}
    (φ : ∀ a : Fin (p + 1) → ι,
      M ⟶ (restrictCochainComplex L (openCoverTupleIntersection U a)).X q)
    (a : Fin (p + 1) → ι) :
    cechSingularCosimplicialXLift L U p q φ ≫
        (Pi.π (fun a : Fin (p + 1) → ι ↦
          restrictCochainComplex L (openCoverTupleIntersection U a)) a).f q = φ a := by
  rw [cechSingularCosimplicialXLift, Category.assoc, ← HomologicalComplex.eval_map,
    inv_piComparison_comp_map_π]
  -- The factors `(HomologicalComplex.eval _ _ q).obj _` of the product are the modules
  -- `HomologicalComplex.X _ q` of `φ` by definition of `eval`, which `rw` does not see.
  exact Pi.lift_comp_π φ a

/-- The component of `cechSingularCosimplicialXLift L U p q φ` at the tuple `a`, on elements. -/
-- `@[simp↓]`: the keys of the left side keep structure projections, such as those of the product
-- of the complexes `restrictCochainComplex` and of `⦋p⦌.len`. `simp` reduces those in a goal before
-- it tries post lemmas, so the keys no longer match then (`simp -proj` does use the lemma); a
-- pre-simp lemma is tried before that.
@[simp↓]
lemma cechSingularCosimplicialXLift_π_apply (p q : ℕ) {M : ModuleCat.{max v w} R}
    (φ : ∀ a : Fin (p + 1) → ι,
      M ⟶ (restrictCochainComplex L (openCoverTupleIntersection U a)).X q)
    (a : Fin (p + 1) → ι) (m : M) :
    (Pi.π (fun a : Fin (p + 1) → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a))
        a).f q (cechSingularCosimplicialXLift L U p q φ m) = φ a m := by
  rw [← ModuleCat.comp_apply, cechSingularCosimplicialXLift_π]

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


section Map

variable {Y' : TopCat.{v}} (L' : LocalCoefficientSystem.{u, v, w} R Y') {κ : Type v}
  (V : κ → Opens Y') (r : κ → ι)
  (φ : ∀ (p : ℕ) (b : Fin (p + 1) → κ),
    restrictCochainComplex L (openCoverTupleIntersection U (r ∘ b)) ⟶
      restrictCochainComplex L' (openCoverTupleIntersection V b))
  (hφ : ∀ (m n : ℕ) (b : Fin (n + 1) → κ) (g : Fin (m + 1) →o Fin (n + 1)),
    subsetCochainComplexPullback L (openCoverTupleIntersection_subset_comp U (r ∘ b) g) ≫
        φ n b =
      φ m (b ∘ g) ≫
        subsetCochainComplexPullback L' (openCoverTupleIntersection_subset_comp V b g))

/-- The map of cosimplicial cochain complexes from the family `U` with values in `L` to the
family `V` with values in `L'` assembled factor by factor: in degree `[p]`, its factor at a tuple
`b` of indices of `V` is the factor of the tuple `r ∘ b` of indices of `U` followed by `φ p b`
(`cechSingularCosimplicialMap_app_π`). It is natural because the maps `φ` commute with the
restrictions `subsetCochainComplexPullback` along every monotone map of tuple positions `g`. -/
def cechSingularCosimplicialMap :
    cechSingularCosimplicial L U ⟶ cechSingularCosimplicial L' V where
  app n := Pi.lift fun b ↦ Pi.π _ (r ∘ b) ≫ φ n.len b
  naturality m n α := by
    refine Pi.hom_ext _ _ fun b ↦ ?_
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    exact congrArg _ (hφ _ _ b α.toOrderHom)

/-- In degree `[p]`, on the factor of a tuple `b` of indices of `V`, the map
`cechSingularCosimplicialMap` is the factor of `r ∘ b` followed by `φ p b`. -/
@[reassoc (attr := simp)]
lemma cechSingularCosimplicialMap_app_π (n : SimplexCategory) (b : Fin (n.len + 1) → κ) :
    (cechSingularCosimplicialMap L U L' V r φ hφ).app n ≫ Pi.π _ b =
      Pi.π (fun a : Fin (n.len + 1) → ι ↦
          restrictCochainComplex L (openCoverTupleIntersection U a)) (r ∘ b) ≫ φ n.len b :=
  Pi.lift_comp_π _ _

/-- The map of double complexes from the family `U` with values in `L` to the family `V` with
values in `L'` assembled factor by factor: its factor at a tuple `b` of indices of `V` is the
factor of the tuple `r ∘ b` of indices of `U` followed by `φ p b`
(`cechSingularBicomplexMap_π`). It is the image of `cechSingularCosimplicialMap` under the
alternating coface map complex (`cechSingularBicomplexMap_eq`). -/
def cechSingularBicomplexMap : cechSingularBicomplex L U ⟶ cechSingularBicomplex L' V :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map
    (cechSingularCosimplicialMap L U L' V r φ hφ)

/-- The map `cechSingularBicomplexMap` is the image of `cechSingularCosimplicialMap` under the
alternating coface map complex, through the identifications `cechSingularBicomplex_eq` of source
and target with the alternating coface map complexes. -/
lemma cechSingularBicomplexMap_eq :
    cechSingularBicomplexMap L U L' V r φ hφ =
      eqToHom (cechSingularBicomplex_eq L U) ≫
        (AlgebraicTopology.alternatingCofaceMapComplex _).map
          (cechSingularCosimplicialMap L U L' V r φ hφ) ≫
        eqToHom (cechSingularBicomplex_eq L' V).symm := by
  -- Here `cechSingularBicomplex` unfolds, so both equations are `rfl` and their `eqToHom` are
  -- identities; a `rw` would leave a goal that is ill-typed at reducible transparency.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- On the factor of a tuple `b` of indices of `V`, the map `cechSingularBicomplexMap` is the
factor of `r ∘ b` followed by `φ p b`. -/
@[reassoc (attr := simp)]
lemma cechSingularBicomplexMap_π (p : ℕ) (b : Fin (p + 1) → κ) :
    (cechSingularBicomplexMap L U L' V r φ hφ).f p ≫ cechSingularBicomplexπ L' V p b =
      cechSingularBicomplexπ L U p (r ∘ b) ≫ φ p b :=
  -- The column of the alternating coface map complex in degree `p` is the term of the
  -- cosimplicial object in degree `[p]`, and `cechSingularBicomplexπ` is its `Pi.π`, by
  -- definition.
  cechSingularCosimplicialMap_app_π L U L' V r φ hφ ⦋p⦌ b

end Map

/-- The row of the double complex in singular degree `q` is the alternating coface map complex
of the cosimplicial module `cechSingularCosimplicial L U ⋙ HomologicalComplex.eval _ _ q` of
degree `q` cochains. Its components keep the factor at each tuple: use
`cechSingularBicomplexRowIso_hom_f_pi_π_f` and
`cechSingularBicomplexRowIso_inv_f_cechSingularBicomplexπ_f`, and their `_assoc` and `_apply`
forms. -/
def cechSingularBicomplexRowIso (q : ℕ) :
    ((HomologicalComplex.eval _ _ q).mapHomologicalComplex _).obj (cechSingularBicomplex L U) ≅
      (AlgebraicTopology.alternatingCofaceMapComplex _).obj
        (cechSingularCosimplicial L U ⋙ HomologicalComplex.eval _ _ q) :=
  (AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (HomologicalComplex.eval _ _ q)).app (cechSingularCosimplicial L U)

/-- The components of `cechSingularBicomplexRowIso` are identities: the `eqToHom` of the
equation `cechSingularBicomplex_X`. Outside this file the `eqToHom` does not reduce, so
`cechSingularBicomplexRowIso_hom_f_pi_π_f` is the form to use. -/
lemma cechSingularBicomplexRowIso_hom_f (q p : ℕ) :
    (cechSingularBicomplexRowIso L U q).hom.f p =
      eqToHom (congrArg (fun K ↦ HomologicalComplex.X K q) (cechSingularBicomplex_X L U p)) :=
  -- Here `cechSingularBicomplex` unfolds, so the equation is `rfl` and its `eqToHom` is the
  -- identity.
  (AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso_hom_app_f _ _ p).trans
    (eqToHom_refl _ _).symm

/-- The components of the inverse of `cechSingularBicomplexRowIso` are identities: the `eqToHom`
of the equation `cechSingularBicomplex_X`. Outside this file the `eqToHom` does not reduce, so
`cechSingularBicomplexRowIso_inv_f_cechSingularBicomplexπ_f` is the form to use. -/
lemma cechSingularBicomplexRowIso_inv_f (q p : ℕ) :
    (cechSingularBicomplexRowIso L U q).inv.f p =
      eqToHom (congrArg (fun K ↦ HomologicalComplex.X K q) (cechSingularBicomplex_X L U p)).symm :=
  -- Here `cechSingularBicomplex` unfolds, so the equation is `rfl` and its `eqToHom` is the
  -- identity.
  (AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso_inv_app_f _ _ p).trans
    (eqToHom_refl _ _).symm

/-- The component of `cechSingularBicomplexRowIso` in Čech degree `p` keeps the factor at each
tuple `a`: followed by the projection of the product to the factor at `a`, it is the component
`(cechSingularBicomplexπ L U p a).f q`. -/
@[simp]
lemma cechSingularBicomplexRowIso_hom_f_pi_π_f (q p : ℕ) (a : Fin (p + 1) → ι) :
    (cechSingularBicomplexRowIso L U q).hom.f p ≫
        (Pi.π (fun a : Fin (p + 1) → ι ↦
          restrictCochainComplex L (openCoverTupleIntersection U a)) a).f q =
      (cechSingularBicomplexπ L U p a).f q := by
  rw [cechSingularBicomplexRowIso_hom_f]
  -- Here `cechSingularBicomplex` unfolds, so the `eqToHom` is the identity by definition.
  exact Category.id_comp _

-- The codomain of `(cechSingularBicomplexRowIso L U q).hom.f p` is the domain of the projection
-- only after unfolding, so `Category.assoc` does not apply, and `reassoc` would leave this form
-- left-associated, where `simp` cannot use it on `f ≫ g ≫ h`. It is stated by hand.
@[simp]
lemma cechSingularBicomplexRowIso_hom_f_pi_π_f_assoc (q p : ℕ) (a : Fin (p + 1) → ι)
    {M : ModuleCat.{max v w} R}
    (g : (restrictCochainComplex L (openCoverTupleIntersection U a)).X q ⟶ M) :
    (cechSingularBicomplexRowIso L U q).hom.f p ≫
        (Pi.π (fun a : Fin (p + 1) → ι ↦
          restrictCochainComplex L (openCoverTupleIntersection U a)) a).f q ≫ g =
      (cechSingularBicomplexπ L U p a).f q ≫ g :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ g) (cechSingularBicomplexRowIso_hom_f_pi_π_f ..))

/-- The component of `cechSingularBicomplexRowIso` in Čech degree `p` keeps the factor at each
tuple `a`, on elements: the factor at `a` of the image of `x` is
`(cechSingularBicomplexπ L U p a).f q x`. -/
lemma cechSingularBicomplexRowIso_hom_f_pi_π_f_apply (q p : ℕ) (a : Fin (p + 1) → ι)
    (x : ((cechSingularBicomplex L U).X p).X q) :
    (Pi.π (fun a : Fin (p + 1) → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a))
        a).f q ((cechSingularBicomplexRowIso L U q).hom.f p x) =
      (cechSingularBicomplexπ L U p a).f q x := by
  rw [cechSingularBicomplexRowIso_hom_f]
  -- Here `cechSingularBicomplex` unfolds, so the `eqToHom` is the identity by definition.
  rfl

/-- The inverse of the component of `cechSingularBicomplexRowIso` in Čech degree `p` keeps the
factor at each tuple `a`: followed by `(cechSingularBicomplexπ L U p a).f q`, it is the
projection of the product to the factor at `a`. -/
-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `x ≫ 𝟙 _ = x` and on `𝟙 _ ≫ x = x`, for the left side `x`, which it proves
-- while this lemma is untagged. The tag does not help with the statement in the type of the left
-- side, or with that statement followed by a morphism: with it, `simp` stops there at `b = b`.
-- Stated in the type of the right side, which is that of the left side only up to unfolding
-- `cechSingularBicomplex`, so that `simp only` with this lemma proves its statement. The objects
-- of the composite are pinned to those of the left side, so that the `_assoc` form is unchanged.
@[reassoc]
lemma cechSingularBicomplexRowIso_inv_f_cechSingularBicomplexπ_f (q p : ℕ)
    (a : Fin (p + 1) → ι) :
    Eq (α := (∏ᶜ fun a : Fin (p + 1) → ι ↦
        restrictCochainComplex L (openCoverTupleIntersection U a)).X q ⟶
          (restrictCochainComplex L (openCoverTupleIntersection U a)).X q)
      (CategoryStruct.comp
        (X := ((AlgebraicTopology.alternatingCofaceMapComplex _).obj
          (cechSingularCosimplicial L U ⋙ HomologicalComplex.eval _ _ q)).X p)
        (Y := (((HomologicalComplex.eval _ _ q).mapHomologicalComplex _).obj
          (cechSingularBicomplex L U)).X p)
        (Z := (restrictCochainComplex L (openCoverTupleIntersection U a)).X q)
        ((cechSingularBicomplexRowIso L U q).inv.f p) ((cechSingularBicomplexπ L U p a).f q))
      ((Pi.π (fun a : Fin (p + 1) → ι ↦
        restrictCochainComplex L (openCoverTupleIntersection U a)) a).f q) := by
  rw [cechSingularBicomplexRowIso_inv_f]
  -- Here `cechSingularBicomplex` unfolds, so the `eqToHom` is the identity by definition.
  exact Category.id_comp _

/-- The inverse of the component of `cechSingularBicomplexRowIso` in Čech degree `p` keeps the
factor at each tuple `a`, on elements. -/
lemma cechSingularBicomplexRowIso_inv_f_cechSingularBicomplexπ_f_apply (q p : ℕ)
    (a : Fin (p + 1) → ι) (x : ((cechSingularCosimplicial L U).obj ⦋p⦌).X q) :
    (cechSingularBicomplexπ L U p a).f q ((cechSingularBicomplexRowIso L U q).inv.f p x) =
      (Pi.π (fun a : Fin (p + 1) → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a))
        a).f q x := by
  rw [cechSingularBicomplexRowIso_inv_f]
  -- Here `cechSingularBicomplex` unfolds, so the `eqToHom` is the identity by definition.
  rfl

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

/-- The coaugmentation by the small cochains, as a map into the term of degree `⦋0⦌` of the
cosimplicial object `cechSingularCosimplicial L U`: restriction of the small cochains to every
member `U (a 0)` of the family. -/
def cechSingularCosimplicialSmallCoaugmentation :
    smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y)) ⟶
      (cechSingularCosimplicial L U).obj ⦋0⦌ :=
  Pi.lift fun a ↦ smallCochainComplexOfFamilyToSubset L (fun i ↦ (U i : Set Y))
    (openCoverTupleIntersection_subset U a 0)

/-- On the factor of `a`, `cechSingularCosimplicialSmallCoaugmentation` is restriction to
`openCoverTupleIntersection U a = U (a 0)`. -/
@[reassoc (attr := simp)]
lemma cechSingularCosimplicialSmallCoaugmentation_π (a : Fin 1 → ι) :
    cechSingularCosimplicialSmallCoaugmentation L U ≫
        Pi.π (fun a : Fin 1 → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U a)) a =
      smallCochainComplexOfFamilyToSubset L (fun i ↦ (U i : Set Y))
        (openCoverTupleIntersection_subset U a 0) :=
  Pi.lift_comp_π _ a

/-- `cechSingularCosimplicialSmallCoaugmentation` on elements: its component at `a` is the
restriction to `U (a 0)`. -/
lemma pi_π_f_cechSingularCosimplicialSmallCoaugmentation_f_apply (q : ℕ) (a : Fin 1 → ι)
    (c : (smallCochainComplexOfFamily L (fun i ↦ (U i : Set Y))).X q) :
    (Pi.π (fun b : Fin 1 → ι ↦ restrictCochainComplex L (openCoverTupleIntersection U b)) a).f q
        ((cechSingularCosimplicialSmallCoaugmentation L U).f q c) =
      (smallCochainComplexOfFamilyToSubset L (fun i ↦ (U i : Set Y))
        (openCoverTupleIntersection_subset U a 0)).f q c := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    cechSingularCosimplicialSmallCoaugmentation_π]

/-- In each singular degree `q`, the coaugmentation `cechSingularSmallCoaugmentation` into the
column of Čech degree zero, followed by the component of `cechSingularBicomplexRowIso` there, is
`cechSingularCosimplicialSmallCoaugmentation`. -/
lemma cechSingularSmallCoaugmentation_f_comp_cechSingularBicomplexRowIso_hom_f (q : ℕ) :
    (cechSingularSmallCoaugmentation L U).f q ≫ (cechSingularBicomplexRowIso L U q).hom.f 0 =
      (cechSingularCosimplicialSmallCoaugmentation L U).f q := by
  rw [cechSingularBicomplexRowIso_hom_f]
  -- Here `cechSingularBicomplex` unfolds, so the `eqToHom` is the identity, and both
  -- coaugmentations are the same `Pi.lift` by definition.
  exact Category.comp_id _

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


end TauCeti.LocalCoefficientSystem
