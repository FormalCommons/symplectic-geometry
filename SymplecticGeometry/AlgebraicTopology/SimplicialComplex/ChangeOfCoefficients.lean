/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeChain
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
import SymplecticGeometry.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Change of coefficients of ordered simplicial chains

Applying a ring homomorphism `f : R →+* S` to each coefficient sends the ordered simplicial chains
of an abstract simplicial complex with coefficients in `R`, Tau Ceti's
`TauCeti.OrderedSimplicialChain`, to those with coefficients in `S`. This file shows that this
commutes with the boundary (`TauCeti.OrderedSimplicialChain.boundary_mapRange`) and with the chain
map of a simplicial map (`TauCeti.OrderedSimplicialChain.map_mapRange`), and, for an
injective `f`, preserves and reflects being supported on a family of faces
(`TauCeti.OrderedSimplicialChain.mapRange_mem_supportedOn_iff`) and being a relative top cycle of
a pseudomanifold (`PreAbstractSimplicialComplex.mapRange_mem_relativeTopCycles_iff`). So a ring
isomorphism identifies the relative top cycles with coefficients in the two rings
(`PreAbstractSimplicialComplex.relativeTopCyclesAddEquiv`); with the ring isomorphism from `ℤ` to
`ULift ℤ`, this moves integral relative top cycles to a coefficient ring in a larger universe.
The change of coefficients is also a chain map from the ordered simplicial chain complex with
coefficients in `R` to the restriction of scalars along `f` of the one with coefficients in `S`
(`TauCeti.orderedSimplicialChainComplexCoeffMap`). Its construction follows Tau Ceti's
`signedMorseCochainComplexCoeffMap` (`TauCeti/Geometry/Manifold/Morse/Boundary/Bockstein.lean`),
the change of coefficients of the signed Morse cochain complex, which also lands in a restriction
of scalars and is built with `ModuleCat.semilinearMapAddEquiv`.

## Main definitions

* `TauCeti.orderedSimplicialChainComplexCoeffMap`: the chain map of ordered simplicial chain
  complexes that applies a ring homomorphism to each coefficient.
* `PreAbstractSimplicialComplex.relativeTopCyclesAddEquiv`: the relative top cycles with
  coefficients in isomorphic rings are isomorphic, coefficientwise.

## Main results

* `TauCeti.OrderedSimplicialChain.boundary_mapRange`: a change of coefficients commutes with the
  boundary.
* `TauCeti.OrderedSimplicialChain.map_mapRange`: a change of coefficients commutes with the chain
  map of a simplicial map.
* `TauCeti.orderedSimplicialChainComplexCoeffMap_f_apply`: read on ordered chains, the chain map
  of a change of coefficients applies the ring homomorphism to each coefficient.
* `TauCeti.orderedSimplicialChainComplexCoeffMap_id`,
  `TauCeti.orderedSimplicialChainComplexCoeffMap_comp`: the chain map of a change of coefficients
  is the identity for the identity ring homomorphism and is compatible with composites, through
  Mathlib's `ModuleCat.restrictScalarsId` and `ModuleCat.restrictScalarsComp`.
* `TauCeti.orderedSimplicialChainComplexMap_comp_orderedSimplicialChainComplexCoeffMap`: the chain
  map of a change of coefficients commutes with Tau Ceti's chain map
  `TauCeti.orderedSimplicialChainComplexMap` of a simplicial map.
* `TauCeti.OrderedSimplicialChain.mapRange_cast`: a change of coefficients commutes with moving a
  chain to an equal degree.
* `PreAbstractSimplicialComplex.mapRange_mem_relativeTopCycles_iff`: an injective change of
  coefficients preserves and reflects relative top cycles.
-/

public section

noncomputable section

universe u v w

namespace TauCeti.OrderedSimplicialChain

variable {ι : Type u} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}
  {R : Type v} {S : Type w} [Ring R] [Ring S]

/-- Applying a ring homomorphism to the coefficients of ordered simplicial chains commutes with the
boundary. -/
theorem boundary_mapRange (f : R →+* S) (n : ℕ) (c : OrderedSimplicialChain K R (n + 1)) :
    boundary S n (Finsupp.mapRange f f.map_zero c) =
      Finsupp.mapRange f f.map_zero (boundary R n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapRange_add (map_add f), map_add, map_add, ha, hb,
      Finsupp.mapRange_add (map_add f)]
  | single c a =>
    ext τ
    simp [boundary_single, Finsupp.single_apply, apply_ite f]

omit [LinearOrder ι] in
/-- Applying a ring homomorphism to the coefficients of ordered simplicial chains commutes with
moving them to an equal degree with `LinearEquiv.cast`. -/
theorem mapRange_cast (f : R →+* S) {m n : ℕ} (h : m = n) (c : OrderedSimplicialChain K R m) :
    Finsupp.mapRange f f.map_zero
        (LinearEquiv.cast (R := R) (M := OrderedSimplicialChain K R) h c) =
      LinearEquiv.cast (R := S) (M := OrderedSimplicialChain K S) h
        (Finsupp.mapRange f f.map_zero c) := by
  subst h
  rfl

/-- Applying a ring homomorphism to the coefficients of the chain of a tuple of vertices gives
the chain of the same tuple: its coefficients are signs of permutations, or `0`. -/
@[simp]
theorem mapRange_tupleChain (f : R →+* S) {n : ℕ} (g : Fin (n + 1) → ι) :
    Finsupp.mapRange f f.map_zero (tupleChain (K := K) R g) = tupleChain S g := by
  ext c
  rw [Finsupp.mapRange_apply, tupleChain_apply_eq_dite, tupleChain_apply_eq_dite]
  split_ifs <;> simp

/-- Applying a ring homomorphism to the coefficients of ordered simplicial chains commutes with
the chain map of a simplicial map. -/
theorem map_mapRange {κ : Type*} [LinearOrder κ] {L : _root_.AbstractSimplicialComplex κ}
    (φ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (f : R →+* S) (n : ℕ) (c : OrderedSimplicialChain K R n) :
    map S φ n (Finsupp.mapRange f f.map_zero c) = Finsupp.mapRange f f.map_zero (map R φ n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapRange_add (map_add f), map_add, map_add, ha, hb,
      Finsupp.mapRange_add (map_add f)]
  | single c a =>
    ext d
    rw [Finsupp.mapRange_single, map_single, map_single, _root_.smul_apply,
      Finsupp.mapRange_apply, _root_.smul_apply, ← mapRange_tupleChain f, Finsupp.mapRange_apply,
      smul_eq_mul, smul_eq_mul, map_mul]

omit [LinearOrder ι] in
/-- For an injective ring homomorphism `f`, a chain is supported on `M` exactly when its image
under `f` coefficientwise is. -/
theorem mapRange_mem_supportedOn_iff {f : R →+* S} (hf : Function.Injective f)
    {M : PreAbstractSimplicialComplex ι} {n : ℕ} {c : OrderedSimplicialChain K R n} :
    Finsupp.mapRange f f.map_zero c ∈ supportedOn K S M n ↔ c ∈ supportedOn K R M n := by
  simp only [mem_supportedOn_iff, Finsupp.support_mapRange_of_injective f.map_zero _ hf]

end TauCeti.OrderedSimplicialChain

namespace TauCeti

open CategoryTheory

variable {ι : Type u} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}
  {R : Type v} {S : Type (max u v)} [Ring R] [Ring S]

variable (K) in
/-- The chain map of ordered simplicial chain complexes given by applying a ring homomorphism
`f : R →+* S` to each coefficient. Its target is the ordered simplicial chain complex with
coefficients in `S`, seen as a complex of `R`-modules by restriction of scalars along `f`.

The two complexes must be complexes in the same category of modules, so `S` lives in the universe
of the chains with coefficients in `R`; this allows `R = ℤ` and `S = ULift ℤ`. -/
def orderedSimplicialChainComplexCoeffMap (f : R →+* S) :
    orderedSimplicialChainComplex K R ⟶
      ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj
        (orderedSimplicialChainComplex K S) where
  f n := eqToHom (orderedSimplicialChainComplex_X R n) ≫
    ModuleCat.semilinearMapAddEquiv f _ (ModuleCat.of S (OrderedSimplicialChain K S n))
      (Finsupp.mapRange.linearMap f.toSemilinearMap) ≫
    (ModuleCat.restrictScalars f).map (eqToHom (orderedSimplicialChainComplex_X S n).symm)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [Functor.mapHomologicalComplex_obj_d, orderedSimplicialChainComplex_d,
      orderedSimplicialChainComplex_d]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    congr 1
    simp only [← Category.assoc]
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.restrictScalars.map_apply,
      ModuleCat.hom_ofHom]
    rw [ModuleCat.hom_semilinearMapAddEquiv_apply, ModuleCat.hom_semilinearMapAddEquiv_apply]
    simp only [Finsupp.mapRange.linearMap_apply, RingHom.coe_toSemilinearMap]
    -- The two sides are equal as elements of the restriction of scalars, whose carrier is that of
    -- the chains with coefficients in `S`.
    exact OrderedSimplicialChain.boundary_mapRange f j c

/-- In degree `n`, through the identifications `orderedSimplicialChainComplex_X` of the objects
with the modules of ordered chains, the change of coefficients along `f` is the `f`-semilinear
map `Finsupp.mapRange.linearMap f.toSemilinearMap`, which applies `f` to each coefficient. -/
theorem orderedSimplicialChainComplexCoeffMap_f (f : R →+* S) (n : ℕ) :
    (orderedSimplicialChainComplexCoeffMap K f).f n =
      eqToHom (orderedSimplicialChainComplex_X R n) ≫
        ModuleCat.semilinearMapAddEquiv f _ (ModuleCat.of S (OrderedSimplicialChain K S n))
          (Finsupp.mapRange.linearMap f.toSemilinearMap) ≫
        (ModuleCat.restrictScalars f).map (eqToHom (orderedSimplicialChainComplex_X S n).symm) :=
  (rfl)

/-- Through the identifications `orderedSimplicialChainComplex_X` of the objects with the modules
of ordered chains, the change of coefficients along `f` in degree `n` is the morphism given by the
`f`-semilinear map `Finsupp.mapRange.linearMap f.toSemilinearMap`. -/
@[reassoc (attr := simp)]
theorem eqToHom_comp_orderedSimplicialChainComplexCoeffMap_f_comp (f : R →+* S) (n : ℕ) :
    eqToHom (orderedSimplicialChainComplex_X R n).symm ≫
        (orderedSimplicialChainComplexCoeffMap K f).f n ≫
          (ModuleCat.restrictScalars f).map (eqToHom (orderedSimplicialChainComplex_X S n)) =
      ModuleCat.semilinearMapAddEquiv f _ (ModuleCat.of S (OrderedSimplicialChain K S n))
        (Finsupp.mapRange.linearMap f.toSemilinearMap) := by
  rw [orderedSimplicialChainComplexCoeffMap_f, Category.assoc, Category.assoc,
    ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
    Category.comp_id, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Read on ordered chains, the change of coefficients along `f` in degree `n` sends a chain `c`
to `Finsupp.mapRange f f.map_zero c`, which applies `f` to each coefficient. -/
-- Stated at the type of the right side, the chains with coefficients in `S`: the left side lies in
-- their restriction of scalars along `f`, which is that type only up to unfolding, and `simp`
-- needs the two types to agree reducibly to close the goal.
@[simp]
theorem orderedSimplicialChainComplexCoeffMap_f_apply (f : R →+* S) (n : ℕ)
    (c : OrderedSimplicialChain K R n) :
    Eq (α := OrderedSimplicialChain K S n)
      (dsimp% ((ModuleCat.restrictScalars f).map
          (eqToHom (orderedSimplicialChainComplex_X S n))).hom
        (((orderedSimplicialChainComplexCoeffMap K f).f n).hom
          ((eqToHom (orderedSimplicialChainComplex_X R n).symm).hom c)))
      (Finsupp.mapRange f f.map_zero c) := by
  have hc := congrArg (fun g ↦ g.hom c)
    (eqToHom_comp_orderedSimplicialChainComplexCoeffMap_f_comp (K := K) f n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [ModuleCat.hom_semilinearMapAddEquiv_apply] at hc
  simp only [Finsupp.mapRange.linearMap_apply, RingHom.coe_toSemilinearMap] at hc
  -- `hc` is the claim, read in the restriction of scalars, whose carrier and elements are those of
  -- the chains with coefficients in `S`.
  exact hc

-- `simp` uses the lemma above.
example (f : R →+* S) (n : ℕ) (c : OrderedSimplicialChain K R n) :
    (eqToHom (orderedSimplicialChainComplex_X S n)).hom
        (((orderedSimplicialChainComplexCoeffMap K f).f n).hom
          ((eqToHom (orderedSimplicialChainComplex_X R n).symm).hom c)) =
      Finsupp.mapRange f f.map_zero c := by
  simp

/-- The change of coefficients along the identity of `S` is the identity chain map, once the
restriction of scalars along `RingHom.id S` is identified with the identity functor by
`ModuleCat.restrictScalarsId`. -/
theorem orderedSimplicialChainComplexCoeffMap_id :
    orderedSimplicialChainComplexCoeffMap K (RingHom.id S) ≫
        (NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsId S) _).hom.app _ ≫
          (Functor.mapHomologicalComplexIdIso _ _).hom.app _ =
      𝟙 _ := by
  ext n : 1
  rw [← cancel_epi (eqToHom (orderedSimplicialChainComplex_X S n).symm)]
  simp only [Functor.id_obj, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_obj_X,
    orderedSimplicialChainComplexCoeffMap_f, NatIso.mapHomologicalComplex_hom_app_f,
    ModuleCat.restrictScalarsId'_hom_app, Functor.mapHomologicalComplexIdIso_hom_app_f,
    Category.comp_id, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    HomologicalComplex.id_f]
  rw [← cancel_mono (eqToHom (orderedSimplicialChainComplex_X S n))]
  simp only [Category.assoc, orderedSimplicialChainComplex_X, eqToHom_iso_hom_naturality,
    eqToHom_trans, eqToHom_refl]
  rw [eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_semilinearMapAddEquiv_apply,
    ModuleCat.restrictScalarsId'App_hom_apply, ModuleCat.hom_id, LinearMap.id_apply]
  exact Finsupp.mapRange_id c

/-- The change of coefficients along a composite `g.comp f` is the change of coefficients along
`f` followed by the restriction of scalars along `f` of the change of coefficients along `g`, once
the restriction of scalars along `g.comp f` is identified with the composite of those along `g`
and `f` by `ModuleCat.restrictScalarsComp`. -/
@[reassoc]
theorem orderedSimplicialChainComplexCoeffMap_comp {T : Type (max u v)} [Ring T] (f : R →+* S)
    (g : S →+* T) :
    orderedSimplicialChainComplexCoeffMap K (g.comp f) ≫
        (Functor.mapHomologicalComplexCompIso (ModuleCat.restrictScalarsComp f g).symm _).inv.app
          _ =
      orderedSimplicialChainComplexCoeffMap K f ≫
        ((ModuleCat.restrictScalars f).mapHomologicalComplex _).map
          (orderedSimplicialChainComplexCoeffMap K g) := by
  ext n : 1
  rw [← cancel_epi (eqToHom (orderedSimplicialChainComplex_X R n).symm)]
  simp only [Functor.comp_obj, Functor.mapHomologicalComplex_obj_X, HomologicalComplex.comp_f,
    orderedSimplicialChainComplexCoeffMap_f, Functor.mapHomologicalComplexCompIso_inv_app_f,
    Iso.symm_inv, ModuleCat.restrictScalarsComp'_hom_app, Category.assoc,
    ModuleCat.restrictScalarsComp'App_hom_naturality, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Functor.mapHomologicalComplex_map_f, Functor.map_comp,
    eqToHom_map_comp_assoc, CategoryTheory.Functor.map_id]
  rw [← Category.assoc, ← Category.assoc, cancel_mono]
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.restrictScalars.map_apply, ModuleCat.hom_semilinearMapAddEquiv_apply,
    ModuleCat.hom_semilinearMapAddEquiv_apply, ModuleCat.hom_semilinearMapAddEquiv_apply,
    ModuleCat.restrictScalarsComp'App_hom_apply]
  -- The two sides are equal as elements of the restrictions of scalars, whose carrier is that of
  -- the chains with coefficients in `T`.
  exact Finsupp.mapRange_comp g g.map_zero f f.map_zero (by simp) c

/-- The change of coefficients along `f` commutes with the chain maps of a simplicial map
`φ : K → L`: the chain map of `φ` with coefficients in `R` followed by the change of coefficients
on `L` is the change of coefficients on `K` followed by the restriction of scalars along `f` of
the chain map of `φ` with coefficients in `S`. -/
@[reassoc]
theorem orderedSimplicialChainComplexMap_comp_orderedSimplicialChainComplexCoeffMap {κ : Type u}
    [LinearOrder κ] {L : _root_.AbstractSimplicialComplex κ}
    (φ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (f : R →+* S) :
    orderedSimplicialChainComplexMap R φ ≫ orderedSimplicialChainComplexCoeffMap L f =
      orderedSimplicialChainComplexCoeffMap K f ≫
        ((ModuleCat.restrictScalars f).mapHomologicalComplex _).map
          (orderedSimplicialChainComplexMap S φ) := by
  ext n : 1
  rw [← cancel_epi (eqToHom (orderedSimplicialChainComplex_X R n).symm),
    ← cancel_mono
      ((ModuleCat.restrictScalars f).map (eqToHom (orderedSimplicialChainComplex_X S n)))]
  simp only [Functor.mapHomologicalComplex_obj_X, HomologicalComplex.comp_f,
    orderedSimplicialChainComplexMap_f, orderedSimplicialChainComplexCoeffMap_f, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_map_comp,
    CategoryTheory.Functor.map_id, Category.comp_id, Functor.mapHomologicalComplex_map_f,
    Functor.map_comp, eqToHom_map_comp_assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, ModuleCat.restrictScalars.map_apply]
  rw [ModuleCat.hom_semilinearMapAddEquiv_apply, ModuleCat.hom_semilinearMapAddEquiv_apply]
  -- The two sides are equal as elements of the restriction of scalars, whose carrier is that of
  -- the chains on `L` with coefficients in `S`.
  exact (OrderedSimplicialChain.map_mapRange φ f n c).symm

end TauCeti

namespace PreAbstractSimplicialComplex

open TauCeti TauCeti.OrderedSimplicialChain

variable {ι : Type u} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
  {R : Type v} {S : Type w} [Ring R] [Ring S]

/-- For an injective ring homomorphism `f`, a chain is a relative top cycle exactly when its image
under `f` coefficientwise is. -/
theorem mapRange_mem_relativeTopCycles_iff {f : R →+* S} (hf : Function.Injective f) {k : ℕ}
    {c : OrderedSimplicialChain (addSingletons ι K) R k} :
    Finsupp.mapRange f f.map_zero c ∈ K.relativeTopCycles S k ↔ c ∈ K.relativeTopCycles R k := by
  cases k with
  | zero => simp only [relativeTopCycles_zero, mapRange_mem_supportedOn_iff hf]
  | succ n =>
    rw [relativeTopCycles_succ_eq_comap, relativeTopCycles_succ_eq_comap, Submodule.mem_comap,
      Submodule.mem_comap, boundary_mapRange, mapRange_mem_supportedOn_iff hf]

variable (K) in
/-- A ring isomorphism `e : R ≃+* S` identifies the relative top cycles of `K` with coefficients in
`R` with those with coefficients in `S`, by applying `e` to each coefficient. -/
def relativeTopCyclesAddEquiv (e : R ≃+* S) (k : ℕ) :
    K.relativeTopCycles R k ≃+ K.relativeTopCycles S k where
  toFun z := ⟨Finsupp.mapRange e e.map_zero z,
    (mapRange_mem_relativeTopCycles_iff (f := (e : R →+* S)) e.injective).mpr z.property⟩
  invFun z := ⟨Finsupp.mapRange e.symm e.symm.map_zero z,
    (mapRange_mem_relativeTopCycles_iff (f := (e.symm : S →+* R)) e.symm.injective).mpr
      z.property⟩
  left_inv z := Subtype.ext (Finsupp.ext fun _ ↦ by simp)
  right_inv z := Subtype.ext (Finsupp.ext fun _ ↦ by simp)
  map_add' _ _ := Subtype.ext (Finsupp.mapRange_add (hf := e.map_zero) (map_add e) _ _)

/-- The image of a relative top cycle under `relativeTopCyclesAddEquiv K e k` is obtained by
applying `e` to its coefficients. -/
@[simp]
theorem coe_relativeTopCyclesAddEquiv_apply (e : R ≃+* S) {k : ℕ} (z : K.relativeTopCycles R k) :
    (K.relativeTopCyclesAddEquiv e k z : OrderedSimplicialChain (addSingletons ι K) S k) =
      Finsupp.mapRange e e.map_zero z :=
  (rfl)

/-- The inverse of `relativeTopCyclesAddEquiv K e k` is `relativeTopCyclesAddEquiv K e.symm k`. -/
@[simp]
theorem relativeTopCyclesAddEquiv_symm (e : R ≃+* S) (k : ℕ) :
    (K.relativeTopCyclesAddEquiv e k).symm = K.relativeTopCyclesAddEquiv e.symm k :=
  (rfl)

end PreAbstractSimplicialComplex

end
