/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalMap
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# The boundary colimit of a flow module, and cofibrant flow modules

For a flow module `W` in a monoidal category `C`, a predicate `empty` on the objects of `C` and a
triple `t`, the boundary colimit of `W` at `t` is the colimit of the objects `W.totalObj s` over
the strata `s` of `W` at `t` other than the top stratum, along the maps `FlowModule.stratumMap`
between them [Pardon2016, §7.4]. The total maps
`FlowModule.totalMap W s : W.totalObj s ⟶ W.obj t` are compatible with these maps, so they induce
the boundary inclusion from the boundary colimit to `W.obj t`.

For flow modules of cochain complexes of modules over a commutative ring, with `IsZero` as the
predicate `empty`, a flow module is cofibrant [Pardon2016, §7.4] when every object is projective
in each degree, and in each degree every boundary inclusion is a monomorphism, that is an
injective linear map, with projective cokernel.

## Main definitions and results

* `FlowModule.boundaryStrata W empty t`: the strata of `W` at `t` other than the top stratum.
* `FlowModule.boundaryDiagram W empty t`: the functor `s ↦ W.totalObj s` on the boundary strata,
  the restriction of `FlowModule.totalObjFunctor W t`.
* `FlowModule.boundaryColimit W empty t`: its colimit, with the extensionality lemma
  `FlowModule.boundaryColimit.hom_ext` for maps out of it.
* `FlowModule.boundaryInclusion W empty t : W.boundaryColimit empty t ⟶ W.obj t`, induced by the
  total maps; `FlowModule.ι_boundaryInclusion` says that it restricts to `FlowModule.totalMap`
  on every boundary stratum.
* `FlowModule.IsCofibrant W`: the cofibrant flow modules of cochain complexes of modules, and
  `FlowModule.isCofibrant_of_isZero`: a flow module whose objects are all zero is cofibrant.

## Implementation notes

The boundary colimit is taken under a `HasColimit` hypothesis on its diagram, which is indexed
by a type in the universe of the generators. Mathlib's monoidal structure on cochain complexes of
modules (`HomologicalComplex.monoidalCategory`) asks for modules in the universe of the ring, so
these colimits exist whenever that universe contains the one of the generators; the example at
the end of the file takes both the same. `FlowModule.IsCofibrant` takes the hypothesis for every
triple.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Limits

universe w v u

namespace SymplecticGeometry

namespace FlowModule

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] (W : FlowModule P C) (empty : C → Prop) (t : Triple P)

/-! ### The boundary colimit -/

/-- The boundary strata of a flow module `W` at a triple `t`: the strata of `W` at `t`, those
whose factors lie in the support of `W`, other than the top stratum of `t`. -/
def boundaryStrata : Set (Stratum t) :=
  {s | s ∈ W.strata empty t ∧ s ≠ Stratum.top t}

variable {W empty t} in
/-- A stratum is a boundary stratum of `W` when it is a stratum of `W` other than the top one. -/
lemma mem_boundaryStrata_iff {s : Stratum t} :
    s ∈ W.boundaryStrata empty t ↔ s ∈ W.strata empty t ∧ s ≠ Stratum.top t := Iff.rfl

/-- The objects of a flow module `W` along its boundary strata at `t`: the restriction of
`FlowModule.totalObjFunctor W t` to the poset `FlowModule.boundaryStrata W empty t`. -/
@[expose, simps!]
noncomputable def boundaryDiagram : W.boundaryStrata empty t ⥤ C :=
  (Subtype.val_monotone _).functor ⋙ W.totalObjFunctor t

/-- The boundary colimit of a flow module `W` at a triple `t` [Pardon2016, §7.4]: the colimit of
the objects `W.totalObj s` over the strata `s` of `W` at `t` other than the top stratum. -/
noncomputable abbrev boundaryColimit [HasColimit (W.boundaryDiagram empty t)] : C :=
  colimit (W.boundaryDiagram empty t)

variable {W empty t} in
/-- Two maps out of the boundary colimit are equal when they agree on every boundary stratum. -/
@[ext]
theorem boundaryColimit.hom_ext [HasColimit (W.boundaryDiagram empty t)] {X : C}
    {f g : W.boundaryColimit empty t ⟶ X}
    (h : ∀ s, colimit.ι (W.boundaryDiagram empty t) s ≫ f =
      colimit.ι (W.boundaryDiagram empty t) s ≫ g) : f = g :=
  colimit.hom_ext h

/-- The boundary inclusion of a flow module `W` at a triple `t`: the map from the boundary colimit
to `W.obj t` that restricts to the total map `FlowModule.totalMap W s` on every boundary stratum
`s`. -/
noncomputable def boundaryInclusion [HasColimit (W.boundaryDiagram empty t)] :
    W.boundaryColimit empty t ⟶ W.obj t :=
  colimit.desc _
    { pt := W.obj t
      ι :=
        { app s := W.totalMap s.val
          naturality _ _ f := by
            simp only [boundaryDiagram_map, Functor.const_obj_map]
            exact (W.stratumMap_comp_totalMap (leOfHom f)).trans (Category.comp_id _).symm } }

/-- The boundary inclusion restricts to the total map on every boundary stratum. -/
@[reassoc (attr := simp)]
theorem ι_boundaryInclusion [HasColimit (W.boundaryDiagram empty t)]
    (s : W.boundaryStrata empty t) :
    colimit.ι (W.boundaryDiagram empty t) s ≫ W.boundaryInclusion empty t = W.totalMap s.val :=
  colimit.ι_desc _ _

/-! ### Cofibrant flow modules -/

section Cofibrant

open ZeroObject

variable {R : Type w} [CommRing R] (W : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ))

/-- A flow module of cochain complexes of modules is cofibrant [Pardon2016, §7.4] when, in each
degree, every object `W.obj t` is projective, and the boundary inclusion at every triple `t` is a
monomorphism (an injective linear map) with projective cokernel. The boundary colimits are taken
over the strata of `W` for the support with respect to `IsZero`. -/
structure IsCofibrant [∀ t : Triple P, HasColimit (W.boundaryDiagram IsZero t)] : Prop where
  /-- Every object is projective in each degree. -/
  projective_obj (t : Triple P) (n : ℤ) : Projective ((W.obj t).X n)
  /-- Every boundary inclusion is a monomorphism in each degree. -/
  mono_boundaryInclusion (t : Triple P) (n : ℤ) : Mono ((W.boundaryInclusion IsZero t).f n)
  /-- Every boundary inclusion has projective cokernel in each degree. -/
  projective_cokernel (t : Triple P) (n : ℤ) :
    Projective (cokernel ((W.boundaryInclusion IsZero t).f n))

variable {W}

/-- A flow module whose objects are all zero has no boundary strata: its support for `IsZero`
is empty, and every stratum has a factor. -/
private lemma boundaryStrata_eq_empty_of_isZero (h : ∀ t, IsZero (W.obj t)) (t : Triple P) :
    W.boundaryStrata IsZero t = ∅ := by
  have hsupp : W.support IsZero = ∅ :=
    Set.subset_empty_iff.1 <| W.support_subset IsZero (fun t ht ↦ (ht (h t)).elim)
      (fun _ h₁ _ ↦ h₁) (fun _ h' ↦ h')
  refine Set.eq_empty_of_forall_notMem fun s hs ↦ ?_
  have := mem_strata_iff.1 hs.1 (s.factor ⟨0, s.one_le_m⟩) (s.mem_factors.2 ⟨_, rfl⟩)
  simp [hsupp] at this

/-- A flow module of cochain complexes of modules whose objects are all zero is cofibrant. -/
theorem isCofibrant_of_isZero [∀ t : Triple P, HasColimit (W.boundaryDiagram IsZero t)]
    (h : ∀ t, IsZero (W.obj t)) : W.IsCofibrant := by
  have hX (t : Triple P) (n : ℤ) : IsZero ((W.obj t).X n) :=
    (HomologicalComplex.eval _ _ n).map_isZero (h t)
  have hB (t : Triple P) (n : ℤ) : IsZero ((W.boundaryColimit IsZero t).X n) := by
    refine (HomologicalComplex.eval _ _ n).map_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
    refine boundaryColimit.hom_ext fun s ↦ ?_
    exact absurd s.property (by simp [boundaryStrata_eq_empty_of_isZero h])
  exact
    { projective_obj t n := (hX t n).projective
      mono_boundaryInclusion t n := ⟨fun _ _ _ ↦ (hB t n).eq_of_tgt _ _⟩
      projective_cokernel t n := ((hX t n).of_epi (cokernel.π _)).projective }

/-- The flow module of complexes of modules whose objects are all zero is cofibrant. -/
example {R : Type v} [CommRing R] :
    IsCofibrant (P := P) (R := R)
      { obj _ := 0
        prod _ := 0
        face _ := 0
        prod_assoc _ _ _ _ := by simp
        face_face _ _ _ _ _ := by simp
        prod_face_left _ _ _ _ := by simp
        prod_face_right _ _ _ _ := by simp } :=
  isCofibrant_of_isZero (P := P) fun _ ↦ isZero_zero _

end Cofibrant

end FlowModule

end SymplecticGeometry

end
