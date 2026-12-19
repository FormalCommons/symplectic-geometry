/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.StableClasses
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Stable maps and their moduli set

Let `M` be a manifold with a family `Jfam : P → TauCeti.SmoothAlmostComplexStructure I M` of
almost complex structures over a parameter type `P`. A **stable map** of type `(g, n)` in the
class `β ∈ H₂(M; ℤ)` is a parameter `p : P` together with a `Jfam p`-holomorphic map `u` from a
connected marked nodal curve of arithmetic genus `g` with `n` ordered marks, whose automorphism
group is finite and whose class `u_*[C]` is `β`.

The curve is Tau Ceti's presentation by flag pairs, bundled as an object of
`TauCeti.NodalGluing.AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) Empty`: finitely many normalization
components `C i`, the flag pairs, and the marks, with no auxiliary marks. The conditions are
those of Tau Ceti's `TauCeti.effectiveClasses`, which this file bundles into a structure:

* finitely many components and flag pairs (here as `Fintype` and `DecidableEq` instances);
* every component is a Hausdorff, compact and connected complex manifold;
* the glued curve `TauCeti.NodalGluing.GluedCurve` is connected;
* `u` is a prestable map for `Jfam p` (`TauCeti.IsPrestableMap`): smooth and pseudoholomorphic
  on every component, with equal values at the two points of each node;
* the dual graph, with the genera `TauCeti.surfaceGenus (C i)` at its vertices, has arithmetic
  genus `g`;
* the isotropy group `TauCeti.NodalGluing.AuxiliaryAut.isotropy` of `u` is finite;
* the class `TauCeti.normalizationClass u` is `β`.

So the class of a stable map lies in `TauCeti.effectiveClasses (Jfam p) g n`
(`SymplecticGeometry.StableMap.class_mem_effectiveClasses`).

An arrow between two stable maps is an arrow of Tau Ceti's map groupoid
`(TauCeti.NodalGluing.AuxiliaryMarkedCurve.mapFunctor 𝓘(ℂ) ∞ (Fin n) Empty M).Elements` between
the underlying maps, where the two parameters agree. Such an arrow is an isomorphism `e` of the
nodal curves (a `TauCeti.NodalGluing.AuxiliaryIso`) that sends the mark labelled `i` to the mark
labelled `i` for each `i : Fin n`, and satisfies `u' ∘ e = u`; since there are no auxiliary marks,
it permutes no labels. The stable maps form the groupoid of these arrows (a
`CategoryTheory.InducedCategory` of `CategoryTheory.Discrete P` times the map groupoid), and the
**moduli set** `SymplecticGeometry.StableMap.moduli Jfam g n β` is its set of isomorphism classes,
the set $\overline{\mathcal M}^\beta_{g,n}$ of the parameter family. It comes with the parameter
`moduli.param` and the evaluation `moduli.eval` at the marks. The case of one structure is
`P = PUnit`. The topology of the moduli set is not defined here.

The structures `Jfam p` are not asked to be smooth in `p` or tamed by a symplectic form: nothing
here uses it.

The curves have components in `Type`, so the moduli set is a set of isomorphism classes of curves
in that universe; every curve of the source is isomorphic to one of them.

## Main definitions

* `SymplecticGeometry.StableMap Jfam g n β`: stable maps of type `(g, n)` in the class `β`.
* `SymplecticGeometry.StableMap.toElements`: the underlying object of the map groupoid.
* The groupoid of stable maps, with `SymplecticGeometry.StableMap.homMk`.
* `SymplecticGeometry.StableMap.moduli Jfam g n β`: the moduli set.
* `SymplecticGeometry.StableMap.moduli.param`, `SymplecticGeometry.StableMap.moduli.eval`: the
  parameter of a class and the values at its marks.

## Main results

* `SymplecticGeometry.StableMap.class_mem_effectiveClasses`: the class of a stable map is
  effective.
* `SymplecticGeometry.StableMap.isIsomorphic_iff`: two stable maps are isomorphic exactly when
  their parameters agree and their underlying maps are isomorphic in the map groupoid.
* `SymplecticGeometry.StableMap.moduli.mk_eq_mk_iff`: two stable maps have the same class in the
  moduli set exactly when they are isomorphic.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.1.1–9.1.3.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A stable map** of type `(g, n)` in the class `β`, for a family `Jfam` of almost complex
structures on `M` over `P`: a parameter `p`, a nodal curve with `n` ordered marks and no auxiliary
marks, presented by finitely many Hausdorff compact connected Riemann surfaces glued at finitely
many flag pairs into a connected curve, and a `Jfam p`-holomorphic map `u` from it, such that the
curve has arithmetic genus `g`, only finitely many automorphisms of the marked curve intertwine
`u`, and `u_*[C] = β`. -/
structure StableMap (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) where
  /-- The parameter of the stable map. -/
  p : P
  /-- The marked nodal curve. -/
  curve : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) Empty
  /-- The map, on the normalization of the curve. -/
  u : (Σ i, curve.X i) → M
  [fintypeIndex : Fintype curve.ι]
  [decidableEqIndex : DecidableEq curve.ι]
  [fintypeFlag : Fintype curve.Flag]
  [decidableEqFlag : DecidableEq curve.Flag]
  [t2Space (i : curve.ι) : T2Space (curve.X i)]
  [isManifold (i : curve.ι) : IsManifold 𝓘(ℂ) ∞ (curve.X i)]
  [compactSpace (i : curve.ι) : CompactSpace (curve.X i)]
  [connectedSpace (i : curve.ι) : ConnectedSpace (curve.X i)]
  [connectedSpace_gluedCurve : ConnectedSpace (GluedCurve curve.data)]
  /-- The map is `Jfam p`-holomorphic on every component and descends to the glued curve. -/
  isPrestableMap : IsPrestableMap (Jfam p) curve.data u
  /-- The curve has arithmetic genus `g`. -/
  genus_eq : (dualGraph (fun i ↦ surfaceGenus (curve.X i)) curve.marking).arithmeticGenus = g
  /-- Only finitely many automorphisms of the marked curve intertwine the map. -/
  finite_isotropy : Finite (AuxiliaryAut.isotropy 𝓘(ℂ) ∞ curve.marking u)
  /-- The class of the map is `β`. -/
  class_eq : normalizationClass ⟨u, isPrestableMap.continuous⟩ = β

namespace StableMap

attribute [instance] fintypeIndex decidableEqIndex fintypeFlag decidableEqFlag t2Space isManifold
  compactSpace connectedSpace connectedSpace_gluedCurve

variable {Jfam : P → SmoothAlmostComplexStructure I M} {g n : ℕ} {β : secondHomology M}

/-- **The class of a stable map is effective.** -/
theorem class_mem_effectiveClasses (x : StableMap Jfam g n β) :
    β ∈ effectiveClasses (Jfam x.p) g n := by
  simpa only [x.class_eq] using
    normalizationClass_mem_effectiveClasses x.isPrestableMap x.genus_eq x.finite_isotropy

-- Exposed so that `x.toElements.obj` is `x.curve` by definition: the arrows of the map groupoid
-- between `x.toElements` and `y.toElements` are then isomorphisms of `x.curve` and `y.curve`.
/-- The underlying map out of a marked nodal curve, as an object of Tau Ceti's map groupoid. -/
@[expose] def toElements (x : StableMap Jfam g n β) :
    (AuxiliaryMarkedCurve.mapFunctor.{0, 0, 0, 0} 𝓘(ℂ) ∞ (Fin n) Empty M).Elements :=
  Functor.elementsMk _ x.curve x.u

@[simp]
theorem toElements_obj (x : StableMap Jfam g n β) : x.toElements.obj = x.curve :=
  (rfl)

@[simp]
theorem toElements_val (x : StableMap Jfam g n β) : x.toElements.val = x.u :=
  (rfl)

/-! ### The groupoid of stable maps -/

/-- The stable maps as objects of the product of the discrete groupoid on `P` with the map
groupoid. -/
def toProd (x : StableMap Jfam g n β) :
    Discrete P × (AuxiliaryMarkedCurve.mapFunctor.{0, 0, 0, 0} 𝓘(ℂ) ∞ (Fin n) Empty M).Elements :=
  (⟨x.p⟩, x.toElements)

/-- **The groupoid of stable maps.** An arrow `x ⟶ y` is an arrow of the map groupoid from
`x.toElements` to `y.toElements`, which exists only when `x.p = y.p`. -/
instance : Groupoid.{0} (StableMap Jfam g n β) :=
  inferInstanceAs (Groupoid (InducedCategory _ (toProd (Jfam := Jfam) (g := g) (n := n) (β := β))))

variable {x y z : StableMap Jfam g n β}

/-- The underlying arrow of the map groupoid of an arrow of stable maps. -/
def homToElements (f : x ⟶ y) : x.toElements ⟶ y.toElements :=
  (InducedCategory.Hom.hom f).2

@[simp]
theorem homToElements_id (x : StableMap Jfam g n β) : homToElements (𝟙 x) = 𝟙 x.toElements :=
  (rfl)

@[simp]
theorem homToElements_comp (f : x ⟶ y) (f' : y ⟶ z) :
    homToElements (f ≫ f') = homToElements f ≫ homToElements f' :=
  (rfl)

/-- An arrow of stable maps preserves the parameter. -/
theorem p_eq_of_hom (f : x ⟶ y) : x.p = y.p :=
  Discrete.eq_of_hom (InducedCategory.Hom.hom f).1

/-- **Arrows of stable maps** from an arrow of the map groupoid between stable maps with the same
parameter. -/
def homMk (h : x.p = y.p) (f : x.toElements ⟶ y.toElements) : x ⟶ y :=
  InducedCategory.homMk ((Discrete.eqToHom h : Discrete.mk x.p ⟶ Discrete.mk y.p), f)

@[simp]
theorem homToElements_homMk (h : x.p = y.p) (f : x.toElements ⟶ y.toElements) :
    homToElements (homMk h f) = f :=
  (rfl)

/-- Two arrows of stable maps are equal when their arrows of the map groupoid are. -/
@[ext]
theorem hom_ext {f f' : x ⟶ y} (h : homToElements f = homToElements f') :
    f = f' :=
  InducedCategory.hom_ext (Prod.ext (Subsingleton.elim _ _) h)

/-- **An arrow of stable maps intertwines the maps**: `y.u (e w) = x.u w` for the underlying
isomorphism `e` of curves. -/
@[simp]
theorem u_map_hom_apply (f : x ⟶ y) (w : Σ i, x.curve.X i) :
    y.u (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
      (homToElements f).hom w) = x.u w :=
  AuxiliaryMarkedCurve.val_hom_apply (homToElements f) w

/-- An arrow of stable maps sends the mark labelled `i` to the mark labelled `i`. -/
theorem map_hom_apply_point (f : x ⟶ y) (i : Fin n) :
    DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
      (homToElements f).hom (x.curve.marking.point (.inl i)) =
      y.curve.marking.point (.inl i) :=
  AuxiliaryIso.apply_inl _ i

/-- Two stable maps are isomorphic exactly when they have the same parameter and isomorphic
underlying maps in the map groupoid. -/
theorem isIsomorphic_iff :
    IsIsomorphic x y ↔ x.p = y.p ∧ IsIsomorphic x.toElements y.toElements :=
  ⟨fun ⟨e⟩ ↦ ⟨p_eq_of_hom e.hom, ⟨(Groupoid.isoEquivHom _ _).symm (homToElements e.hom)⟩⟩,
    fun ⟨h, ⟨e⟩⟩ ↦ ⟨(Groupoid.isoEquivHom _ _).symm (homMk h e.hom)⟩⟩

/-! ### The moduli set -/

variable (Jfam g n β) in
/-- **The moduli set of stable maps** $\overline{\mathcal M}^\beta_{g,n}$ of the family `Jfam`:
the stable maps of type `(g, n)` in the class `β` up to isomorphism.

Milestone: *Thickened moduli spaces of stable maps* (`Q40JG`, `KS994@1`), the moduli space of
stable maps, as a set. -/
def moduli : Type 1 :=
  Quotient (isIsomorphicSetoid.{0} (StableMap Jfam g n β))

/-- The isomorphism class of a stable map. -/
def moduli.mk (x : StableMap Jfam g n β) : moduli Jfam g n β :=
  Quotient.mk _ x

theorem moduli.mk_surjective : Function.Surjective (moduli.mk : StableMap Jfam g n β → _) :=
  Quotient.mk_surjective

theorem moduli.mk_eq_mk_iff : moduli.mk x = moduli.mk y ↔ IsIsomorphic x y :=
  Quotient.eq (r := isIsomorphicSetoid.{0} (StableMap Jfam g n β))

/-- Isomorphic stable maps have the same class. -/
theorem moduli.mk_eq_mk_of_iso (e : x ≅ y) : moduli.mk x = moduli.mk y :=
  moduli.mk_eq_mk_iff.mpr ⟨e⟩

/-- The parameter of a class of stable maps. -/
def moduli.param : moduli Jfam g n β → P :=
  Quotient.lift StableMap.p fun _ _ ⟨e⟩ ↦ p_eq_of_hom e.hom

@[simp]
theorem moduli.param_mk (x : StableMap Jfam g n β) : (moduli.mk x).param = x.p :=
  (rfl)

/-- The values of a stable map at its marks, in the order of their labels. -/
def eval (x : StableMap Jfam g n β) : Fin n → M :=
  fun i ↦ x.u (x.curve.marking.point (.inl i))

theorem eval_apply (x : StableMap Jfam g n β) (i : Fin n) :
    x.eval i = x.u (x.curve.marking.point (.inl i)) :=
  (rfl)

/-- An arrow of stable maps preserves the values at the marks. -/
theorem eval_eq_of_hom (f : x ⟶ y) : x.eval = y.eval :=
  funext fun i ↦ by rw [eval_apply, eval_apply, ← map_hom_apply_point f i, u_map_hom_apply]

/-- The values at the marks of a class of stable maps. -/
def moduli.eval : moduli Jfam g n β → (Fin n → M) :=
  Quotient.lift StableMap.eval fun _ _ ⟨e⟩ ↦ eval_eq_of_hom e.hom

@[simp]
theorem moduli.eval_mk (x : StableMap Jfam g n β) : (moduli.mk x).eval = x.eval :=
  (rfl)

end StableMap

end SymplecticGeometry

end
