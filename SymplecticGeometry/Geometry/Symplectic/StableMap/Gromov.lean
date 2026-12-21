/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Unfoldable
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The compactness and gluing hypotheses on the moduli space of stable maps

For a family `Jfam` of almost complex structures on `M` over a topological space `P`, Gromov
compactness says that the moduli space `SymplecticGeometry.StableMap.moduli Jfam g n β` of stable
maps of genus `g` with `n` marks in the class `β`, with the Gromov topology, is compact, and the
uniqueness of Gromov limits says that it is Hausdorff ([Pardon2016], Definition 9.1.3, where both
are quoted from the literature). The library does not prove these facts; this file states them
as the `Prop`-valued structure `SymplecticGeometry.StableMap.CompactnessHypothesis`, which the
theorems on the implicit atlas of stable maps take as a hypothesis.

From such a hypothesis `hc`, the moduli space is a compact space and a Hausdorff space
(`hc.compactSpace`, `hc.t2Space`). When `P` and `M` are Hausdorff, so is the thickened space of
every finite set of thickening data
(`SymplecticGeometry.StableMap.CompactnessHypothesis.t2Space_thickened`): the thickened space of
no data is homeomorphic to the moduli space
(`SymplecticGeometry.StableMap.thickenedEmptyHomeomorph`), and the others are Hausdorff by the
choice of their topology, whether or not the hypothesis holds
(`SymplecticGeometry.StableMap.t2Space_thickened`). These are the forms in which Tau Ceti's
implicit atlases (`TauCeti.ImplicitAtlas`) ask for compactness of the base and for Hausdorff
thickenings, as in the proof of [Pardon2016], Theorem 9.2.10.

The gluing analysis of [Pardon2016], Proposition 9.2.6 (proved in his Appendix B), is not proved
by the library either. This file states its first two parts as the `Prop`-valued structure
`SymplecticGeometry.StableMap.GluingHypothesis 𝒰 Jfam bdP d β`, for the finite sets of the index
type `SymplecticGeometry.StableMap.UnfoldableDatum I M 𝒰` of a family `𝒰` of charts: the regular
loci `SymplecticGeometry.StableMap.regLocus` of their thickened spaces are open, and the extra
Kuranishi maps are local product projections over them, of dimension `d` plus the dimensions of
the obstruction spaces, with a closed half-space as model at the parameters in a set `bdP`. The
fields are those of Tau Ceti's `TauCeti.ImplicitAtlas` for these data, with the case split on the
parameter in place of the disjunction of `TauCeti.ImplicitAtlasWithBoundary`; the two forms that
Tau Ceti's atlases ask for are
`SymplecticGeometry.StableMap.GluingHypothesis.exists_openPartialHomeomorph_of_empty` and
`SymplecticGeometry.StableMap.GluingHypothesis.exists_openPartialHomeomorph_or`. The orientation
part of the proposition is not part of this hypothesis.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.1.3, Proposition 9.2.6, Theorem 9.2.10
  and Appendix B.
-/

public section

open scoped Manifold ContDiff
open TauCeti TauCeti.ImplicitAtlas

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} [TopologicalSpace P]

variable (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ) (β : secondHomology M) in
/-- **The compactness hypothesis**: the moduli space of stable maps of genus `g` with `n` marks in
the class `β`, for the family `Jfam` of almost complex structures over `P`, with the Gromov
topology, is compact and Hausdorff. These are Gromov's compactness theorem and the uniqueness of
Gromov limits, which [Pardon2016], Definition 9.1.3, quotes from the literature and the library
does not prove. -/
structure CompactnessHypothesis : Prop where
  /-- The moduli space of stable maps is compact. -/
  compactSpace : CompactSpace (moduli Jfam g n β)
  /-- The moduli space of stable maps is Hausdorff. -/
  t2Space : T2Space (moduli Jfam g n β)

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}

/-- The compactness hypothesis holds exactly when the moduli space is compact and Hausdorff. -/
theorem compactnessHypothesis_iff :
    CompactnessHypothesis Jfam g n β ↔
      CompactSpace (moduli Jfam g n β) ∧ T2Space (moduli Jfam g n β) :=
  ⟨fun hc ↦ ⟨hc.compactSpace, hc.t2Space⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace CompactnessHypothesis

/-- Under the compactness hypothesis, the thickened space of every finite set of thickening data
is Hausdorff, when the space of parameters and the manifold are. -/
theorem t2Space_thickened [T2Space P] [T2Space M] (hc : CompactnessHypothesis Jfam g n β)
    (A : Finset (Datum I M g n)) : T2Space (thickened Jfam g n β A) := by
  rcases eq_or_ne A ∅ with rfl | hA
  · have := hc.t2Space
    exact (thickenedEmptyHomeomorph Jfam g n β).isEmbedding.t2Space
  · exact StableMap.t2Space_thickened hA

end CompactnessHypothesis

/-! ### The gluing hypothesis -/

/-- The Kuranishi maps of the atlas: Tau Ceti's relabelling of the lifted Kuranishi maps along the
embedding of the index type in the data. -/
local notation "𝒦[" Jfam ", " β "]" =>
  relabelKuranishi (T := fun A ↦ thickened Jfam _ _ β A)
    (E := fun α : Datum _ _ _ _ ↦ ULift (Datum.E α)) (Function.Embedding.subtype _)
    (liftKuranishi Jfam β)

/-- The zero sets of the Kuranishi maps of the atlas. -/
local notation "𝒵[" Jfam ", " β "]" =>
  kuranishiZeroSet (T := fun S ↦ thickened Jfam _ _ β (Finset.map (Function.Embedding.subtype _) S))
    (E := fun α ↦ ULift (Datum.E (Function.Embedding.subtype _ α))) 𝒦[Jfam, β]

/-- The embedding of the index type in the thickening data. -/
local notation "ι" => Function.Embedding.subtype _

variable [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless]

variable (𝒰 : ∀ r, Set (CurveChart g n r)) (Jfam : P → SmoothAlmostComplexStructure I M)
  (bdP : Set P) (d : ℤ) (β : secondHomology M) [DecidableEq (UnfoldableDatum I M 𝒰)] in
/-- **The gluing hypothesis** for a family `𝒰` of charts, a set `bdP` of boundary parameters and
the dimension `d`, on the finite sets of data of the index type `UnfoldableDatum I M 𝒰`: the
regular loci of their thickened spaces are open, and for `S ⊆ T`, near each point `x` of the zero
set of the Kuranishi maps of `T \ S` whose footprint is regular, these Kuranishi maps are the
second projection of a chart of the thickened space of `T`. The chart takes values in a product
`ℝ ^ N × ∏ α ∈ T \ S, E α` with `N = d + ∑ α ∈ S, dim E α` when the parameter of `x` is not in
`bdP`, and then misses the points with parameter in `bdP`; when it is in `bdP`, the chart takes
values in a closed half-space of dimension `N + 1 = d + ∑ α ∈ S, dim E α`, and the points with
parameter in `bdP` are those on the boundary hyperplane.

This is [Pardon2016], Proposition 9.2.6, without its part on orientations, for the thickened
spaces of the library, which the library does not prove (`ERRATA.md`, *The gluing proposition for
stable maps is a hypothesis*). It is meant for `bdP = ∅` and `d` the virtual dimension over a
point, and for `bdP = {0, 1}` and `d` one more than the virtual dimension over `unitInterval`. -/
structure GluingHypothesis : Prop where
  /-- The regular loci of the thickened spaces are open. -/
  isOpen_regLocus : ∀ S : Finset (UnfoldableDatum I M 𝒰), IsOpen (regLocus Jfam β (S.map ι))
  /-- Away from the boundary parameters, the Kuranishi maps of `T \ S` are locally the projection
  `ℝ ^ N × ∏ α ∈ T \ S, E α → ∏ α ∈ T \ S, E α` over the regular locus of `S`. -/
  exists_openPartialHomeomorph : ∀ ⦃S T : Finset (UnfoldableDatum I M 𝒰)⦄ (h : S ⊆ T)
    (x : 𝒵[Jfam, β] S T), unfoldableFootprintMap h x ∈ regLocus Jfam β (S.map ι) →
      thickened.param (T.map ι) x.val ∉ bdP → ∃ N : ℕ,
        (N : ℤ) = d + ∑ α ∈ S, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ) ∧
        ∃ e : OpenPartialHomeomorph (thickened Jfam g n β (T.map ι))
            (EuclideanSpace ℝ (Fin N) × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
          x.val ∈ e.source ∧ (∀ y ∈ e.source, thickened.param (T.map ι) y ∉ bdP) ∧
            ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y
  /-- At the boundary parameters, the Kuranishi maps of `T \ S` are locally the projection
  `H ^ (N + 1) × ∏ α ∈ T \ S, E α → ∏ α ∈ T \ S, E α` from a closed half-space over the regular
  locus of `S`, with the boundary parameters on the boundary hyperplane. -/
  exists_openPartialHomeomorph_halfSpace : ∀ ⦃S T : Finset (UnfoldableDatum I M 𝒰)⦄ (h : S ⊆ T)
    (x : 𝒵[Jfam, β] S T), unfoldableFootprintMap h x ∈ regLocus Jfam β (S.map ι) →
      thickened.param (T.map ι) x.val ∈ bdP → ∃ N : ℕ,
        (N + 1 : ℤ) = d + ∑ α ∈ S, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ) ∧
        ∃ e : OpenPartialHomeomorph (thickened Jfam g n β (T.map ι))
            (EuclideanHalfSpace (N + 1) × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
          x.val ∈ e.source ∧
            (∀ y ∈ e.source, thickened.param (T.map ι) y ∈ bdP ↔ (e y).1.val 0 = 0) ∧
            ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y

namespace GluingHypothesis

variable {𝒰 : ∀ r, Set (CurveChart g n r)} [DecidableEq (UnfoldableDatum I M 𝒰)] {bdP : Set P}
  {d : ℤ} {S T : Finset (UnfoldableDatum I M 𝒰)}

/-- **The product charts without boundary.** Under the gluing hypothesis with no boundary
parameters, the Kuranishi maps of `T \ S` are locally a product projection over the regular locus
of `S`. This is the form of the field `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph`. -/
theorem exists_openPartialHomeomorph_of_empty (hg : GluingHypothesis 𝒰 Jfam ∅ d β) (h : S ⊆ T)
    (x : 𝒵[Jfam, β] S T) (hx : unfoldableFootprintMap h x ∈ regLocus Jfam β (S.map ι)) :
    ∃ N : ℕ, (N : ℤ) = d + ∑ α ∈ S, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickened Jfam g n β (T.map ι))
          (EuclideanSpace ℝ (Fin N) × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
        x.val ∈ e.source ∧ ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y := by
  obtain ⟨N, hN, e, hxe, -, he⟩ := hg.exists_openPartialHomeomorph h x hx (Set.notMem_empty _)
  exact ⟨N, hN, e, hxe, he⟩

/-- **The product charts with boundary.** Under the gluing hypothesis, the Kuranishi maps of
`T \ S` are locally a product projection over the regular locus of `S`, either from a chart that
misses the points with parameter in `bdP` or from a closed half-space with these points on the
boundary hyperplane. This is the form of the field
`TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph`, with the boundary of the
thickened space of `T` the preimage of `bdP` under the parameter. -/
theorem exists_openPartialHomeomorph_or (hg : GluingHypothesis 𝒰 Jfam bdP d β) (h : S ⊆ T)
    (x : 𝒵[Jfam, β] S T) (hx : unfoldableFootprintMap h x ∈ regLocus Jfam β (S.map ι)) :
    (∃ N : ℕ, (N : ℤ) = d + ∑ α ∈ S, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickened Jfam g n β (T.map ι))
          (EuclideanSpace ℝ (Fin N) × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
        x.val ∈ e.source ∧ Disjoint e.source (thickened.param (T.map ι) ⁻¹' bdP) ∧
          ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y) ∨
    (∃ N : ℕ, (N + 1 : ℤ) = d + ∑ α ∈ S, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickened Jfam g n β (T.map ι))
          (EuclideanHalfSpace (N + 1) × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
        x.val ∈ e.source ∧
          (∀ y ∈ e.source, y ∈ thickened.param (T.map ι) ⁻¹' bdP ↔ (e y).1.val 0 = 0) ∧
          ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y) := by
  by_cases hp : thickened.param (T.map ι) x.val ∈ bdP
  · exact .inr (hg.exists_openPartialHomeomorph_halfSpace h x hx hp)
  · obtain ⟨N, hN, e, hxe, hbd, he⟩ := hg.exists_openPartialHomeomorph h x hx hp
    exact .inl ⟨N, hN, e, hxe, Set.disjoint_left.2 hbd, he⟩

end GluingHypothesis

end StableMap

end SymplecticGeometry

end
