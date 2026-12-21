/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Unfoldable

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

The gluing hypothesis is monotone in the family of charts
(`SymplecticGeometry.StableMap.GluingHypothesis.mono`): when `𝒰' r ⊆ 𝒰 r` for every `r`, the
index type of `𝒰'` embeds in that of `𝒰`, and the product charts for `𝒰` give those for `𝒰'`
through the identification of the thickened space of a finite set of data of `𝒰'` with that of
its image. The proof follows the proof of the product-chart field of Tau Ceti's
`TauCeti.ImplicitAtlas.relabel`, and its identifications of thickened spaces follow the private
lemmas `kuranishi_cast`, `cast_mem_regLocus_iff` and `footprintMap_cast` of Tau Ceti's
`TauCeti/Topology/ImplicitAtlas/Subatlas.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.1.3, Proposition 9.2.6, Theorem 9.2.10
  and Appendix B.
-/

public section

open scoped Manifold ContDiff
open TauCeti TauCeti.ImplicitAtlas
open scoped SymplecticGeometry.StableMap.UnfoldableDatum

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

variable [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless]

variable (𝒰 : ∀ r, Set (CurveChart g n r)) (Jfam : P → SmoothAlmostComplexStructure I M)
  (bdP : Set P) (d : ℤ) (β : secondHomology M) [DecidableEq (UnfoldableDatum I M 𝒰)] in
/-- **The gluing hypothesis** for a family `𝒰` of charts, a set `bdP` of boundary parameters and
the dimension `d`, on the finite sets of data of the index type `UnfoldableDatum I M 𝒰`: the
regular loci of their thickened spaces are open, and for `S ⊆ T`, near each point `x` of the zero
set of the Kuranishi maps of `T \ S` whose footprint is regular, these Kuranishi maps are the
second projection of a chart of the thickened space of `T`. When the parameter of `x` is not in
`bdP`, the chart takes values in a product `ℝ ^ N × ∏ α ∈ T \ S, E α` with
`N = d + ∑ α ∈ S, dim E α`, and its source misses the points with parameter in `bdP`. When it is
in `bdP`, the chart takes values in the product of a closed half-space of dimension
`d + ∑ α ∈ S, dim E α` with `∏ α ∈ T \ S, E α`, and the points of its source with parameter in
`bdP` are those sent to the boundary hyperplane.

This is [Pardon2016], Proposition 9.2.6, without its part on orientations, for the thickened
spaces of the library, which the library does not prove (`ERRATA.md`, *The gluing proposition for
stable maps is a hypothesis*). It is meant for `bdP = ∅` and `d` the virtual dimension over a
point, and for `bdP = {0, 1}` and `d` one more than the virtual dimension over `unitInterval`. -/
structure GluingHypothesis : Prop where
  /-- The regular loci of the thickened spaces are open. -/
  isOpen_regLocus : ∀ S : Finset (UnfoldableDatum I M 𝒰),
    IsOpen (regLocus Jfam β (S.map (Function.Embedding.subtype _)))
  /-- Away from the boundary parameters, the Kuranishi maps of `T \ S` are locally the projection
  `ℝ ^ N × ∏ α ∈ T \ S, E α → ∏ α ∈ T \ S, E α` over the regular locus of `S`, from a chart whose
  source misses the points with parameter in `bdP`. -/
  exists_openPartialHomeomorph : ∀ ⦃S T : Finset (UnfoldableDatum I M 𝒰)⦄ (h : S ⊆ T)
    (x : 𝒵[Jfam, β] S T),
      unfoldableFootprintMap h x ∈ regLocus Jfam β (S.map (Function.Embedding.subtype _)) →
      thickened.param (T.map (Function.Embedding.subtype _)) x.val ∉ bdP → ∃ N : ℕ,
        (N : ℤ) = d + ∑ α ∈ S, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ) ∧
        ∃ e : OpenPartialHomeomorph (thickened Jfam g n β (T.map (Function.Embedding.subtype _)))
            (EuclideanSpace ℝ (Fin N) × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
          x.val ∈ e.source ∧
            (∀ y ∈ e.source, thickened.param (T.map (Function.Embedding.subtype _)) y ∉ bdP) ∧
            ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y
  /-- At the boundary parameters, the Kuranishi maps of `T \ S` are locally the projection
  `H ^ (N + 1) × ∏ α ∈ T \ S, E α → ∏ α ∈ T \ S, E α` from a closed half-space over the regular
  locus of `S`, with the boundary parameters on the boundary hyperplane. -/
  exists_openPartialHomeomorph_halfSpace : ∀ ⦃S T : Finset (UnfoldableDatum I M 𝒰)⦄ (h : S ⊆ T)
    (x : 𝒵[Jfam, β] S T),
      unfoldableFootprintMap h x ∈ regLocus Jfam β (S.map (Function.Embedding.subtype _)) →
      thickened.param (T.map (Function.Embedding.subtype _)) x.val ∈ bdP → ∃ N : ℕ,
        (N + 1 : ℤ) = d + ∑ α ∈ S, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ) ∧
        ∃ e : OpenPartialHomeomorph (thickened Jfam g n β (T.map (Function.Embedding.subtype _)))
            (EuclideanHalfSpace (N + 1) × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
          x.val ∈ e.source ∧
            (∀ y ∈ e.source,
              thickened.param (T.map (Function.Embedding.subtype _)) y ∈ bdP ↔ (e y).1.val 0 = 0) ∧
            ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y

namespace GluingHypothesis

variable {𝒰 : ∀ r, Set (CurveChart g n r)} [DecidableEq (UnfoldableDatum I M 𝒰)] {bdP : Set P}
  {d : ℤ} {S T : Finset (UnfoldableDatum I M 𝒰)}

/-- **The product charts without boundary.** Under the gluing hypothesis with no boundary
parameters, the Kuranishi maps of `T \ S` are locally a product projection over the regular locus
of `S`. This is the form of the field `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph`. -/
theorem exists_openPartialHomeomorph_of_empty (hg : GluingHypothesis 𝒰 Jfam ∅ d β) (h : S ⊆ T)
    (x : 𝒵[Jfam, β] S T)
    (hx : unfoldableFootprintMap h x ∈ regLocus Jfam β (S.map (Function.Embedding.subtype _))) :
    ∃ N : ℕ, (N : ℤ) = d + ∑ α ∈ S, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickened Jfam g n β (T.map (Function.Embedding.subtype _)))
          (EuclideanSpace ℝ (Fin N) × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
        x.val ∈ e.source ∧ ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y := by
  obtain ⟨N, hN, e, hxe, -, he⟩ := hg.exists_openPartialHomeomorph h x hx (Set.notMem_empty _)
  exact ⟨N, hN, e, hxe, he⟩

/-- **The product charts with boundary.** Under the gluing hypothesis, the Kuranishi maps of
`T \ S` are locally a product projection over the regular locus of `S`, either from a chart whose
source misses the points with parameter in `bdP` or from a closed half-space with these points
sent to the boundary hyperplane. This is the form of the field
`TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph`, with the boundary of the
thickened space of `T` the preimage of `bdP` under the parameter. -/
theorem exists_openPartialHomeomorph_or (hg : GluingHypothesis 𝒰 Jfam bdP d β) (h : S ⊆ T)
    (x : 𝒵[Jfam, β] S T)
    (hx : unfoldableFootprintMap h x ∈ regLocus Jfam β (S.map (Function.Embedding.subtype _))) :
    (∃ N : ℕ, (N : ℤ) = d + ∑ α ∈ S, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickened Jfam g n β (T.map (Function.Embedding.subtype _)))
          (EuclideanSpace ℝ (Fin N) × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
        x.val ∈ e.source ∧
          Disjoint e.source (thickened.param (T.map (Function.Embedding.subtype _)) ⁻¹' bdP) ∧
          ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y) ∨
    (∃ N : ℕ, (N + 1 : ℤ) = d + ∑ α ∈ S, (Module.finrank ℝ (UnfoldableDatum.E α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (thickened Jfam g n β (T.map (Function.Embedding.subtype _)))
          (EuclideanHalfSpace (N + 1) × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
        x.val ∈ e.source ∧
          (∀ y ∈ e.source, y ∈ thickened.param (T.map (Function.Embedding.subtype _)) ⁻¹' bdP ↔
            (e y).1.val 0 = 0) ∧
          ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y) := by
  by_cases hp : thickened.param (T.map (Function.Embedding.subtype _)) x.val ∈ bdP
  · exact .inr (hg.exists_openPartialHomeomorph_halfSpace h x hx hp)
  · obtain ⟨N, hN, e, hxe, hbd, he⟩ := hg.exists_openPartialHomeomorph h x hx hp
    exact .inl ⟨N, hN, e, hxe, Set.disjoint_left.2 hbd, he⟩

/-! ### Monotonicity in the family of charts -/

section Mono

variable {𝒰' : ∀ r, Set (CurveChart g n r)} [DecidableEq (UnfoldableDatum I M 𝒰')]

omit [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] in
/-- The identification of the thickened spaces of equal finite sets of data keeps the parameter. -/
private theorem param_cast {A A' : Finset (Datum I M g n)} (h : A = A')
    (c : thickened Jfam g n β A) :
    thickened.param A' (Homeomorph.cast (fun A ↦ thickened Jfam g n β A) h c) =
      thickened.param A c := by
  subst h
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

/-- The identification of the thickened spaces of equal finite sets of data keeps the regular
locus. -/
private theorem cast_mem_regLocus_iff {A A' : Finset (Datum I M g n)} (h : A = A')
    (c : thickened Jfam g n β A) :
    Homeomorph.cast (fun A ↦ thickened Jfam g n β A) h c ∈ regLocus Jfam β A' ↔
      c ∈ regLocus Jfam β A := by
  subst h
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

omit [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] in
/-- The identification of the thickened spaces of equal finite sets of data keeps the Kuranishi
maps. -/
private theorem kuranishi_cast {A A' : Finset (Datum I M g n)} (h : A = A') (a : Datum I M g n)
    (ha : a ∈ A) (ha' : a ∈ A') (c : thickened Jfam g n β A) :
    kuranishi A' ⟨a, ha'⟩ (Homeomorph.cast (fun A ↦ thickened Jfam g n β A) h c) =
      kuranishi A ⟨a, ha⟩ c := by
  subst h
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

omit [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] in
/-- The identification of the thickened spaces of equal finite sets of data keeps the zero sets
of the Kuranishi maps. -/
private theorem cast_mem_kuranishiZeroSet_iff {A A' B B' : Finset (Datum I M g n)} (hA : A = A')
    (hB : B = B') (c : thickened Jfam g n β B) :
    Homeomorph.cast (fun A ↦ thickened Jfam g n β A) hB c ∈
        kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A' B' ↔
      c ∈ kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B := by
  subst hA hB
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

omit [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] in
/-- The identifications of the thickened spaces of equal finite sets of data intertwine the
footprint maps. -/
private theorem footprintMap_cast {A A' B B' : Finset (Datum I M g n)} (hA : A = A')
    (hB : B = B') (h : A ⊆ B) (h' : A' ⊆ B')
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B)
    (hc : Homeomorph.cast (fun A ↦ thickened Jfam g n β A) hB c.val ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A' B') :
    footprintMap h' ⟨_, hc⟩ =
      Homeomorph.cast (fun A ↦ thickened Jfam g n β A) hA (footprintMap h c) := by
  subst hA hB
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

variable (h𝒰 : ∀ r, 𝒰' r ⊆ 𝒰 r)

/-- The embedding of the index type of a smaller family of charts in that of a larger one. -/
private abbrev inclusion : UnfoldableDatum I M 𝒰' ↪ UnfoldableDatum I M 𝒰 :=
  Subtype.impEmbedding _ _ fun _ hα ↦
    mem_unfoldableCharts_iff.2 ⟨h𝒰 _ (mem_unfoldableCharts_iff.1 hα).1,
      (mem_unfoldableCharts_iff.1 hα).2⟩

omit [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] [DecidableEq (UnfoldableDatum I M 𝒰)]
  [DecidableEq (UnfoldableDatum I M 𝒰')] in
/-- A finite set of data of the smaller family and its image in the larger one have the same
image in the data. -/
private theorem map_subtype_map_inclusion (S : Finset (UnfoldableDatum I M 𝒰')) :
    S.map (Function.Embedding.subtype _) =
      (S.map (inclusion h𝒰)).map (Function.Embedding.subtype _) := by
  rw [Finset.map_map]
  -- Both embeddings send a datum of `𝒰'` to its underlying datum.
  rfl

omit [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] in
/-- A product chart of the thickened space of the image of `T` in the larger family, whose second
coordinate is the Kuranishi map of `T \ S`, gives one of the thickened space of `T` in the smaller
family, with the same first coordinate. -/
private theorem exists_openPartialHomeomorph_inclusion {S T : Finset (UnfoldableDatum I M 𝒰')}
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph
      (thickened Jfam g n β ((T.map (inclusion h𝒰)).map (Function.Embedding.subtype _)))
      (X × ((α : ↥(T.map (inclusion h𝒰) \ S.map (inclusion h𝒰))) → UnfoldableDatum.E α.val)))
    (he : ∀ y ∈ e.source,
      (e y).2 = kuranishiSdiff 𝒦[Jfam, β] (S.map (inclusion h𝒰)) (T.map (inclusion h𝒰)) y) :
    ∃ e' : OpenPartialHomeomorph (thickened Jfam g n β (T.map (Function.Embedding.subtype _)))
        (X × ((α : ↥(T \ S)) → UnfoldableDatum.E α.val)),
      e'.source = Homeomorph.cast (fun A ↦ thickened Jfam g n β A)
          (map_subtype_map_inclusion h𝒰 T) ⁻¹' e.source ∧
        (∀ y, (e' y).1 = (e (Homeomorph.cast (fun A ↦ thickened Jfam g n β A)
          (map_subtype_map_inclusion h𝒰 T) y)).1) ∧
        ∀ y ∈ e'.source, (e' y).2 = kuranishiSdiff 𝒦[Jfam, β] S T y := by
  let c := Homeomorph.cast (fun A ↦ thickened Jfam g n β A) (map_subtype_map_inclusion h𝒰 T)
  -- The data of `T \ S` correspond to those of the image of `T` minus the image of `S`.
  let σ : ↥(T \ S) ≃ ↥(T.map (inclusion h𝒰) \ S.map (inclusion h𝒰)) :=
    Equiv.ofBijective (fun α ↦ ⟨inclusion h𝒰 α.val, by
        rw [← Finset.map_sdiff]; exact Finset.mem_map_of_mem _ α.property⟩) ⟨fun α β h ↦
      Subtype.ext ((inclusion h𝒰).injective (congrArg Subtype.val h)), fun β ↦ by
        have hβ : β.val ∈ (T \ S).map (inclusion h𝒰) := by rw [Finset.map_sdiff]; exact β.property
        obtain ⟨α, hα, hαβ⟩ := Finset.mem_map.1 hβ
        exact ⟨⟨α, hα⟩, Subtype.ext hαβ⟩⟩
  -- The first coordinate of the new chart is that of `e`, and its second coordinate at `α` is
  -- that of `e` at `σ α`, by the definitions of the compositions and of `σ`.
  refine ⟨(c.toOpenPartialHomeomorph.trans e).transHomeomorph ((Homeomorph.refl _).prodCongr
      (Homeomorph.piCongrLeft
        (Y := fun α : ↥(T.map (inclusion h𝒰) \ S.map (inclusion h𝒰)) ↦ UnfoldableDatum.E α.val)
        σ).symm), ?_, fun y ↦ rfl, fun y hy ↦ funext fun α ↦ ?_⟩
  · simp [OpenPartialHomeomorph.transHomeomorph_source, c]
  · have hy' : c y ∈ e.source := by
      simpa [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source]
        using hy
    refine (rfl : _ = (e (c y)).2 (σ α)).trans ((congrFun (he (c y) hy') (σ α)).trans ?_)
    refine (kuranishiSdiff_apply _ _ _ _ _).trans <| (relabelKuranishi_apply _ _ _ _ _).trans <|
      (liftKuranishi_apply _ _ _).trans <| (congrArg ULift.up
        (kuranishi_cast (map_subtype_map_inclusion h𝒰 T) α.val.val
          (Finset.mem_map_of_mem _ (Finset.mem_sdiff.1 α.property).1) _ y)).trans ?_
    have hα : α.val.val ∈ T.map (Function.Embedding.subtype _) :=
      Finset.mem_map_of_mem _ (Finset.mem_sdiff.1 α.property).1
    have h1 : kuranishiSdiff (E := fun α ↦ ULift (Datum.E (Function.Embedding.subtype _ α)))
        𝒦[Jfam, β] S T y α =
        ULift.up (kuranishi _ ⟨α.val.val, hα⟩ y) := by
      rw [kuranishiSdiff_apply, relabelKuranishi_apply, liftKuranishi_apply]
      simp only [Function.Embedding.coe_subtype]
    exact h1.symm

omit [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] [DecidableEq (UnfoldableDatum I M 𝒰)]
  [DecidableEq (UnfoldableDatum I M 𝒰')] in
/-- A point of the zero set of the Kuranishi maps of `T \ S` in the smaller family lies, in the
thickened space of the image of `T`, in that of the image of `T` minus the image of `S`. -/
private theorem cast_mem_kuranishiZeroSet_inclusion {S T : Finset (UnfoldableDatum I M 𝒰')}
    (x : 𝒵[Jfam, β] S T) :
    Homeomorph.cast (fun A ↦ thickened Jfam g n β A) (map_subtype_map_inclusion h𝒰 T) x.val ∈
      𝒵[Jfam, β] (S.map (inclusion h𝒰)) (T.map (inclusion h𝒰)) := by
  rw [kuranishiZeroSet_relabelKuranishi_liftKuranishi, cast_mem_kuranishiZeroSet_iff
    (map_subtype_map_inclusion h𝒰 S), ← kuranishiZeroSet_relabelKuranishi_liftKuranishi]
  exact x.property

omit [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] [DecidableEq (UnfoldableDatum I M 𝒰)]
  [DecidableEq (UnfoldableDatum I M 𝒰')] in
/-- The footprint map of the images in the larger family is that of the smaller family, through
the identifications of the thickened spaces. -/
private theorem unfoldableFootprintMap_inclusion {S T : Finset (UnfoldableDatum I M 𝒰')}
    (h : S ⊆ T) (x : 𝒵[Jfam, β] S T) :
    unfoldableFootprintMap (Finset.map_subset_map.2 h)
        ⟨_, cast_mem_kuranishiZeroSet_inclusion h𝒰 x⟩ =
      Homeomorph.cast (fun A ↦ thickened Jfam g n β A) (map_subtype_map_inclusion h𝒰 S)
        (unfoldableFootprintMap h x) := by
  rw [unfoldableFootprintMap_apply, unfoldableFootprintMap_apply]
  exact footprintMap_cast (Jfam := Jfam) (β := β) (map_subtype_map_inclusion h𝒰 S)
    (map_subtype_map_inclusion h𝒰 T) _ _ ⟨x.val, _⟩ _

include h𝒰 in
/-- **The gluing hypothesis is monotone in the family of charts**: if it holds for a family `𝒰`,
it holds for every family `𝒰'` with `𝒰' r ⊆ 𝒰 r` for all `r`, since the index type of `𝒰'`
embeds in that of `𝒰`. -/
theorem mono (hg : GluingHypothesis 𝒰 Jfam bdP d β) : GluingHypothesis 𝒰' Jfam bdP d β where
  isOpen_regLocus S := by
    rw [map_subtype_map_inclusion h𝒰 S]
    exact hg.isOpen_regLocus _
  exists_openPartialHomeomorph S T h x hx hp := by
    have hx' := (cast_mem_regLocus_iff (map_subtype_map_inclusion h𝒰 S) _).2 hx
    rw [← unfoldableFootprintMap_inclusion h𝒰 h x] at hx'
    obtain ⟨N, hN, e, hxe, hbd, he⟩ := hg.exists_openPartialHomeomorph (Finset.map_subset_map.2 h)
      ⟨_, cast_mem_kuranishiZeroSet_inclusion h𝒰 x⟩ hx' (by rwa [param_cast])
    obtain ⟨e', hsrc, -, he'⟩ := exists_openPartialHomeomorph_inclusion h𝒰 e he
    -- The obstruction space of the image of a datum is that of the datum, by definition.
    refine ⟨N, hN.trans (by rw [Finset.sum_map]; rfl), e', by rw [hsrc]; exact hxe,
      fun y hy ↦ ?_, he'⟩
    rw [hsrc] at hy
    rw [← param_cast (map_subtype_map_inclusion h𝒰 T)]
    exact hbd _ hy
  exists_openPartialHomeomorph_halfSpace S T h x hx hp := by
    have hx' := (cast_mem_regLocus_iff (map_subtype_map_inclusion h𝒰 S) _).2 hx
    rw [← unfoldableFootprintMap_inclusion h𝒰 h x] at hx'
    obtain ⟨N, hN, e, hxe, hbd, he⟩ := hg.exists_openPartialHomeomorph_halfSpace
      (Finset.map_subset_map.2 h) ⟨_, cast_mem_kuranishiZeroSet_inclusion h𝒰 x⟩ hx'
      (by rwa [param_cast])
    obtain ⟨e', hsrc, hfst, he'⟩ := exists_openPartialHomeomorph_inclusion h𝒰 e he
    -- The obstruction space of the image of a datum is that of the datum, by definition.
    refine ⟨N, hN.trans (by rw [Finset.sum_map]; rfl), e', by rw [hsrc]; exact hxe,
      fun y hy ↦ ?_, he'⟩
    rw [hsrc] at hy
    rw [← param_cast (map_subtype_map_inclusion h𝒰 T), hfst]
    exact hbd _ hy

end Mono

end GluingHypothesis

end StableMap

end SymplecticGeometry

end
