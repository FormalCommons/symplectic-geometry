/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp
import SymplecticGeometry.Algebra.Homology.ShortComplex.HomologicalComplex
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Relative ordered simplicial chains of a pair of subcomplexes

Let `K` be a simplicial complex with linearly ordered vertices, and let `M` be a family of faces
closed under taking nonempty subsets (a `PreAbstractSimplicialComplex`), typically a subcomplex
of `K`. The ordered simplicial chains of `K` (Tau Ceti's `TauCeti.orderedSimplicialChainComplex`)
whose support consists of cells of `M` form a subcomplex, since every face of a cell of `M` lies
in `M`. For a second such family `L`, the relative chains of the pair `(M, L)` are the chains
supported on `M` modulo those supported on `L`. When `L ≤ M` these fit in a short exact sequence
of chain complexes `0 → C(L) → C(M) → C(M, L) → 0`, to which Mathlib's long exact sequence in
homology applies.

The families are taken inside one ambient complex `K` rather than made into complexes of their
own: Mathlib's `PreAbstractSimplicialComplex.addSingletons` adds every singleton of the vertex
type, so the pair of complexes it gives would not have the relative homology of the pair of
polyhedra in low degrees.

The chains supported on `M` are a submodule of Mathlib's `Finsupp`, and instance search does
not find Mathlib's `Submodule.addCommGroup` on it, which the quotient by the chains supported
on `L` needs; so this file states that instance for these submodules.

Tau Ceti builds relative cubical singular chains the same way, as a quotient by the chains
supported in a subspace (`TauCeti.NormalizedCubicalChain.supportedIn`,
`TauCeti.RelativeCubicalChain`); this file does the same for ordered simplicial chains, with
the quotient taken inside the chains supported on `M`. The map of relative chains induced by a
simplicial map is built as Tau Ceti builds `TauCeti.RelativeCubicalChain.map`, the map of relative
cubical chains induced by a map of pairs: `Submodule.mapQ` of the map of chains. The short
exactness of the sequence of a triple follows from that of the pairs by Tau Ceti's
`TauCeti.shortExact_of_isColimit_cokernelCofork`, as Tau Ceti proves it for singular chains in
`TauCeti.TopTriple.shortExact_singularChainComplexShortComplex`. The factorization
of the connecting morphism of a triple through that of the pair adapts Tau Ceti's proof of
`TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ` for singular chains: both apply
Mathlib's `HomologicalComplex.HomologySequence.δ_naturality` to the morphism from the pair sequence
to the triple sequence given by the quotient maps (Tau Ceti's
`TauCeti.TopTriple.outerPairToShortComplexMap`).

## Main definitions

* `TauCeti.OrderedSimplicialChain.supportedOn K R M n`: the `n`-chains of `K` supported on the
  cells of `M`, as a submodule.
* `TauCeti.orderedSimplicialChainComplexOn K R M`: the chain complex of these chains, with the
  restricted boundary.
* `TauCeti.orderedSimplicialChainComplexOnInclusion`, `TauCeti.orderedSimplicialChainComplexOnι`:
  the inclusions `C(L) ⟶ C(M)` for `L ≤ M`, and `C(M) ⟶ C(K)`.
* `TauCeti.RelativeOrderedSimplicialChain K R M L n`: the relative `n`-chains of the pair
  `(M, L)`, the chains supported on `M` modulo those supported on `L`, with their boundary
  `TauCeti.OrderedSimplicialChain.relativeBoundary`.
* `TauCeti.relativeOrderedSimplicialChainComplex K R M L`: the relative chain complex of the
  pair `(M, L)`.
* `TauCeti.relativeOrderedSimplicialChainComplexπ`: the quotient map `C(M) ⟶ C(M, L)`.
* `TauCeti.relativeOrderedSimplicialChainComplexMap`: the map `C(M, L) ⟶ C(M', L')` for
  `M ≤ M'` and `L ≤ L'`.
* `TauCeti.relativeOrderedSimplicialChainComplexIsoOfEq`: the isomorphism `C(M, L) ≅ C(M', L')`
  for `M = M'` and `L = L'`, whose two directions are such maps.
* `TauCeti.relativeOrderedSimplicialChainComplexShortComplex`: the short complex
  `C(L) ⟶ C(M) ⟶ C(M, L)`.
* `TauCeti.relativeOrderedSimplicialChainComplexTripleShortComplex`: for `N ≤ L ≤ M`, the short
  complex `C(L, N) ⟶ C(M, N) ⟶ C(M, L)` of the triple.
* `TauCeti.OrderedSimplicialChain.mapOn`, `TauCeti.OrderedSimplicialChain.relativeMap`: for a
  simplicial map `f : K → K'` with `M.map f ≤ M'` and `L.map f ≤ L'`, the maps that `f` induces
  on chains supported on `M` and on relative chains of `(M, L)`.
* `TauCeti.orderedSimplicialChainComplexOnMap`,
  `TauCeti.relativeOrderedSimplicialChainComplexSimplicialMap`: the chain maps `C(M) ⟶ C(M')` and
  `C(M, L) ⟶ C(M', L')` that they form.

## Main results

* `TauCeti.relativeOrderedSimplicialChainComplexShortComplex_shortExact`: for `L ≤ M` the short
  complex `C(L) ⟶ C(M) ⟶ C(M, L)` is short exact.
* `TauCeti.relativeOrderedSimplicialChainComplexTripleShortComplex_shortExact`: for
  `N ≤ L ≤ M` the short complex `C(L, N) ⟶ C(M, N) ⟶ C(M, L)` is short exact.
* `TauCeti.relativeOrderedSimplicialChainComplexTripleShortComplex_δ_eq_comp_homologyMap_π`: the
  connecting morphism `H_{m+1}(C(M, L)) ⟶ H_m(C(L, N))` of the triple is that of the pair `L ≤ M`
  followed by the map in homology of the quotient map `C(L) ⟶ C(L, N)`.
* `TauCeti.OrderedSimplicialChain.map_inclusion_supportedOn`: for `K` inside a larger complex `A`
  and `M` a family of faces of `K`, the image under the inclusion of chains `K → A` (Tau Ceti's
  `TauCeti.OrderedSimplicialChain.map` of the inclusion) of the chains of `K` supported on `M` is
  all chains of `A` supported on `M`.
* `TauCeti.OrderedSimplicialChain.map_inclusion_mem_supportedOn_iff`: a chain of `K` is supported
  on `M` exactly when its image under the inclusion of chains `K → A` is.
* `TauCeti.OrderedSimplicialChain.map_mem_supportedOn_iff_of_injective`: a simplicial map that is
  injective on vertices, and under which a face lies in `M` exactly when its image lies in `M'`,
  keeps and reflects being supported: a chain is supported on `M` exactly when its image is
  supported on `M'`.
* `TauCeti.OrderedSimplicialChain.supportedOn_eq_bot`: no nonzero `n`-chain is supported on a
  family without faces of `n + 1` vertices.
* `TauCeti.isZero_relativeOrderedSimplicialChainComplex_X`: so the relative chains of `(M, L)`
  vanish in each degree `n` in which `M` has no face of `n + 1` vertices.
* `TauCeti.relativeOrderedSimplicialChainComplex_d_succ_eq_zero`: the differential of `C(M, L)`
  into degree `n` vanishes when `M` has no face of `n + 2` vertices.
* `TauCeti.mono_homologyMap_relativeOrderedSimplicialChainComplexMap`: the map
  `C(M, L) ⟶ C(M', L')` is injective on homology in degree `n` when `M'` has no face of `n + 2`
  vertices and no face of `M` with `n + 1` vertices lies in `L'` but not in `L`.
* `TauCeti.orderedSimplicialChainComplexOnMap_comp_ι`,
  `TauCeti.orderedSimplicialChainComplexOnMap_comp_π`: the chain map `C(M) ⟶ C(M')` of a
  simplicial map `f` is the restriction of Tau Ceti's `TauCeti.orderedSimplicialChainComplexMap`
  of `f`, and the quotient maps carry it to the chain map `C(M, L) ⟶ C(M', L')`.
* `TauCeti.OrderedSimplicialChain.mapOn_comp`, `TauCeti.OrderedSimplicialChain.relativeMap_comp`:
  the maps of supported and of relative chains respect composites of simplicial maps, and the
  identity of `K` induces the identity (`TauCeti.OrderedSimplicialChain.mapOn_id`,
  `TauCeti.OrderedSimplicialChain.relativeMap_id`).
* `TauCeti.orderedSimplicialChainComplexOnMap_comp`,
  `TauCeti.relativeOrderedSimplicialChainComplexSimplicialMap_comp`: the induced chain maps
  respect composites of simplicial maps; for the identity of `K` they are the inclusions
  (`TauCeti.orderedSimplicialChainComplexOnMap_id_eq_inclusion`,
  `TauCeti.relativeOrderedSimplicialChainComplexSimplicialMap_id_eq_map`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (relative groups, and the long
  exact sequence of a triple).
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe u v

namespace TauCeti

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

namespace OrderedSimplicialChain

section Supported

variable (R : Type v) [Semiring R]

/-- The ordered simplicial `n`-chains of `K` supported on the cells that are faces of `M`. -/
def supportedOn (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    Submodule R (OrderedSimplicialChain K R n) :=
  Finsupp.supported R R {c | c.val.val ∈ M}

variable {K R}

omit [LinearOrder ι] in
/-- The chains supported on `M` are `Finsupp.supported` on the cells whose vertex set lies in
`M`. -/
theorem supportedOn_def (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    supportedOn K R M n = Finsupp.supported R R {c | c.val.val ∈ M} :=
  (rfl)

omit [LinearOrder ι] in
/-- A chain is supported on `M` exactly when every cell in its support is a face of `M`. -/
theorem mem_supportedOn_iff {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    {x : OrderedSimplicialChain K R n} :
    x ∈ supportedOn K R M n ↔ ∀ c ∈ x.support, c.val.val ∈ M :=
  Finsupp.mem_supported' R x |>.trans <| by simp [not_imp_comm]

omit [LinearOrder ι] in
/-- A multiple of a cell of `M` is supported on `M`. -/
theorem single_mem_supportedOn {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    {c : AbstractSimplicialComplex.RealizationCell K n} (hc : c.val.val ∈ M) (r : R) :
    single c r ∈ supportedOn K R M n :=
  Finsupp.single_mem_supported R r hc

omit [LinearOrder ι] in
/-- A chain supported on `L` is supported on any `M` containing `L`. -/
theorem supportedOn_mono {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) (n : ℕ) :
    supportedOn K R L n ≤ supportedOn K R M n :=
  Finsupp.supported_mono fun _ hc ↦ h hc

omit [LinearOrder ι] in
/-- Every chain of `K` is supported on a family that contains all faces of `K`. -/
theorem supportedOn_eq_top {M : PreAbstractSimplicialComplex ι}
    (h : K.toPreAbstractSimplicialComplex ≤ M) (n : ℕ) : supportedOn K R M n = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_supportedOn_iff.mpr fun c _ ↦ h c.val.property

omit [LinearOrder ι] in
/-- Only the zero chain is supported on a family with no face of `n + 1` vertices. -/
theorem supportedOn_eq_bot {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : ∀ σ ∈ M, σ.card ≠ n + 1) : supportedOn K R M n = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot R).mpr <| Finsupp.support_eq_empty.mp <|
    Finset.eq_empty_of_forall_notMem fun c hc ↦ h _ (mem_supportedOn_iff.mp hx c hc) c.property

omit [LinearOrder ι] in
/-- Only the zero chain is supported on the empty family. -/
@[simp]
theorem supportedOn_bot (n : ℕ) : supportedOn K R ⊥ n = ⊥ :=
  supportedOn_eq_bot fun _ hσ ↦ absurd hσ PreAbstractSimplicialComplex.notMem_bot

omit [LinearOrder ι] in
/-- In positive degree every chain of `addSingletons ι M` is supported on `M`: the singletons
that `addSingletons` adds carry only cells of degree `0`. -/
@[simp]
theorem supportedOn_addSingletons_eq_top (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    supportedOn (PreAbstractSimplicialComplex.addSingletons ι M) R M (n + 1) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_supportedOn_iff.mpr fun c _ ↦
    PreAbstractSimplicialComplex.val_val_mem_of_realizationCell_addSingletons c

omit [LinearOrder ι] in
/-- Two linear maps out of the chains supported on `M` agree when they agree on every multiple of
a single cell of `M`. -/
theorem supportedOn_hom_ext {n : ℕ} {M : PreAbstractSimplicialComplex ι} {N : Type*}
    [AddCommMonoid N] [Module R N] {f g : supportedOn K R M n →ₗ[R] N}
    (h : ∀ (c : AbstractSimplicialComplex.RealizationCell K n) (hc : c.val.val ∈ M) (a : R),
      f ⟨single c a, single_mem_supportedOn hc a⟩ =
        g ⟨single c a, single_mem_supportedOn hc a⟩) :
    f = g := by
  classical
  let e := (LinearEquiv.ofEq _ _ (supportedOn_def (K := K) (R := R) M n)).trans
    (supportedEquivFinsupp (M := R) (R := R)
      ({c | c.val.val ∈ M} : Set (AbstractSimplicialComplex.RealizationCell K n)))
  have hfg : f ∘ₗ e.symm.toLinearMap = g ∘ₗ e.symm.toLinearMap := by
    refine Finsupp.lhom_ext fun
      (c : ({c | c.val.val ∈ M} : Set (AbstractSimplicialComplex.RealizationCell K n))) a ↦ ?_
    have hc : e.symm (single c a) = ⟨single c.val a, single_mem_supportedOn c.property a⟩ :=
      Subtype.ext (by simp [e, LinearEquiv.ofEq_symm])
    simpa [hc] using h c.val c.property a
  exact LinearMap.ext fun x ↦ by simpa using LinearMap.congr_fun hfg (e x)

end Supported

section Boundary

variable (R : Type v) [Ring R]

omit [LinearOrder ι] in
/-- The additive group of the chains supported on `M`, stated for this type so that instance
search finds it: Mathlib's `Submodule.addCommGroup` is not found by unification on a submodule of
`Finsupp`, and the quotients below need it. -/
instance (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    AddCommGroup (supportedOn K R M n) :=
  Submodule.addCommGroup _

variable {K R}

/-- The boundary of a chain supported on a family closed under nonempty subsets is supported on
it. -/
theorem boundary_mem_supportedOn {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    {x : OrderedSimplicialChain K R (n + 1)} (hx : x ∈ supportedOn K R M (n + 1)) :
    boundary R n x ∈ supportedOn K R M n := by
  rw [← x.sum_single, map_finsuppSum]
  refine Submodule.sum_mem _ fun c hc ↦ ?_
  dsimp only
  rw [boundary_single]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (single_mem_supportedOn ?_ _)
  exact c.val_val_face_mem (mem_supportedOn_iff.mp hx c hc) j

/-- The boundary restricted to the chains supported on `M`. -/
def boundaryOn (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    supportedOn K R M (n + 1) →ₗ[R] supportedOn K R M n :=
  (boundary R n).restrict fun _ ↦ boundary_mem_supportedOn

/-- The restricted boundary is the boundary of the underlying chain. -/
@[simp]
theorem coe_boundaryOn_apply (M : PreAbstractSimplicialComplex ι) (n : ℕ)
    (x : supportedOn K R M (n + 1)) : (boundaryOn M n x : OrderedSimplicialChain K R n) =
      boundary R n x :=
  (rfl)

/-- The restricted boundary squares to zero. -/
theorem boundaryOn_comp_boundaryOn (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    boundaryOn (K := K) (R := R) M n ∘ₗ boundaryOn M (n + 1) = 0 := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simpa using LinearMap.congr_fun (boundary_boundary (K := K) R n) x

variable (K R) in
/-- The relative ordered simplicial `n`-chains of the pair `(M, L)`: the chains of `K` supported
on `M` modulo those supported on `L`. -/
abbrev _root_.TauCeti.RelativeOrderedSimplicialChain (M L : PreAbstractSimplicialComplex ι)
    (n : ℕ) :=
  supportedOn K R M n ⧸ (supportedOn K R L n).comap (supportedOn K R M n).subtype

/-- The boundary of relative chains, induced by the boundary of chains supported on `M`. -/
def relativeBoundary (M L : PreAbstractSimplicialComplex ι) (n : ℕ) :
    RelativeOrderedSimplicialChain K R M L (n + 1) →ₗ[R] RelativeOrderedSimplicialChain K R M L n :=
  Submodule.mapQ _ _ (boundaryOn M n) fun _ hx ↦ boundary_mem_supportedOn hx

/-- The relative boundary of the class of a chain is the class of its boundary. -/
@[simp]
theorem relativeBoundary_mk (M L : PreAbstractSimplicialComplex ι) (n : ℕ)
    (x : supportedOn K R M (n + 1)) :
    relativeBoundary M L n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (boundaryOn M n x) :=
  (rfl)

/-- The relative boundary squares to zero. -/
theorem relativeBoundary_comp_relativeBoundary (M L : PreAbstractSimplicialComplex ι)
    (n : ℕ) :
    relativeBoundary (K := K) (R := R) M L n ∘ₗ relativeBoundary M L (n + 1) = 0 := by
  refine Submodule.linearMap_qext
    ((supportedOn K R L (n + 2)).comap (supportedOn K R M (n + 2)).subtype)
    (LinearMap.ext fun x ↦ ?_)
  simpa using congrArg (Submodule.Quotient.mk (p := (supportedOn K R L n).comap
    (supportedOn K R M n).subtype))
    (LinearMap.congr_fun (boundaryOn_comp_boundaryOn (K := K) (R := R) M n) x)

omit [LinearOrder ι] in
/-- The class of a chain supported on `M`, moved to an equal degree by `LinearEquiv.cast`, is the
class of the moved chain. -/
theorem cast_relativeOrderedSimplicialChain_mk {M L : PreAbstractSimplicialComplex ι} {n m : ℕ}
    (h : n = m) (x : supportedOn K R M n) :
    LinearEquiv.cast (R := R) (M := RelativeOrderedSimplicialChain K R M L) h
        (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨LinearEquiv.cast (R := R) (M := OrderedSimplicialChain K R) h x,
        by subst h; exact x.property⟩ := by
  subst h
  rfl

end Boundary

section SimplicialMap

/-! ### Chains supported on `M` under a simplicial map -/

open _root_.PreAbstractSimplicialComplex.SimplicialMap (map_comp_le)

variable {R : Type v} [Ring R] {K} {κ : Type*} [LinearOrder κ] {K' : AbstractSimplicialComplex κ}
  {τ : Type*} [LinearOrder τ] {K'' : AbstractSimplicialComplex τ}
  (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)

/-- A simplicial map carrying the faces of `M` into `M'` carries the chains supported on `M` to
chains supported on `M'`: the image of a cell is spanned by the images of its vertices. -/
theorem map_mem_supportedOn {M : PreAbstractSimplicialComplex ι}
    {M' : PreAbstractSimplicialComplex κ} (hM : M.map f ≤ M') {n : ℕ}
    {x : OrderedSimplicialChain K R n} (hx : x ∈ supportedOn K R M n) :
    map R f n x ∈ supportedOn K' R M' n := by
  rw [← x.sum_single, map_finsuppSum]
  refine Submodule.sum_mem _ fun c hc ↦ mem_supportedOn_iff.mpr fun d hd ↦ ?_
  rw [val_eq_image_of_mem_support_map_single f hd]
  exact hM ⟨_, mem_supportedOn_iff.mp hx c hc, rfl⟩

/-- Under a simplicial map `f` that is injective on vertices, if a face of `K` lies in `M` exactly
when its image under `f` lies in `M'`, then a chain of `K` is supported on `M` exactly when its
image is supported on `M'`. -/
theorem map_mem_supportedOn_iff_of_injective (hf : Function.Injective f)
    {M : PreAbstractSimplicialComplex ι} {M' : PreAbstractSimplicialComplex κ}
    (hM : ∀ σ ∈ K, σ.image f ∈ M' ↔ σ ∈ M) {n : ℕ} {x : OrderedSimplicialChain K R n} :
    map R f n x ∈ supportedOn K' R M' n ↔ x ∈ supportedOn K R M n := by
  rw [mem_supportedOn_iff, mem_supportedOn_iff, support_map_of_injective hf,
    Finset.forall_mem_image]
  refine forall₂_congr fun c _ ↦ ?_
  rw [AbstractSimplicialComplex.RealizationCell.val_val_map]
  exact hM _ c.val.property

/-- The map of chains supported on `M` to chains supported on `M'` induced by a simplicial map
`f` with `M.map f ≤ M'`. -/
def mapOn {M : PreAbstractSimplicialComplex ι} {M' : PreAbstractSimplicialComplex κ}
    (hM : M.map f ≤ M') (n : ℕ) : supportedOn K R M n →ₗ[R] supportedOn K' R M' n :=
  (map R f n).restrict fun _ ↦ map_mem_supportedOn f hM

/-- The restricted map is the map of the underlying chain. -/
@[simp]
theorem coe_mapOn_apply {M : PreAbstractSimplicialComplex ι}
    {M' : PreAbstractSimplicialComplex κ} (hM : M.map f ≤ M') (n : ℕ)
    (x : supportedOn K R M n) :
    (mapOn f hM n x : OrderedSimplicialChain K' R n) = map R f n x :=
  (rfl)

/-- The identity of `K` induces the identity of the chains supported on `M`. -/
@[simp]
theorem mapOn_id {M : PreAbstractSimplicialComplex ι}
    (hM : M.map (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) ≤
      M) (n : ℕ) :
    mapOn (R := R) _ hM n = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp

/-- The map of supported chains induced by a composite of simplicial maps is the composite of the
induced maps. -/
theorem mapOn_comp
    (g : PreAbstractSimplicialComplex.SimplicialMap
      K'.toPreAbstractSimplicialComplex K''.toPreAbstractSimplicialComplex)
    {M : PreAbstractSimplicialComplex ι} {M' : PreAbstractSimplicialComplex κ}
    {M'' : PreAbstractSimplicialComplex τ} (n : ℕ) (hM : M.map f ≤ M') (hM' : M'.map g ≤ M'')
    (hM'' : M.map (g.comp f) ≤ M'' := map_comp_le hM hM') :
    mapOn (R := R) (g.comp f) hM'' n = mapOn g hM' n ∘ₗ mapOn f hM n :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp [map_comp]

/-- The restricted maps commute with the restricted boundaries. -/
theorem boundaryOn_comp_mapOn {M : PreAbstractSimplicialComplex ι}
    {M' : PreAbstractSimplicialComplex κ} (hM : M.map f ≤ M') (n : ℕ) :
    boundaryOn M' n ∘ₗ mapOn (R := R) f hM (n + 1) = mapOn f hM n ∘ₗ boundaryOn M n :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simpa using LinearMap.congr_fun (boundary_comp_map (R := R) f n) x

/-- The map of relative chains of `(M, L)` to those of `(M', L')` induced by a simplicial map `f`
with `M.map f ≤ M'` and `L.map f ≤ L'`. -/
def relativeMap {M L : PreAbstractSimplicialComplex ι} {M' L' : PreAbstractSimplicialComplex κ}
    (hM : M.map f ≤ M') (hL : L.map f ≤ L') (n : ℕ) :
    RelativeOrderedSimplicialChain K R M L n →ₗ[R] RelativeOrderedSimplicialChain K' R M' L' n :=
  Submodule.mapQ _ _ (mapOn f hM n) fun _ hx ↦ map_mem_supportedOn f hL hx

/-- The induced map of relative chains sends the class of a chain to the class of its image. -/
@[simp]
theorem relativeMap_mk {M L : PreAbstractSimplicialComplex ι}
    {M' L' : PreAbstractSimplicialComplex κ} (hM : M.map f ≤ M') (hL : L.map f ≤ L') (n : ℕ)
    (x : supportedOn K R M n) :
    relativeMap f hM hL n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (mapOn f hM n x) :=
  (rfl)

/-- The identity of `K` induces the identity of the relative chains of `(M, L)`. -/
@[simp]
theorem relativeMap_id {M L : PreAbstractSimplicialComplex ι}
    (hM : M.map (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) ≤
      M)
    (hL : L.map (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) ≤
      L) (n : ℕ) :
    relativeMap (R := R) _ hM hL n = LinearMap.id :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp

/-- The map of relative chains induced by a composite of simplicial maps is the composite of the
induced maps. -/
theorem relativeMap_comp
    (g : PreAbstractSimplicialComplex.SimplicialMap
      K'.toPreAbstractSimplicialComplex K''.toPreAbstractSimplicialComplex)
    {M L : PreAbstractSimplicialComplex ι} {M' L' : PreAbstractSimplicialComplex κ}
    {M'' L'' : PreAbstractSimplicialComplex τ} (n : ℕ) (hM : M.map f ≤ M') (hL : L.map f ≤ L')
    (hM' : M'.map g ≤ M'') (hL' : L'.map g ≤ L'')
    (hM'' : M.map (g.comp f) ≤ M'' := map_comp_le hM hM')
    (hL'' : L.map (g.comp f) ≤ L'' := map_comp_le hL hL') :
    relativeMap (R := R) (g.comp f) hM'' hL'' n =
      relativeMap g hM' hL' n ∘ₗ relativeMap f hM hL n :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp [mapOn_comp f g n hM hM' hM'']

/-- The induced maps of relative chains commute with the relative boundaries. -/
theorem relativeBoundary_comp_relativeMap {M L : PreAbstractSimplicialComplex ι}
    {M' L' : PreAbstractSimplicialComplex κ} (hM : M.map f ≤ M') (hL : L.map f ≤ L') (n : ℕ) :
    relativeBoundary M' L' n ∘ₗ relativeMap (R := R) f hM hL (n + 1) =
      relativeMap f hM hL n ∘ₗ relativeBoundary M L n :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simpa using congrArg Submodule.Quotient.mk
      (LinearMap.congr_fun (boundaryOn_comp_mapOn (R := R) f hM n) x)

end SimplicialMap

section Inclusion

/-! ### Chains supported on `M` in a larger complex -/

variable {R : Type v} [Ring R] {K} {A : AbstractSimplicialComplex ι}
  (h : K.toPreAbstractSimplicialComplex ≤ A.toPreAbstractSimplicialComplex)

/-- The chains of a larger complex `A` supported on a family `M` of faces of `K` are the images of
the chains of `K` supported on `M`. -/
theorem map_inclusion_supportedOn {M : PreAbstractSimplicialComplex ι}
    (hM : M ≤ K.toPreAbstractSimplicialComplex) (n : ℕ) :
    (supportedOn K R M n).map (map R (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) n) =
      supportedOn A R M n := by
  rw [map_inclusion_eq_lmapDomain, supportedOn_def, lmapDomain_supported, supportedOn_def]
  congr 1
  ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rwa [AbstractSimplicialComplex.RealizationCell.val_val_map_inclusion]
  · intro hd
    exact ⟨⟨⟨d.val.val, hM hd⟩, d.property⟩, hd, AbstractSimplicialComplex.RealizationCell.ext
      (AbstractSimplicialComplex.RealizationCell.val_val_map_inclusion _ h)⟩

/-- A chain of `K` is supported on a family `M` of faces exactly when its image under the
inclusion of chains `K → A` is supported on `M`. -/
@[simp]
theorem map_inclusion_mem_supportedOn_iff {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    {x : OrderedSimplicialChain K R n} :
    map R (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) n x ∈ supportedOn A R M n ↔
      x ∈ supportedOn K R M n :=
  map_mem_supportedOn_iff_of_injective _
    (PreAbstractSimplicialComplex.SimplicialMap.inclusion_injective _) fun _ _ ↦ by simp

end Inclusion

end OrderedSimplicialChain

open OrderedSimplicialChain

variable (R : Type v) [Ring R]

section Absolute

variable (M : PreAbstractSimplicialComplex ι)

/-- The ordered simplicial chain complex of the chains of `K` supported on the faces of `M`.

It is `implicit_reducible` so that its object in degree `n` is seen to be the module of chains
supported on `M` when implicit arguments are checked; otherwise `simp` cannot close an equation
of chains stated in that object, nor evaluate `ModuleCat.ofHom` of a linear map on its elements. -/
@[expose, implicit_reducible] def orderedSimplicialChainComplexOn :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (supportedOn K R M n))
    (fun n ↦ ModuleCat.ofHom (boundaryOn M n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, boundaryOn_comp_boundaryOn]
      rfl

variable {K}

/-- The object in degree `n` is the module of `n`-chains supported on `M`. -/
@[simp]
theorem orderedSimplicialChainComplexOn_X (n : ℕ) :
    (orderedSimplicialChainComplexOn K R M).X n = ModuleCat.of R (supportedOn K R M n) :=
  (rfl)

/-- The differential is the boundary restricted to the chains supported on `M`. -/
@[simp]
theorem orderedSimplicialChainComplexOn_d (n : ℕ) :
    (orderedSimplicialChainComplexOn K R M).d (n + 1) n = ModuleCat.ofHom (boundaryOn M n) := by
  simp [orderedSimplicialChainComplexOn]

/-- The inclusion of the chains supported on `L` into those supported on `M`, for `L ≤ M`. -/
def orderedSimplicialChainComplexOnInclusion {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) :
    orderedSimplicialChainComplexOn K R L ⟶ orderedSimplicialChainComplexOn K R M where
  f n := ModuleCat.ofHom (Submodule.inclusion (supportedOn_mono h n))
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [orderedSimplicialChainComplexOn_d, orderedSimplicialChainComplexOn_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext rfl)

/-- In degree `n` the inclusion `C(L) ⟶ C(M)` is `Submodule.inclusion`. -/
theorem orderedSimplicialChainComplexOnInclusion_f {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) (n : ℕ) :
    (orderedSimplicialChainComplexOnInclusion R h).f n =
      ModuleCat.ofHom (Submodule.inclusion (supportedOn_mono (K := K) h n)) :=
  (rfl)

/-- The inclusion `C(L) ⟶ C(M)` sends a chain supported on `L` to the same chain, seen as
supported on `M`. -/
@[simp]
theorem orderedSimplicialChainComplexOnInclusion_f_apply {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) (n : ℕ) (x : supportedOn K R L n) :
    (orderedSimplicialChainComplexOnInclusion R h).f n x =
      Submodule.inclusion (supportedOn_mono h n) x :=
  (rfl)

/-- The inclusion of `C(M)` into itself is the identity. -/
@[simp]
theorem orderedSimplicialChainComplexOnInclusion_refl :
    orderedSimplicialChainComplexOnInclusion (K := K) R (le_refl M) = 𝟙 _ := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Inclusions compose: `C(L) ⟶ C(M) ⟶ C(N)` is `C(L) ⟶ C(N)`. -/
@[reassoc (attr := simp)]
theorem orderedSimplicialChainComplexOnInclusion_comp
    {L M N : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) (h' : M ≤ N) :
    orderedSimplicialChainComplexOnInclusion (K := K) R h ≫
        orderedSimplicialChainComplexOnInclusion R h' =
      orderedSimplicialChainComplexOnInclusion R (h.trans h') := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

instance {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    Mono (orderedSimplicialChainComplexOnInclusion (K := K) R h) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ (ModuleCat.mono_iff_injective _).mpr
    (Submodule.inclusion_injective (supportedOn_mono h n))

/-- The inclusion of the chains supported on `M` into all ordered simplicial chains of `K`. -/
def orderedSimplicialChainComplexOnι :
    orderedSimplicialChainComplexOn K R M ⟶ orderedSimplicialChainComplex K R where
  f n := eqToHom (orderedSimplicialChainComplexOn_X R M n) ≫
    ModuleCat.ofHom (supportedOn K R M n).subtype ≫
      eqToHom (orderedSimplicialChainComplex_X R n).symm
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [orderedSimplicialChainComplex_d, orderedSimplicialChainComplexOn_d]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    simp only [← Category.assoc]
    exact congrArg (· ≫ eqToHom (orderedSimplicialChainComplex_X R j).symm)
      (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

/-- In degree `n` the inclusion `C(M) ⟶ C(K)` is the inclusion of the submodule of chains supported
on `M`, up to the identifications of the objects with modules of chains. -/
theorem orderedSimplicialChainComplexOnι_f (n : ℕ) :
    (orderedSimplicialChainComplexOnι R M).f n =
      eqToHom (orderedSimplicialChainComplexOn_X R M n) ≫
        ModuleCat.ofHom (supportedOn K R M n).subtype ≫
          eqToHom (orderedSimplicialChainComplex_X R n).symm :=
  (rfl)

/-- The inclusion `C(L) ⟶ C(M)` followed by `C(M) ⟶ C(K)` is `C(L) ⟶ C(K)`. -/
@[reassoc (attr := simp)]
theorem orderedSimplicialChainComplexOnInclusion_comp_ι
    {L : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    orderedSimplicialChainComplexOnInclusion (K := K) R h ≫ orderedSimplicialChainComplexOnι R M =
      orderedSimplicialChainComplexOnι R L := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, orderedSimplicialChainComplexOnι_f, ← Category.assoc]
  congr 1

instance : Mono (orderedSimplicialChainComplexOnι (K := K) R M) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ by
    have : Mono (eqToHom (orderedSimplicialChainComplexOn_X R M n) ≫
        ModuleCat.ofHom (supportedOn K R M n).subtype) :=
      (ModuleCat.mono_iff_injective _).mpr (Submodule.injective_subtype _)
    rw [orderedSimplicialChainComplexOnι_f, ← Category.assoc]
    exact mono_comp _ _

end Absolute

section Relative

variable (M L : PreAbstractSimplicialComplex ι)

/-- The relative ordered simplicial chain complex of the pair `(M, L)`: in each degree, the chains
of `K` supported on `M` modulo those supported on `L`.

It is `implicit_reducible` for the same reason as `orderedSimplicialChainComplexOn`. -/
@[expose, implicit_reducible] def relativeOrderedSimplicialChainComplex :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (RelativeOrderedSimplicialChain K R M L n))
    (fun n ↦ ModuleCat.ofHom (relativeBoundary M L n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, relativeBoundary_comp_relativeBoundary]
      rfl

variable {K}

/-- The object in degree `n` is the module of relative `n`-chains of `(M, L)`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplex_X (n : ℕ) :
    (relativeOrderedSimplicialChainComplex K R M L).X n =
      ModuleCat.of R (RelativeOrderedSimplicialChain K R M L n) :=
  (rfl)

/-- The differential is the relative boundary. Not a `simp` lemma: `simp` evaluates the
differential on elements by `relativeOrderedSimplicialChainComplex_d_hom_apply`, which also lets
`relativeBoundary_mk` evaluate it on classes. -/
theorem relativeOrderedSimplicialChainComplex_d (n : ℕ) :
    (relativeOrderedSimplicialChainComplex K R M L).d (n + 1) n =
      ModuleCat.ofHom (relativeBoundary M L n) := by
  simp [relativeOrderedSimplicialChainComplex]

/-- The differential applied to a relative chain is its relative boundary. -/
@[simp]
theorem relativeOrderedSimplicialChainComplex_d_hom_apply (n : ℕ)
    (y : RelativeOrderedSimplicialChain K R M L (n + 1)) :
    ((relativeOrderedSimplicialChainComplex K R M L).d (n + 1) n).hom y =
      relativeBoundary M L n y :=
  congrArg (fun f ↦ ModuleCat.Hom.hom f y) (relativeOrderedSimplicialChainComplex_d R M L n)

/-- The class of a chain supported on `M` vanishes in the relative chains of `(M, L)` exactly when
the chain is supported on `L`.

The equation is stated in the object of the relative chain complex in degree `n`, whose zero
`simp` does not identify with the zero of the quotient module; `Submodule.Quotient.mk_eq_zero`
covers the equation stated in the quotient module. -/
@[simp]
theorem relativeOrderedSimplicialChainComplex_mk_eq_zero_iff {n : ℕ} (x : supportedOn K R M n) :
    @Eq ((relativeOrderedSimplicialChainComplex K R M L).X n) (Submodule.Quotient.mk x) 0 ↔
      (x : OrderedSimplicialChain K R n) ∈ supportedOn K R L n :=
  Submodule.Quotient.mk_eq_zero _

/-- The differential of the relative chain complex of `(M, L)` into degree `n` vanishes when `M`
has no face of `n + 2` vertices, since then no nonzero `(n + 1)`-chain is supported on `M`. -/
theorem relativeOrderedSimplicialChainComplex_d_succ_eq_zero {n : ℕ}
    (h : ∀ σ ∈ M, σ.card ≠ n + 2) :
    (relativeOrderedSimplicialChainComplex K R M L).d (n + 1) n = 0 := by
  rw [relativeOrderedSimplicialChainComplex_d]
  refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_))
  have hx : x = 0 := Subtype.ext <| (Submodule.mem_bot R).mp <|
    supportedOn_eq_bot (K := K) (R := R) (M := M) (n := n + 1) h ▸ x.property
  simp [hx]

/-- The relative chain complex of `(M, L)` is zero in degree `n` when `M` has no face of `n + 1`
vertices, since then no nonzero `n`-chain is supported on `M`. -/
theorem isZero_relativeOrderedSimplicialChainComplex_X {n : ℕ} (h : ∀ σ ∈ M, σ.card ≠ n + 1) :
    Limits.IsZero ((relativeOrderedSimplicialChainComplex K R M L).X n) := by
  have : Subsingleton (supportedOn K R M n) :=
    Submodule.subsingleton_iff_eq_bot.mpr (supportedOn_eq_bot h)
  have : Subsingleton (RelativeOrderedSimplicialChain K R M L n) :=
    (Submodule.mkQ_surjective _).subsingleton
  rw [relativeOrderedSimplicialChainComplex_X]
  exact ModuleCat.isZero_of_subsingleton _

/-- The quotient map from the chains supported on `M` to the relative chains of `(M, L)`. -/
def relativeOrderedSimplicialChainComplexπ :
    orderedSimplicialChainComplexOn K R M ⟶ relativeOrderedSimplicialChainComplex K R M L where
  f n := ModuleCat.ofHom (Submodule.mkQ _)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [orderedSimplicialChainComplexOn_d, relativeOrderedSimplicialChainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- In degree `n` the quotient map is `Submodule.mkQ`. -/
theorem relativeOrderedSimplicialChainComplexπ_f (n : ℕ) :
    (relativeOrderedSimplicialChainComplexπ (K := K) R M L).f n =
      ModuleCat.ofHom (Submodule.mkQ _) :=
  (rfl)

/-- The quotient map sends a chain supported on `M` to its class. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexπ_f_apply (n : ℕ) (x : supportedOn K R M n) :
    (relativeOrderedSimplicialChainComplexπ R M L).f n x = Submodule.Quotient.mk x :=
  (rfl)

instance : Epi (relativeOrderedSimplicialChainComplexπ (K := K) R M L) :=
  HomologicalComplex.epi_of_epi_f _ fun _ ↦ (ModuleCat.epi_iff_surjective _).mpr
    (Submodule.mkQ_surjective _)

variable {M L} in
/-- The map of relative chains `C(M, L) ⟶ C(M', L')` induced by the inclusions, for `M ≤ M'` and
`L ≤ L'`. -/
def relativeOrderedSimplicialChainComplexMap {M' L' : PreAbstractSimplicialComplex ι}
    (hM : M ≤ M') (hL : L ≤ L') :
    relativeOrderedSimplicialChainComplex K R M L ⟶
      relativeOrderedSimplicialChainComplex K R M' L' where
  f n := ModuleCat.ofHom (Submodule.mapQ _ _ (Submodule.inclusion (supportedOn_mono hM n))
    fun _ hx ↦ supportedOn_mono hL n hx)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [relativeOrderedSimplicialChainComplex_d, relativeOrderedSimplicialChainComplex_d]
    exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

variable {M L} in
/-- The map of relative chains sends the class of a chain on `M` to its class for `(M', L')`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexMap_f_mk
    {M' L' : PreAbstractSimplicialComplex ι}
    (hM : M ≤ M') (hL : L ≤ L') (n : ℕ) (x : supportedOn K R M n) :
    (relativeOrderedSimplicialChainComplexMap R hM hL).f n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Submodule.inclusion (supportedOn_mono hM n) x) :=
  (rfl)

/-- The map of relative chains of `(M, L)` to itself is the identity. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexMap_refl :
    relativeOrderedSimplicialChainComplexMap (K := K) R (le_refl M) (le_refl L) = 𝟙 _ := by
  ext n : 1
  exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

variable {M L} in
/-- Maps of relative chains compose. -/
@[reassoc (attr := simp)]
theorem relativeOrderedSimplicialChainComplexMap_comp
    {M' L' M'' L'' : PreAbstractSimplicialComplex ι} (hM : M ≤ M') (hL : L ≤ L')
    (hM' : M' ≤ M'') (hL' : L' ≤ L'') :
    relativeOrderedSimplicialChainComplexMap (K := K) R hM hL ≫
        relativeOrderedSimplicialChainComplexMap R hM' hL' =
      relativeOrderedSimplicialChainComplexMap R (hM.trans hM') (hL.trans hL') := by
  ext n : 1
  exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

variable {M L} in
/-- The isomorphism of relative chain complexes `C(M, L) ≅ C(M', L')` for equal pairs `M = M'`
and `L = L'`: both directions are maps of relative chains induced by inclusions. -/
def relativeOrderedSimplicialChainComplexIsoOfEq {M' L' : PreAbstractSimplicialComplex ι}
    (hM : M = M') (hL : L = L') :
    relativeOrderedSimplicialChainComplex K R M L ≅
      relativeOrderedSimplicialChainComplex K R M' L' where
  hom := relativeOrderedSimplicialChainComplexMap R hM.le hL.le
  inv := relativeOrderedSimplicialChainComplexMap R hM.ge hL.ge
  hom_inv_id := by
    rw [relativeOrderedSimplicialChainComplexMap_comp]
    exact relativeOrderedSimplicialChainComplexMap_refl R M L
  inv_hom_id := by
    rw [relativeOrderedSimplicialChainComplexMap_comp]
    exact relativeOrderedSimplicialChainComplexMap_refl R M' L'

variable {M L} in
/-- The isomorphism of equal pairs is the map of relative chains `C(M, L) ⟶ C(M', L')`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexIsoOfEq_hom {M' L' : PreAbstractSimplicialComplex ι}
    (hM : M = M') (hL : L = L') :
    (relativeOrderedSimplicialChainComplexIsoOfEq (K := K) R hM hL).hom =
      relativeOrderedSimplicialChainComplexMap R hM.le hL.le :=
  (rfl)

variable {M L} in
/-- The inverse of the isomorphism of equal pairs is the map `C(M', L') ⟶ C(M, L)`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexIsoOfEq_inv {M' L' : PreAbstractSimplicialComplex ι}
    (hM : M = M') (hL : L = L') :
    (relativeOrderedSimplicialChainComplexIsoOfEq (K := K) R hM hL).inv =
      relativeOrderedSimplicialChainComplexMap R hM.ge hL.ge :=
  (rfl)

variable {M L} in
/-- The map of relative `n`-chains `C(M, L) ⟶ C(M', L')` is injective when every face of `M` with
`n + 1` vertices that lies in `L'` lies in `L`. -/
theorem relativeOrderedSimplicialChainComplexMap_f_injective
    {M' L' : PreAbstractSimplicialComplex ι} (hM : M ≤ M') (hL : L ≤ L') {n : ℕ}
    (h : ∀ σ ∈ M, σ.card = n + 1 → σ ∈ L' → σ ∈ L) :
    Function.Injective ((relativeOrderedSimplicialChainComplexMap (K := K) R hM hL).f n).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Submodule.mkQ_apply, relativeOrderedSimplicialChainComplexMap_f_mk,
    Submodule.Quotient.mk_eq_zero] at hy
  refine (Submodule.Quotient.mk_eq_zero _).mpr (mem_supportedOn_iff.mpr fun c hc ↦ ?_)
  exact h _ (mem_supportedOn_iff.mp x.property c hc) c.property (mem_supportedOn_iff.mp hy c hc)

variable {M L} in
/-- The map `C(M, L) ⟶ C(M', L')` is injective on homology in degree `n` when `M'` has no face
of `n + 2` vertices and every face of `M` with `n + 1` vertices that lies in `L'` lies in `L`:
the homology in degree `n` of both pairs is then their relative cycles. -/
theorem mono_homologyMap_relativeOrderedSimplicialChainComplexMap
    {M' L' : PreAbstractSimplicialComplex ι} (hM : M ≤ M') (hL : L ≤ L') {n : ℕ}
    (hM' : ∀ σ ∈ M', σ.card ≠ n + 2) (h : ∀ σ ∈ M, σ.card = n + 1 → σ ∈ L' → σ ∈ L) :
    Mono (HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexMap (K := K) R hM hL)
      n) :=
  have : Mono ((relativeOrderedSimplicialChainComplexMap (K := K) R hM hL).f n) :=
    (ModuleCat.mono_iff_injective _).mpr
      (relativeOrderedSimplicialChainComplexMap_f_injective R hM hL h)
  HomologicalComplex.mono_homologyMap_of_mono_of_d_eq_zero _ (n + 1) n (by simp)
    (relativeOrderedSimplicialChainComplex_d_succ_eq_zero R M' L' hM')

variable {M L} in
/-- The quotient maps commute with the inclusions and the maps of relative chains. Not a `simp`
lemma: its left side does not determine `L` and `hL`. -/
@[reassoc]
theorem orderedSimplicialChainComplexOnInclusion_comp_π
    {M' L' : PreAbstractSimplicialComplex ι}
    (hM : M ≤ M') (hL : L ≤ L') :
    orderedSimplicialChainComplexOnInclusion (K := K) R hM ≫
        relativeOrderedSimplicialChainComplexπ R M' L' =
      relativeOrderedSimplicialChainComplexπ R M L ≫
        relativeOrderedSimplicialChainComplexMap R hM hL := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

variable {M L}

/-- For `L ≤ M`, the inclusion `C(L) ⟶ C(M)` followed by the quotient map `C(M) ⟶ C(M, L)` is
zero. -/
@[reassoc (attr := simp)]
theorem orderedSimplicialChainComplexOnInclusion_comp_π_eq_zero (h : L ≤ M) :
    orderedSimplicialChainComplexOnInclusion (K := K) R h ≫
        relativeOrderedSimplicialChainComplexπ R M L = 0 := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (Submodule.Quotient.mk_eq_zero _).mpr x.property)

/-- The short complex `C(L) ⟶ C(M) ⟶ C(M, L)` of ordered simplicial chain complexes, for
`L ≤ M`.

It is reducible so that the objects of its maps are seen to be the chain complexes of supported
and relative chains; otherwise `simp` cannot evaluate its maps on elements. -/
abbrev relativeOrderedSimplicialChainComplexShortComplex (h : L ≤ M) :
    ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (orderedSimplicialChainComplexOnInclusion (K := K) R h)
    (relativeOrderedSimplicialChainComplexπ R M L)
    (orderedSimplicialChainComplexOnInclusion_comp_π_eq_zero R h)

/-- For `L ≤ M`, the sequence `0 → C(L) → C(M) → C(M, L) → 0` of ordered simplicial chain
complexes is short exact. -/
theorem relativeOrderedSimplicialChainComplexShortComplex_shortExact (h : L ≤ M) :
    (relativeOrderedSimplicialChainComplexShortComplex (K := K) R h).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ModuleCat.shortComplex_shortExact _ (fun x ↦ ⟨fun hx ↦ ?_, ?_⟩)
      (Submodule.inclusion_injective (supportedOn_mono h n)) (Submodule.mkQ_surjective _)
  · exact ⟨⟨_, Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp hx)⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr y.property

section Triple

variable {N : PreAbstractSimplicialComplex ι}

/-- The map of relative chains `C(M, L) ⟶ C(M', L')` is zero when `M ≤ L'`, since then every
chain supported on `M` is supported on `L'`. -/
theorem relativeOrderedSimplicialChainComplexMap_eq_zero {M' L' : PreAbstractSimplicialComplex ι}
    (hM : M ≤ M') (hL : L ≤ L') (h : M ≤ L') :
    relativeOrderedSimplicialChainComplexMap (K := K) R hM hL = 0 := by
  ext n : 1
  exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦
    (Submodule.Quotient.mk_eq_zero _).mpr (supportedOn_mono h n x.property)))

/-- The short complex `C(L, N) ⟶ C(M, N) ⟶ C(M, L)` of relative ordered simplicial chain
complexes of a triple `N ≤ L ≤ M`, whose maps are induced by the inclusions.

It is reducible for the same reason as `relativeOrderedSimplicialChainComplexShortComplex`. -/
abbrev relativeOrderedSimplicialChainComplexTripleShortComplex (hNL : N ≤ L) (hLM : L ≤ M) :
    ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (relativeOrderedSimplicialChainComplexMap (K := K) R hLM (le_refl N))
    (relativeOrderedSimplicialChainComplexMap R (le_refl M) hNL)
    (by
      rw [relativeOrderedSimplicialChainComplexMap_comp]
      exact relativeOrderedSimplicialChainComplexMap_eq_zero R _ _ le_rfl)

/-- For `N ≤ L ≤ M`, the sequence `0 → C(L, N) → C(M, N) → C(M, L) → 0` of relative ordered
simplicial chain complexes is short exact. -/
theorem relativeOrderedSimplicialChainComplexTripleShortComplex_shortExact
    (hNL : N ≤ L) (hLM : L ≤ M) :
    (relativeOrderedSimplicialChainComplexTripleShortComplex (K := K) R hNL hLM).ShortExact :=
  shortExact_of_isColimit_cokernelCofork
    (orderedSimplicialChainComplexOnInclusion_comp R hNL hLM)
    (relativeOrderedSimplicialChainComplexShortComplex_shortExact R hLM).mono_f
    (relativeOrderedSimplicialChainComplexShortComplex_shortExact R hNL).gIsCokernel
    (relativeOrderedSimplicialChainComplexShortComplex_shortExact R (hNL.trans hLM)).gIsCokernel
    (relativeOrderedSimplicialChainComplexShortComplex_shortExact R hLM).gIsCokernel
    (orderedSimplicialChainComplexOnInclusion_comp_π R hLM le_rfl).symm
    (by simpa [orderedSimplicialChainComplexOnInclusion_refl] using
      (orderedSimplicialChainComplexOnInclusion_comp_π R (le_refl M) hNL).symm)

/-- For `N ≤ L ≤ M`, the connecting morphism `H_n(C(M, L)) ⟶ H_m(C(L, N))` of the triple, for
`m + 1 = n`, is the connecting morphism `H_n(C(M, L)) ⟶ H_m(C(L))` of the pair `L ≤ M` followed
by the map `H_m(C(L)) ⟶ H_m(C(L, N))` of the quotient map. -/
@[reassoc]
theorem relativeOrderedSimplicialChainComplexTripleShortComplex_δ_eq_comp_homologyMap_π
    (hNL : N ≤ L) (hLM : L ≤ M)
    (n m : ℕ) (h : m + 1 = n) :
    (relativeOrderedSimplicialChainComplexTripleShortComplex_shortExact (K := K) R hNL hLM).δ
        n m h =
      (relativeOrderedSimplicialChainComplexShortComplex_shortExact R hLM).δ n m h ≫
        HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexπ R L N) m := by
  -- The morphism from the pair sequence to the triple sequence: the quotient maps by the chains
  -- supported on `N`, and the identity of `C(M, L)`.
  let φ : relativeOrderedSimplicialChainComplexShortComplex (K := K) R hLM ⟶
      relativeOrderedSimplicialChainComplexTripleShortComplex R hNL hLM :=
    { τ₁ := relativeOrderedSimplicialChainComplexπ R L N
      τ₂ := relativeOrderedSimplicialChainComplexπ R M N
      τ₃ := 𝟙 _
      comm₁₂ := (orderedSimplicialChainComplexOnInclusion_comp_π R hLM (le_refl N)).symm
      comm₂₃ := by
        rw [Category.comp_id, ← orderedSimplicialChainComplexOnInclusion_comp_π,
          orderedSimplicialChainComplexOnInclusion_refl, Category.id_comp] }
  have key := HomologicalComplex.HomologySequence.δ_naturality φ
    (relativeOrderedSimplicialChainComplexShortComplex_shortExact R hLM)
    (relativeOrderedSimplicialChainComplexTripleShortComplex_shortExact R hNL hLM) n m h
  simp only [φ, HomologicalComplex.homologyMap_id, Category.id_comp] at key
  exact key.symm

end Triple

end Relative

section SimplicialMap

/-! ### Chain maps induced by a simplicial map -/

open _root_.PreAbstractSimplicialComplex.SimplicialMap (map_comp_le map_id_le)

variable {K} {κ : Type u} [LinearOrder κ] {K' : AbstractSimplicialComplex κ}
  {τ : Type u} [LinearOrder τ] {K'' : AbstractSimplicialComplex τ}
  (f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
  {M L : PreAbstractSimplicialComplex ι} {M' L' : PreAbstractSimplicialComplex κ}
  {M'' L'' : PreAbstractSimplicialComplex τ}

/-- The chain map `C(M) ⟶ C(M')` induced by a simplicial map `f : K → K'` with `M.map f ≤ M'`,
the restriction of Tau Ceti's `TauCeti.orderedSimplicialChainComplexMap`
(`TauCeti.orderedSimplicialChainComplexOnMap_comp_ι`). -/
def orderedSimplicialChainComplexOnMap (hM : M.map f ≤ M') :
    orderedSimplicialChainComplexOn K R M ⟶ orderedSimplicialChainComplexOn K' R M' where
  f n := ModuleCat.ofHom (mapOn f hM n)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [orderedSimplicialChainComplexOn_d, orderedSimplicialChainComplexOn_d]
    exact ModuleCat.hom_ext (boundaryOn_comp_mapOn f hM j)

/-- In degree `n` the chain map `C(M) ⟶ C(M')` is the restricted map of chains. -/
theorem orderedSimplicialChainComplexOnMap_f (hM : M.map f ≤ M') (n : ℕ) :
    (orderedSimplicialChainComplexOnMap R f hM).f n = ModuleCat.ofHom (mapOn f hM n) :=
  (rfl)

/-- The chain map `C(M) ⟶ C(M')` sends a chain supported on `M` to its image under `f`. -/
@[simp]
theorem orderedSimplicialChainComplexOnMap_f_apply (hM : M.map f ≤ M') (n : ℕ)
    (x : supportedOn K R M n) :
    (orderedSimplicialChainComplexOnMap R f hM).f n x = mapOn f hM n x :=
  (rfl)

/-- The chain map `C(M) ⟶ C(M')` followed by the inclusion into the chains of `K'` is the
inclusion into the chains of `K` followed by the chain map of `f`. -/
@[reassoc (attr := simp)]
theorem orderedSimplicialChainComplexOnMap_comp_ι (hM : M.map f ≤ M') :
    orderedSimplicialChainComplexOnMap R f hM ≫ orderedSimplicialChainComplexOnι R M' =
      orderedSimplicialChainComplexOnι R M ≫ orderedSimplicialChainComplexMap R f := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, orderedSimplicialChainComplexOnι_f,
    orderedSimplicialChainComplexMap_f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  simp only [← Category.assoc]
  exact congrArg (· ≫ eqToHom (orderedSimplicialChainComplex_X R n).symm)
    (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

/-- For the identity of `K`, the chain map `C(M) ⟶ C(M')` is the inclusion. -/
theorem orderedSimplicialChainComplexOnMap_id_eq_inclusion {M' : PreAbstractSimplicialComplex ι}
    (h : M ≤ M') :
    orderedSimplicialChainComplexOnMap R _ (map_id_le K.toPreAbstractSimplicialComplex h) =
      orderedSimplicialChainComplexOnInclusion R h := by
  ext n : 1
  rw [orderedSimplicialChainComplexOnMap_f, orderedSimplicialChainComplexOnInclusion_f]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
  simp

/-- The identity of `K` induces the identity of `C(M)`. -/
@[simp]
theorem orderedSimplicialChainComplexOnMap_id
    (hM : M.map (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) ≤
      M) :
    orderedSimplicialChainComplexOnMap R _ hM = 𝟙 _ := by
  rw [orderedSimplicialChainComplexOnMap_id_eq_inclusion R le_rfl,
    orderedSimplicialChainComplexOnInclusion_refl]

/-- The chain map induced by a composite of simplicial maps is the composite of the induced chain
maps. -/
theorem orderedSimplicialChainComplexOnMap_comp
    (g : PreAbstractSimplicialComplex.SimplicialMap
      K'.toPreAbstractSimplicialComplex K''.toPreAbstractSimplicialComplex)
    (hM : M.map f ≤ M') (hM' : M'.map g ≤ M'')
    (hM'' : M.map (g.comp f) ≤ M'' := map_comp_le hM hM') :
    orderedSimplicialChainComplexOnMap R (g.comp f) hM'' =
      orderedSimplicialChainComplexOnMap R f hM ≫ orderedSimplicialChainComplexOnMap R g hM' := by
  ext n : 1
  exact ModuleCat.hom_ext (mapOn_comp f g n hM hM' hM'')

/-- The chain map of relative chains `C(M, L) ⟶ C(M', L')` induced by a simplicial map
`f : K → K'` with `M.map f ≤ M'` and `L.map f ≤ L'`. -/
def relativeOrderedSimplicialChainComplexSimplicialMap (hM : M.map f ≤ M') (hL : L.map f ≤ L') :
    relativeOrderedSimplicialChainComplex K R M L ⟶
      relativeOrderedSimplicialChainComplex K' R M' L' where
  f n := ModuleCat.ofHom (relativeMap f hM hL n)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [relativeOrderedSimplicialChainComplex_d, relativeOrderedSimplicialChainComplex_d]
    exact ModuleCat.hom_ext (relativeBoundary_comp_relativeMap f hM hL j)

/-- In degree `n` the chain map `C(M, L) ⟶ C(M', L')` is the induced map of relative chains. -/
theorem relativeOrderedSimplicialChainComplexSimplicialMap_f (hM : M.map f ≤ M')
    (hL : L.map f ≤ L') (n : ℕ) :
    (relativeOrderedSimplicialChainComplexSimplicialMap R f hM hL).f n =
      ModuleCat.ofHom (relativeMap f hM hL n) :=
  (rfl)

/-- The chain map `C(M, L) ⟶ C(M', L')` sends the class of a chain on `M` to the class of its
image under `f`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexSimplicialMap_f_mk (hM : M.map f ≤ M')
    (hL : L.map f ≤ L') (n : ℕ) (x : supportedOn K R M n) :
    (relativeOrderedSimplicialChainComplexSimplicialMap R f hM hL).f n
        (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (mapOn f hM n x) :=
  (rfl)

/-- The quotient maps commute with the chain maps induced by `f`. Not a `simp` lemma: its left
side does not determine `L` and `hL`. -/
@[reassoc]
theorem orderedSimplicialChainComplexOnMap_comp_π (hM : M.map f ≤ M') (hL : L.map f ≤ L') :
    orderedSimplicialChainComplexOnMap R f hM ≫ relativeOrderedSimplicialChainComplexπ R M' L' =
      relativeOrderedSimplicialChainComplexπ R M L ≫
        relativeOrderedSimplicialChainComplexSimplicialMap R f hM hL := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- For the identity of `K`, the chain map `C(M, L) ⟶ C(M', L')` is the map induced by the
inclusions. -/
theorem relativeOrderedSimplicialChainComplexSimplicialMap_id_eq_map
    {M' L' : PreAbstractSimplicialComplex ι} (hM' : M ≤ M') (hL' : L ≤ L') :
    relativeOrderedSimplicialChainComplexSimplicialMap R _
        (map_id_le K.toPreAbstractSimplicialComplex hM')
        (map_id_le K.toPreAbstractSimplicialComplex hL') =
      relativeOrderedSimplicialChainComplexMap R hM' hL' := by
  rw [← cancel_epi (relativeOrderedSimplicialChainComplexπ R M L),
    ← orderedSimplicialChainComplexOnMap_comp_π, ← orderedSimplicialChainComplexOnInclusion_comp_π,
    orderedSimplicialChainComplexOnMap_id_eq_inclusion R hM']

/-- The identity of `K` induces the identity of `C(M, L)`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexSimplicialMap_id
    (hM : M.map (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) ≤
      M)
    (hL : L.map (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) ≤
      L) :
    relativeOrderedSimplicialChainComplexSimplicialMap R _ hM hL = 𝟙 _ := by
  rw [relativeOrderedSimplicialChainComplexSimplicialMap_id_eq_map R le_rfl le_rfl,
    relativeOrderedSimplicialChainComplexMap_refl]

/-- The chain map of relative chains induced by a composite of simplicial maps is the composite
of the induced chain maps. -/
theorem relativeOrderedSimplicialChainComplexSimplicialMap_comp
    (g : PreAbstractSimplicialComplex.SimplicialMap
      K'.toPreAbstractSimplicialComplex K''.toPreAbstractSimplicialComplex)
    (hM : M.map f ≤ M') (hL : L.map f ≤ L') (hM' : M'.map g ≤ M'') (hL' : L'.map g ≤ L'')
    (hM'' : M.map (g.comp f) ≤ M'' := map_comp_le hM hM')
    (hL'' : L.map (g.comp f) ≤ L'' := map_comp_le hL hL') :
    relativeOrderedSimplicialChainComplexSimplicialMap R (g.comp f) hM'' hL'' =
      relativeOrderedSimplicialChainComplexSimplicialMap R f hM hL ≫
        relativeOrderedSimplicialChainComplexSimplicialMap R g hM' hL' := by
  ext n : 1
  exact ModuleCat.hom_ext (relativeMap_comp f g n hM hL hM' hL' hM'' hL'')

end SimplicialMap

end TauCeti

end
