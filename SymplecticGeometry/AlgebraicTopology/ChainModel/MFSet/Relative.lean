/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Topology.Category.TopPair
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom

/-!
# Relative chains of an MF-set on a pair of spaces

For an MF-set `Y`, a commutative ring `R` and a pair of spaces `P` (Mathlib's `TopPair`: a space
`P.fst` with an embedding `P.map` of a space `P.snd`), the relative chains of `Y` on `P`,
`SymplecticGeometry.MFSet.relChains`, are the cokernel of the map of chains
`Y.chains P.snd R ⟶ Y.chains P.fst R` induced by `P.map` [Pardon2016, §8.7.1]. A pair given by
a subset `A` of a space `X` is `TopPair.ofSubset A`.

The map induced by an injective continuous map `f : X → X'` is split injective in each degree:
over `ℤ`, the chains are a direct sum over the generators, a generator of `Y` on `X'` whose map
factors through `f` is the image of exactly one generator on `X`, and sending the summand of
such a generator back, and the other summands to zero, is a retraction
(`SymplecticGeometry.MFSet.intChainsRetraction`). A functor preserves split monomorphisms, so the
extension of scalars to `R` stays split injective. Since `P.map` is injective, the chains on
`P.snd`, on `P.fst` and the relative chains form a short exact sequence of complexes
(`SymplecticGeometry.MFSet.relChainsShortComplex_shortExact`).

The relative chains are functorial in maps of pairs (`SymplecticGeometry.MFSet.relChainsMap`)
and in morphisms of MF-sets (`SymplecticGeometry.MFSet.relChainsPushforward`), and these maps
commute with each other and with the maps of the short exact sequence: they come from morphisms
of short complexes (`SymplecticGeometry.MFSet.relChainsShortComplexMap`,
`SymplecticGeometry.MFSet.relChainsShortComplexPushforward`). By the five lemma, a morphism of
MF-sets that induces quasi-isomorphisms of the chains on both spaces of a pair induces one of the
relative chains (`SymplecticGeometry.MFSet.quasiIso_relChainsPushforward`).

The presentation as a cokernel follows that of the relative singular chains in Tau Ceti's
`TopPair.singularChainComplex` and Mathlib's `SSetPair.chainComplex`.

## Main definitions

* `SymplecticGeometry.MFSet.intChainsRetraction`: the retraction over `ℤ` of the map of chains
  induced by a continuous map, a left inverse when the map is injective.
* `SymplecticGeometry.MFSet.chainsPairMap`: the map of chains over `R` induced by the inclusion of
  a pair.
* `SymplecticGeometry.MFSet.relChains`: the relative chains of an MF-set on a pair.
* `SymplecticGeometry.MFSet.relChainsπ`: the projection from the chains on the space to the
  relative chains.
* `SymplecticGeometry.MFSet.relChainsShortComplex`: the short complex of chains of a pair.
* `SymplecticGeometry.MFSet.isColimitRelChainsCokernelCoforkX`: in each degree, the relative
  chains are the cokernel of the chains on the subspace.
* `SymplecticGeometry.MFSet.relChainsMap`, `SymplecticGeometry.MFSet.relChainsShortComplexMap`,
  `SymplecticGeometry.MFSet.relChainsFunctor`: functoriality in maps of pairs.
* `SymplecticGeometry.MFSet.relChainsPushforward`,
  `SymplecticGeometry.MFSet.relChainsShortComplexPushforward`,
  `SymplecticGeometry.MFSet.relChainsPushforwardFunctor`: functoriality in morphisms of MF-sets.
* `SymplecticGeometry.MFSet.relChainsPushforwardNatTrans`: the maps induced by a morphism of
  MF-sets, as a natural transformation of functors of the pair.

## Main results

* `SymplecticGeometry.MFSet.intChainsRetraction_comp_intChainsMap`: the retraction is a left
  inverse of the map of chains induced by an injective map.
* `SymplecticGeometry.MFSet.chainsMap_f_injective`: the map of chains over `R` induced by an
  injective map is injective in each degree.
* `SymplecticGeometry.MFSet.relChainsShortComplex_shortExact`: the short exact sequence of the
  chains of a pair.
* `SymplecticGeometry.MFSet.chainsMap_relChainsπ_eq_zero_of_fac`: the map of chains induced by a
  map that factors through the subspace of a pair vanishes in the relative chains.
* `SymplecticGeometry.MFSet.relChainsMap_id`, `SymplecticGeometry.MFSet.relChainsMap_comp`,
  `SymplecticGeometry.MFSet.relChainsPushforward_id`,
  `SymplecticGeometry.MFSet.relChainsPushforward_comp`,
  `SymplecticGeometry.MFSet.relChainsMap_comp_relChainsPushforward`: functoriality, and
  naturality of the maps induced by morphisms of MF-sets in maps of pairs.
* `SymplecticGeometry.MFSet.quasiIso_relChainsPushforward`: the five lemma for relative chains.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory Limits

namespace SymplecticGeometry

universe u v w

namespace MFSet

variable {Y : MFSet.{u}} {X X' : Type v} [TopologicalSpace X] [TopologicalSpace X']

/-! ### Split injectivity of the maps of chains induced by injective maps -/

namespace CellMapFamily

/-- A generator on `X` whose image under a continuous map `f : X → X'` is a generator `g` on
`X'`, given that the map of `g` factors through `f`: it has the index of `g`, and its map is a
chosen factorization, which is unique when `f` is injective.

The body is exposed and `implicit_reducible`, so that the cell of its index is the cell of the
index of `g` when implicit arguments are unified. -/
@[expose, implicit_reducible]
def preimage {n : ℕ} {f : C(X, X')} (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∈ Set.range f.comp) :
    (Y.cellMapFamily X).Generator n where
  idx := g.idx
  dim_top := g.dim_top
  val := hg.choose

/-- The generator `CellMapFamily.preimage g hg` has the index of `g`. -/
@[simp]
theorem preimage_idx {n : ℕ} {f : C(X, X')} (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∈ Set.range f.comp) : (preimage g hg).idx = g.idx :=
  (rfl)

/-- The map of the generator `CellMapFamily.preimage g hg`, followed by `f`, is the map of `g`. -/
-- The coercion is stated at `C(Y.cell (preimage g hg).idx, X)`, the form to which `simp` puts the
-- type `(Y.cellMapFamily X).obj (preimage g hg).idx` (see
-- `SymplecticGeometry.MFSet.cellMapFamily`), and the point is typed there too. Since `preimage`
-- is `implicit_reducible`, `simp` identifies that cell with the cell of `g.idx`, so
-- `simp only [apply_preimage_val_apply]` closes its own statement and also fires on
-- `f ((preimage g hg).val x)` as written, for `x : Y.cell g.idx`.
@[simp]
theorem apply_preimage_val_apply {n : ℕ} {f : C(X, X')} (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∈ Set.range f.comp) (x : Y.cell (preimage g hg).idx) :
    f (DFunLike.coe (F := C(Y.cell (preimage g hg).idx, X)) (preimage g hg).val x) = g.val x :=
  DFunLike.congr_fun hg.choose_spec x

example {n : ℕ} {f : C(X, X')} (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∈ Set.range f.comp) (x : Y.cell (preimage g hg).idx) :
    f (DFunLike.coe (F := C(Y.cell (preimage g hg).idx, X)) (preimage g hg).val x) = g.val x := by
  simp only [apply_preimage_val_apply]

example {n : ℕ} {f : C(X, X')} (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∈ Set.range f.comp) (x : Y.cell g.idx) : f ((preimage g hg).val x) = g.val x := by
  simp only [apply_preimage_val_apply]

example {n : ℕ} {f : C(X, X')} (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∈ Set.range f.comp) (x : Y.cell g.idx) : f ((preimage g hg).val x) = g.val x := by
  simp

/-- The map of the generator `CellMapFamily.preimage g hg`, followed by `f`, is the map of `g`, as
continuous maps. It also rewrites this composite inside a coercion written at `C(_, X')`, as after
`ContinuousMap.ext`. -/
@[simp]
theorem comp_preimage_val {n : ℕ} {f : C(X, X')} (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∈ Set.range f.comp) : f.comp (preimage g hg).val = g.val :=
  hg.choose_spec

example {n : ℕ} {f : C(X, X')} (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∈ Set.range f.comp) : f.comp (preimage g hg).val = g.val := by
  ext x
  simp

/-- The image under `f` of the generator `CellMapFamily.preimage g hg` is `g`. -/
@[simp]
theorem postcomp_preimage {n : ℕ} {f : C(X, X')} (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∈ Set.range f.comp) : postcomp f (preimage g hg) = g :=
  CellMapFamily.generator_ext ((postcomp_idx f _).trans (preimage_idx g hg)) fun x =>
    (apply_preimage_val_apply g hg x).trans <| congrArg g.val <|
      (eqToHom_apply_self _ x).symm

/-- The generator on `X` whose image under an injective map `f` is the image of a generator `g`
is `g`. -/
@[simp]
theorem preimage_postcomp {n : ℕ} {f : C(X, X')} (hf : Function.Injective f)
    (g : (Y.cellMapFamily X).Generator n) (hg : (postcomp f g).val ∈ Set.range f.comp) :
    preimage (postcomp f g) hg = g :=
  CellMapFamily.generator_ext ((preimage_idx _ hg).trans (postcomp_idx f g)) fun x =>
    (hf (apply_preimage_val_apply _ hg x)).trans <| congrArg g.val <|
      (eqToHom_apply_self _ x).symm

end CellMapFamily

open scoped Classical in
/-- The **retraction of the map of chains induced by a continuous map** `f : X → X'`, in degree `n`:
it sends the summand of a generator on `X'` whose map factors through `f` identically to the summand
of the generator `CellMapFamily.preimage` on `X`, and the other summands to zero. It is a left
inverse of the map of chains when `f` is injective
(`SymplecticGeometry.MFSet.intChainsRetraction_comp_intChainsMap`). -/
def intChainsRetraction (f : C(X, X')) (n : ℕ) : (Y.cellMapFamily X').intChains n →ₗ[ℤ]
    (Y.cellMapFamily X).intChains n :=
  Family.intChainsLift fun g =>
    if hg : g.val ∈ Set.range f.comp then Family.intChainsLof (CellMapFamily.preimage g hg) else 0

/-- The retraction on the summand of a generator whose map factors through `f`. -/
@[simp]
theorem intChainsRetraction_intChainsLof {f : C(X, X')} {n : ℕ}
    (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∈ Set.range f.comp) (z : (Y.cell g.idx).orientation ⊤) :
    intChainsRetraction f n (Family.intChainsLof g z) =
      Family.intChainsLof (CellMapFamily.preimage g hg) z := by
  classical
  rw [intChainsRetraction, Family.intChainsLift_intChainsLof]
  -- `rw [dite_eq_left hg]` fails: the type of the branch depends on `hg` through the
  -- non-reducible `CellMapFamily.preimage`, so the motive is not type-correct for `rw`.
  exact DFunLike.congr_fun
      (dite_eq_left (α := (Y.cell g.idx).orientation ⊤ →ₗ[ℤ] (Y.cellMapFamily X).intChains n)
    (t := fun hg => Family.intChainsLof (CellMapFamily.preimage g hg)) hg) z

/-- The retraction vanishes on the summand of a generator whose map does not factor through
`f`. -/
@[simp]
theorem intChainsRetraction_intChainsLof_of_notMem {f : C(X, X')} {n : ℕ}
    (g : (Y.cellMapFamily X').Generator n)
    (hg : g.val ∉ Set.range f.comp) (z : (Y.cell g.idx).orientation ⊤) :
    intChainsRetraction f n (Family.intChainsLof g z) = 0 := by
  classical
  rw [intChainsRetraction, Family.intChainsLift_intChainsLof]
  -- `rw [dite_eq_right hg]` fails: the type of the branch depends on `hg` through the
  -- non-reducible `CellMapFamily.preimage`, so the motive is not type-correct for `rw`.
  exact (LinearMap.congr_fun (dite_eq_right hg) z).trans (by simp)

/-- The retraction is a left inverse of the map of chains induced by an injective map. -/
theorem intChainsRetraction_comp_intChainsMap {f : C(X, X')} (hf : Function.Injective f)
    (n : ℕ) : intChainsRetraction f n ∘ₗ Y.intChainsMap f n = LinearMap.id :=
  Family.intChains_hom_ext (M := (Y.cellMapFamily X).intChains n) fun g => LinearMap.ext fun z => by
    have hg : (CellMapFamily.postcomp f g).val ∈ Set.range f.comp := ⟨g.val, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, intChainsMap_intChainsLof,
      intChainsRetraction_intChainsLof _ hg, LinearMap.id_comp]
    -- The generator `CellMapFamily.preimage (CellMapFamily.postcomp f g) hg` is `g`
    -- (`preimage_postcomp`), with the same index, so the summands agree.
    exact Family.intChainsLof_congr (CellMapFamily.preimage_postcomp hf g hg) HEq.rfl

/-- The map of chains over `ℤ` induced by an injective map is injective. -/
theorem intChainsMap_injective {f : C(X, X')} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (Y.intChainsMap f n) :=
  Function.LeftInverse.injective (g := intChainsRetraction f n)
    (LinearMap.congr_fun (intChainsRetraction_comp_intChainsMap hf n))

section Chains
variable {R : Type w} [CommRing R]

variable (R) in
/-- The map of chains over `R` induced by an injective map is a split monomorphism in each
degree. -/
theorem isSplitMono_chainsMap_f {f : C(X, X')} (hf : Function.Injective f) (n : ℕ) :
    IsSplitMono ((chainsMap (Y := Y) R f).f n) := by
  have : IsSplitMono ((Y.intChainComplexMap f).f n) := by
    refine IsSplitMono.mk' ⟨ModuleCat.ofHom (intChainsRetraction f n), ?_⟩
    rw [intChainComplexMap_f]
    exact ModuleCat.hom_ext (intChainsRetraction_comp_intChainsMap hf n)
  rw [chainsMap_eq_map, Functor.mapHomologicalComplex_map_f]
  exact IsSplitMono.mk' (this.exists_splitMono.some.map _)

variable (R) in
/-- The map of chains over `R` induced by an injective map is injective in each degree. -/
theorem chainsMap_f_injective {f : C(X, X')} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((chainsMap (Y := Y) R f).f n).hom := by
  have := isSplitMono_chainsMap_f (Y := Y) R hf n
  exact (ModuleCat.mono_iff_injective _).mp (IsSplitMono.mono _)

end Chains

/-! ### Relative chains -/

section Relative

variable (Y) (P : TopPair.{v}) (R : Type w) [CommRing R]

/-- The map of chains over `R` from the subspace of a pair to the space, induced by the
inclusion of the pair. -/
abbrev chainsPairMap : Y.chains P.snd R ⟶ Y.chains P.fst R :=
  chainsMap R P.map.hom

/-- The map of chains induced by the inclusion of a pair is a split monomorphism in each degree.
-/
instance isSplitMono_chainsPairMap_f (n : ℕ) : IsSplitMono ((Y.chainsPairMap P R).f n) :=
  isSplitMono_chainsMap_f R P.isEmbedding_map.injective n

/-- The map of chains induced by the inclusion of a pair is injective in each degree. -/
theorem chainsPairMap_f_injective (n : ℕ) :
    Function.Injective ((Y.chainsPairMap P R).f n).hom :=
  chainsMap_f_injective R P.isEmbedding_map.injective n

/-- The map of chains induced by the inclusion of a pair is a monomorphism of complexes. -/
instance mono_chainsPairMap : Mono (Y.chainsPairMap P R) :=
  HomologicalComplex.mono_of_mono_f _ fun _ => inferInstance

/-- The **relative chains** over `R` of an MF-set `Y` on a pair `P`: the cokernel of the map of
chains from the subspace to the space. -/
def relChains : ChainComplex (ModuleCat.{max u v w} R) ℕ :=
  cokernel (Y.chainsPairMap P R)

/-- `SymplecticGeometry.MFSet.relChains` is the cokernel of the map of chains induced by the
inclusion of the pair. -/
theorem relChains_def : Y.relChains P R = cokernel (Y.chainsPairMap P R) :=
  (rfl)

/-- The projection from the chains on the space of a pair to the relative chains. -/
def relChainsπ : Y.chains P.fst R ⟶ Y.relChains P R :=
  cokernel.π (Y.chainsPairMap P R)

/-- The projection to the relative chains is an epimorphism. -/
instance epi_relChainsπ : Epi (Y.relChainsπ P R) :=
  inferInstanceAs (Epi (cokernel.π (Y.chainsPairMap P R)))

/-- The composite of the map of chains induced by the inclusion of a pair and the projection to
the relative chains vanishes. -/
@[reassoc (attr := simp)]
theorem chainsPairMap_relChainsπ : Y.chainsPairMap P R ≫ Y.relChainsπ P R = 0 :=
  cokernel.condition _

/-- The map of chains induced by a continuous map into the space of a pair that factors through
the subspace vanishes after the projection to the relative chains. -/
theorem chainsMap_relChainsπ_eq_zero_of_fac {Z : Type v} [TopologicalSpace Z] {f : C(Z, P.fst)}
    (g : C(Z, P.snd)) (hg : P.map.hom.comp g = f) :
    chainsMap (Y := Y) R f ≫ Y.relChainsπ P R = 0 := by
  rw [← hg, chainsMap_comp, Category.assoc, chainsPairMap_relChainsπ, comp_zero]

/-- The projection to the relative chains is a cokernel of the map of chains induced by the
inclusion of the pair. -/
def isColimitRelChainsCokernelCofork :
    IsColimit (CokernelCofork.ofπ _ (Y.chainsPairMap_relChainsπ P R)) :=
  cokernelIsCokernel _

/-- In each degree, the composite of the map of chains induced by the inclusion of a pair and the
projection to the relative chains vanishes. -/
@[reassoc]
theorem chainsPairMap_f_relChainsπ_f (i : ℕ) :
    (Y.chainsPairMap P R).f i ≫ (Y.relChainsπ P R).f i = 0 := by
  rw [← HomologicalComplex.comp_f, chainsPairMap_relChainsπ, HomologicalComplex.zero_f]

/-- In each degree, the projection to the relative chains is a cokernel of the map of chains
induced by the inclusion of the pair: cokernels of complexes are computed degreewise. -/
def isColimitRelChainsCokernelCoforkX (i : ℕ) :
    IsColimit (CokernelCofork.ofπ _ (Y.chainsPairMap_f_relChainsπ_f P R i)) :=
  CokernelCofork.mapIsColimit _ (Y.isColimitRelChainsCokernelCofork P R)
    (HomologicalComplex.eval _ _ i)

/-- The **short complex of chains of a pair**: the chains on the subspace, on the space, and the
relative chains. -/
@[expose, simps]
def relChainsShortComplex : ShortComplex (ChainComplex (ModuleCat.{max u v w} R) ℕ) :=
  ShortComplex.mk _ _ (Y.chainsPairMap_relChainsπ P R)

/-- The chains of a pair form a **short exact sequence of complexes**. -/
theorem relChainsShortComplex_shortExact : (Y.relChainsShortComplex P R).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (Y.isColimitRelChainsCokernelCofork P R)
  mono_f := Y.mono_chainsPairMap P R
  epi_g := inferInstanceAs (Epi (Y.relChainsπ P R))

/-! ### Functoriality in maps of pairs -/

variable {P} {P' P'' : TopPair.{v}}

/-- The maps of chains induced by a map of pairs commute with the maps induced by the inclusions
of the pairs. -/
@[reassoc]
theorem chainsMap_snd_comp_chainsPairMap (φ : P ⟶ P') :
    chainsMap R (TopPair.Hom.snd φ).hom ≫ Y.chainsPairMap P' R =
      Y.chainsPairMap P R ≫ chainsMap R (TopPair.Hom.fst φ).hom := by
  rw [chainsPairMap, chainsPairMap, ← chainsMap_comp, ← chainsMap_comp]
  exact congrArg (chainsMap R ·) (congrArg TopCat.Hom.hom (TopPair.Hom.w φ))

/-- The map of relative chains induced by a map of pairs `φ : P ⟶ P'`. -/
def relChainsMap (φ : P ⟶ P') : Y.relChains P R ⟶ Y.relChains P' R :=
  cokernel.map _ _ _ _ (Y.chainsMap_snd_comp_chainsPairMap R φ)

/-- The map of relative chains induced by a map of pairs is induced by the map of the chains on
the spaces. -/
@[reassoc (attr := simp)]
theorem relChainsπ_relChainsMap (φ : P ⟶ P') :
    Y.relChainsπ P R ≫ Y.relChainsMap R φ =
      chainsMap R (TopPair.Hom.fst φ).hom ≫ Y.relChainsπ P' R :=
  cokernel.π_desc _ _ _

/-- Two maps out of the relative chains agree when they agree after the projection from the
chains on the space. -/
@[ext]
theorem relChains_hom_ext {K : ChainComplex (ModuleCat.{max u v w} R) ℕ}
    {α β : Y.relChains P R ⟶ K} (h : Y.relChainsπ P R ≫ α = Y.relChainsπ P R ≫ β) : α = β :=
  coequalizer.hom_ext h

/-- The map of relative chains induced by the identity is the identity. -/
@[simp]
theorem relChainsMap_id : Y.relChainsMap R (𝟙 P) = 𝟙 _ := by
  ext1
  simp

/-- The map of relative chains induced by a composite is the composite of the maps. -/
theorem relChainsMap_comp (φ : P ⟶ P') (ψ : P' ⟶ P'') :
    Y.relChainsMap R (φ ≫ ψ) = Y.relChainsMap R φ ≫ Y.relChainsMap R ψ := by
  ext1
  simp [chainsMap_comp]

/-- The morphism of short complexes of chains induced by a map of pairs. -/
@[expose, simps]
def relChainsShortComplexMap (φ : P ⟶ P') :
    Y.relChainsShortComplex P R ⟶ Y.relChainsShortComplex P' R where
  τ₁ := chainsMap R (TopPair.Hom.snd φ).hom
  τ₂ := chainsMap R (TopPair.Hom.fst φ).hom
  τ₃ := Y.relChainsMap R φ
  comm₁₂ := Y.chainsMap_snd_comp_chainsPairMap R φ
  comm₂₃ := (Y.relChainsπ_relChainsMap R φ).symm

/-- The **relative chains over `R` as a functor of the pair**. -/
@[expose, simps]
def relChainsFunctor : TopPair.{v} ⥤ ChainComplex (ModuleCat.{max u v w} R) ℕ where
  obj P := Y.relChains P R
  map φ := Y.relChainsMap R φ
  map_id _ := Y.relChainsMap_id R
  map_comp φ ψ := Y.relChainsMap_comp R φ ψ

/-! ### Functoriality in morphisms of MF-sets -/

variable {Y} {Z W : MFSet.{u}}

variable (P) in
/-- The map of relative chains on a pair induced by a morphism of MF-sets `f : Y ⟶ Z`. -/
def relChainsPushforward (f : Y ⟶ Z) : Y.relChains P R ⟶ Z.relChains P R :=
  cokernel.map _ _ _ _ (chainsMap_comp_chainsPushforward R f P.map.hom).symm

variable (P) in
/-- The map of relative chains induced by a morphism of MF-sets is induced by the map of the
chains on the space. -/
@[reassoc (attr := simp)]
theorem relChainsπ_relChainsPushforward (f : Y ⟶ Z) :
    Y.relChainsπ P R ≫ relChainsPushforward P R f =
      chainsPushforward P.fst R f ≫ Z.relChainsπ P R :=
  cokernel.π_desc _ _ _

variable (Y P) in
/-- The map of relative chains induced by the identity of an MF-set is the identity. -/
@[simp]
theorem relChainsPushforward_id : relChainsPushforward P R (𝟙 Y) = 𝟙 _ := by
  ext1
  rw [relChainsπ_relChainsPushforward, chainsPushforward_id, Category.id_comp, Category.comp_id]

variable (P) in
/-- The map of relative chains induced by a composite of morphisms of MF-sets is the composite of
the maps. -/
theorem relChainsPushforward_comp (f : Y ⟶ Z) (f' : Z ⟶ W) :
    relChainsPushforward P R (f ≫ f') =
      relChainsPushforward P R f ≫ relChainsPushforward P R f' := by
  ext1
  rw [relChainsπ_relChainsPushforward, relChainsπ_relChainsPushforward_assoc,
    relChainsπ_relChainsPushforward, chainsPushforward_comp, Category.assoc]

/-- **Naturality in the pair**: the maps of relative chains induced by a morphism of MF-sets
commute with the maps induced by maps of pairs. -/
@[reassoc]
theorem relChainsMap_comp_relChainsPushforward (f : Y ⟶ Z) (φ : P ⟶ P') :
    Y.relChainsMap R φ ≫ relChainsPushforward P' R f =
      relChainsPushforward P R f ≫ Z.relChainsMap R φ := by
  ext1
  rw [relChainsπ_relChainsMap_assoc, relChainsπ_relChainsPushforward,
    relChainsπ_relChainsPushforward_assoc, relChainsπ_relChainsMap, ← Category.assoc,
    ← Category.assoc, chainsMap_comp_chainsPushforward]

variable (P) in
/-- The morphism of short complexes of chains of a pair induced by a morphism of MF-sets. -/
@[expose, simps]
def relChainsShortComplexPushforward (f : Y ⟶ Z) :
    Y.relChainsShortComplex P R ⟶ Z.relChainsShortComplex P R where
  τ₁ := chainsPushforward P.snd R f
  τ₂ := chainsPushforward P.fst R f
  τ₃ := relChainsPushforward P R f
  comm₁₂ := (chainsMap_comp_chainsPushforward R f P.map.hom).symm
  comm₂₃ := (relChainsπ_relChainsPushforward P R f).symm

variable (P) in
/-- **Five lemma for relative chains**: if a morphism of MF-sets `f : Y ⟶ Z` induces
quasi-isomorphisms of the chains on both spaces of a pair `P`, then it induces a quasi-isomorphism
of the relative chains on `P`. This is Mathlib's `HomologicalComplex.HomologySequence.quasiIso_τ₃`
applied to `SymplecticGeometry.MFSet.relChainsShortComplexPushforward`. -/
theorem quasiIso_relChainsPushforward (f : Y ⟶ Z) [QuasiIso (chainsPushforward P.fst R f)]
    [QuasiIso (chainsPushforward P.snd R f)] : QuasiIso (relChainsPushforward P R f) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (relChainsShortComplexPushforward P R f)
    (Y.relChainsShortComplex_shortExact P R) (Z.relChainsShortComplex_shortExact P R) ‹_› ‹_›

variable (P) in
/-- The **relative chains over `R` on a pair, as a functor of the MF-set**: it sends an MF-set
`Y` to `Y.relChains P R`, and a morphism of MF-sets `f` to
`SymplecticGeometry.MFSet.relChainsPushforward P R f`. -/
@[expose, simps]
def relChainsPushforwardFunctor : MFSet.{u} ⥤ ChainComplex (ModuleCat.{max u v w} R) ℕ where
  obj Y := Y.relChains P R
  map f := relChainsPushforward P R f
  map_id Y := relChainsPushforward_id Y P R
  map_comp f f' := relChainsPushforward_comp P R f f'

/-- The maps of relative chains induced by a morphism of MF-sets `f : Y ⟶ Z`, as a natural
transformation of functors of the pair (`SymplecticGeometry.MFSet.relChainsFunctor`): its
component at `P` is `SymplecticGeometry.MFSet.relChainsPushforward P R f`. -/
@[expose, simps]
def relChainsPushforwardNatTrans (f : Y ⟶ Z) :
    (Y.relChainsFunctor R : TopPair.{v} ⥤ _) ⟶ Z.relChainsFunctor R where
  app P := relChainsPushforward P R f
  naturality _ _ φ := relChainsMap_comp_relChainsPushforward R f φ

end Relative

end MFSet

end SymplecticGeometry

end
