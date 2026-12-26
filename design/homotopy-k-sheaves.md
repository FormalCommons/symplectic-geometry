# Homotopy K-sheaves

This is the detailed design of part 67 of `DESIGN.md`, *Homotopy K-sheaves*.
It covers four items of #17329:

- *Cohomology of a pure homotopy sheaf* (`4CXYN`, `JWDR3@1`): Pardon
  [Pardon2016], Lemma A.5.3, Proposition A.5.4 and Corollary A.4.19;
- *Poincaré–Lefschetz duality for closed subsets* (`97HF4`, `7GXWP@1`):
  Pardon, Lemmas A.6.3 and A.6.4;
- *Homotopy colimit over a finite partially ordered set* (`9J86N`,
  `6DBAK@1`): Pardon, Definitions A.7.1, A.7.2 and A.7.5;
- *Gluing pure homotopy sheaves* (`R4NBB`, `TX7RC@1`): Pardon, Lemmas
  A.7.3, A.7.4, A.8.1 and A.8.2.

The numbering is that of the published version of [Pardon2016]. The
arXiv version 4 (arXiv:1309.2370) has the same numbers except in §A.6,
where its counter runs one lower: the two results of §A.6 cited here,
A.6.3 and A.6.4, are Lemmas A.6.2 and A.6.3 there.

All statements about Tau Ceti and Mathlib below were checked, when they
were written, against the versions then pinned: at first Tau Ceti
`ee9a02b7a01f` and the Mathlib it pins. Tau Ceti paths are relative to `.lake/packages/TauCeti/TauCeti/`,
and paths of new files are under `SymplecticGeometry/`.

## What Tau Ceti already has

Tau Ceti formalizes most of Pardon's Appendix A. The part reuses all of it
and repeats none of it.

- **K-presheaves, homotopy K-sheaves, purity.** K-presheaves are Mathlib's
  `TopCat.KPresheaf`. A homotopy K-sheaf is
  `TopCat.KPresheaf.IsHomotopyKSheaf` (`Topology/Sheaves/KSheaf/Homotopy.lean`)
  for K-presheaves of `CochainComplex C ℤ`, with `C` abelian; its third
  axiom takes the colimit over the compact neighbourhoods of `K`, which on
  a locally compact Hausdorff space are cofinal with the closures of the
  relatively compact open neighbourhoods of the plan's definition (`034B1`).
  A pure homotopy K-sheaf is `TopCat.KPresheaf.IsPure`
  (`Topology/Sheaves/KSheaf/Pure/Basic.lean`), with the fields
  `exactAt_singleton` and `locallyBoundedBelow`
  (`TopCat.KPresheaf.LocallyBoundedBelow`, `KSheaf/StalkwiseVanishing.lean`).
  These are the plan's conditions.
- **Čech cohomology.** The compact-cover Čech cohomology of a K-presheaf
  and the Čech hypercohomology of a K-presheaf of complexes, on a compact
  Hausdorff space, are `TauCeti.Topology.compactCoverCechCohomology X A n`
  (`n : ℕ`) and `TauCeti.Topology.compactCoverCechHypercohomology X A n`
  (`n : ℤ`) (`KSheaf/Cech/Basic.lean`): Pardon's Definition A.4.10 and the
  plan's (`034B1`). Global sections compute the hypercohomology of a
  K-presheaf with the first two homotopy axioms
  (`TopCat.KPresheaf.isIso_compactCoverCechHypercohomologyAugmentation`,
  Pardon A.4.14), and it is unchanged by a map of bounded-below
  K-presheaves whose stalk maps are all quasi-isomorphisms
  (`TopCat.KPresheaf.isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton`,
  Pardon A.4.18).
- **Čech cohomology of sheaves.** For a presheaf `P` on a compact
  Hausdorff space, `TopCat.Presheaf.compactCoverCechCohomologyIso`
  (`KSheaf/OpenCoverCech/Basic.lean`, Pardon A.4.11) identifies the
  compact-cover Čech cohomology of `P.toKPresheaf` with Tau Ceti's
  open-cover Čech cohomology `TauCeti.Topology.cechCohomology` of `P`. So
  the comparison that `DESIGN.md` leaves to this part where a statement
  needs it already exists, and this part adds none.
- **The first, second and fourth statements of `4CXYN`.**
  `TopCat.KPresheaf.IsPure.exactAt_of_neg` and
  `TopCat.KPresheaf.IsPure.isKSheaf_homology_zero` (Lemma A.5.3);
  `TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`
  (`Pure/Cech.lean`, Proposition A.5.4 for one sheaf); and
  `TopCat.KPresheaf.forall_quasiIso_app_iff_forall_quasiIso_app_singleton`
  with `quasiIso_app_of_isPure` (`KSheaf/QuasiIso.lean`, Corollary A.4.19).
- **Interval diagrams.** `TauCeti.IntervalDiagram S C` is
  `(NonemptyInterval S)ᵒᵖ ⥤ C`, Pardon's homotopy diagrams. The flag
  complex `IntervalDiagram.flagComplex`, with `flagComplexι`,
  `flagComplexι_d`, `flagComplexDesc`, `isColimitFlagComplexCofan`,
  `flagComplexMap` and `flagComplexFunctor`, works in any preadditive
  category with coproducts. The total `IntervalDiagram.total`, its map
  `totalMap`, `quasiIso_totalMap` (A.7.4), `vertexι`, `quasiIso_vertexι` and
  `quasiIso_vertexι_top` (A.7.3) are for values in `ChainComplex D ℕ` only
  (`Algebra/Homology/OrderedCech/IntervalDiagram.lean`).
- **K-presheaves of interval diagrams.** `KSheaf/IntervalDiagram.lean` and
  `KSheaf/Pure/Gluing.lean` prove A.8.1 and the purity half of A.8.2
  for K-presheaves of `IntervalDiagram S (ChainComplex C ℕ)` read in
  cochain degrees `N - •`:
  `TopCat.KPresheaf.isHomotopyKSheaf_comp_intervalDiagramTotalFunctor_comp_extendFunctor`,
  `isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff` and
  `isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_inter_subset_sup`.
  `TopCat.KPresheaf.intervalDiagramTotal` takes ℤ-graded values but
  truncates them.
- **Totals of K-presheaves of bicomplexes.**
  `TopCat.KPresheaf.isHomotopyKSheaf_totalComplex` (`KSheaf/Total.lean`,
  A.2.11): the total complex of a K-presheaf of
  `HomologicalComplex₂ C (up ℤ) (up ℤ)` with finitely many nonzero
  columns, each a homotopy K-sheaf, is a homotopy K-sheaf.
  `isHomotopyKSheaf_of_isColimit_cofan` (`KSheaf/ShortExact.lean`) does
  finite coproducts.
- **Local chains.** `TauCeti.localChainKPresheaf R Z p`
  (`AlgebraicTopology/Singular/LocalHomology/HomotopyKSheaf.lean`) is
  `K ↦ C_(p - •)(M, M ∖ Z K)` for a monotone `Z : Compacts X →o Set M`;
  `isHomotopyKSheaf_localChainKPresheaf` (A.6.3) gives its homotopy
  axioms. `isPure_localChainKPresheaf_coe` and
  `isPure_localChainKPresheaf_coe_halfSpace` (`LocalHomology/PureKSheaf.lean`)
  give purity on manifolds without and with boundary, the latter for
  charts in a half-space `{x : E | 0 ≤ f x}`. Their cohomology in degree
  `0` is `localHomologyKPresheaf`, a K-sheaf
  (`isKSheaf_localHomologyKPresheaf_halfSpace`); Tau Ceti does not
  identify it with an orientation sheaf on a manifold with boundary.
- **Sheaves.** Extension by zero along an open subset is
  `TopologicalSpace.Opens.extendByZero`, left adjoint to `sheafRestrict`
  (`Topology/Sheaves/ExtensionByZero.lean`), with its stalks
  (`extendByZeroCompStalkFunctorIso`). Sheaves and K-sheaves agree through
  `TopCat.Presheaf.toKPresheaf` and `TopCat.KPresheaf.toPresheaf`
  (`KSheaf/Equivalence.lean`).
- **Bicomplexes.** `HomologicalComplex₂.hasTotal_of_isZero_X`,
  `HomologicalComplex₂.quasiIso_total_map_of_finite_antidiagonals`,
  `ObjectProperty.prop_totalComplex`, `Homotopy.totalMap`,
  `CategoryTheory.Functor.orderedCechHomotopyEquivOfVertex` and
  `totalExtendShift₂Iso` (`Algebra/Homology/TotalComplex/`,
  `Algebra/Homology/OrderedCech/`).

## Conventions

- **Coefficients.** The algebra files work in a preadditive category `D`
  with finite coproducts, abelian for the statements about cohomology;
  the products use `ModuleCat R`, `R` commutative, with Mathlib's tensor
  product of complexes (`Mathlib/Algebra/Homology/Monoidal.lean`). The
  sheaf files use `ModuleCat R`, `R` a ring, as Tau Ceti's purity results
  do.
- **Gradings.** Complexes are `CochainComplex D ℤ`. A flag
  `s₀ < ⋯ < sₚ` of `S` sits in column `-p`, so its value
  `A[s₀, sₚ]^(n + p)` lies in total degree `n`, as in `6DBAK@1`.
- **Signs.** The homotopy colimit is the total complex, in Mathlib's sign
  convention for `ComplexShape.up ℤ`, of the flag complex placed in the
  columns `-p`. On a flag with `p + 1` vertices the differential is the
  alternating deletion sum plus `(-1)^p` times the internal differential,
  which is Tau Ceti's sign for `IntervalDiagram.total`. The plan only asks
  for the signs of a total complex, so this needs no entry in `ERRATA.md`.

## Files

Seven files, in the order of the issues below. The first three are
algebra and depend on nothing in the library.

### `Algebra/Homology/OrderedCech/IntervalDiagram/Cochain.lean`

The homotopy colimit of an interval diagram of ℤ-graded complexes over a
finite poset. Variables: `{S : Type w} [PartialOrder S] [Finite S]`,
`{D : Type u} [Category.{v} D] [Preadditive D] [HasCoproducts.{w} D]`.

- `TauCeti.IntervalDiagram.flagBicomplex (A : IntervalDiagram S (CochainComplex D ℤ)) :
  HomologicalComplex₂ D (up ℤ) (up ℤ)`: Tau Ceti's `flagComplex A`, a
  chain complex of cochain complexes indexed by `ℕ`, extended to the
  columns `-p` along `(ComplexShape.embeddingUpIntLE 0).extendFunctor`.
  Its columns vanish outside `[-(Nat.card S - 1), 0]`
  (`isZero_flagBicomplex_X`), since a flag has at most `Nat.card S`
  vertices; so `instance : (flagBicomplex A).HasTotal (up ℤ)` by
  `hasTotal_of_isZero_X`.
- `TauCeti.IntervalDiagram.hocolim A : CochainComplex D ℤ`, the total
  complex of `flagBicomplex A` (Pardon, Definition A.7.2). API:
  - `hocolimι A hs hp n q h : A[s₀, sₚ].X q ⟶ (hocolim A).X n` for a flag
    `hs : IsFlag s` with `hp : #s = p + 1` and `h : n + p = q`, from `flagComplexι` and
    `HomologicalComplex₂.ιTotal`; `hocolim_hom_ext`, and `hocolimDesc`
    with `hocolimι_hocolimDesc`;
  - `hocolimι_d`: the differential on a summand, the alternating sum of
    the deletions through `flagRestrict` plus `(-1)^p` times
    `(A.obj _).d`;
  - `hocolimMap (α : A ⟶ B)`, `hocolimι_hocolimMap`, `hocolimMap_id`,
    `hocolimMap_comp`, `hocolimMap_zero`, and the functor
    `hocolimFunctor S D : IntervalDiagram S (CochainComplex D ℤ) ⥤ CochainComplex D ℤ`
    with `PreservesZeroMorphisms`;
  - `vertexHocolimι A m : A.obj (op (NonemptyInterval.pure m)) ⟶ hocolim A`,
    the summand of the one-vertex flag, with `vertexHocolimι_f` and
    `vertexHocolimι_hocolimMap`.
- `TauCeti.IntervalDiagram.quasiIso_hocolimMap [Abelian D] (α : A ⟶ B)
  [∀ I, QuasiIso (α.app I)] : QuasiIso (hocolimMap α)`: Pardon,
  Lemma A.7.4. Each column of `flagBicomplex` is a finite coproduct, so
  `α` is a quasi-isomorphism on each column
  (`HomologicalComplex.quasiIso_of_isColimit_cofan` with
  `isColimitFlagComplexCofan`), and
  `quasiIso_total_map_of_finite_antidiagonals` concludes. The step is the
  one of Tau Ceti's `quasiIso_flagComplexMap_f` for another value
  category; the module docstring credits it.
- `TauCeti.IntervalDiagram.quasiIso_vertexHocolimι [Abelian D]
  (hT : T.OrdConnected) (hm : IsGreatest T m) (hA₀ : …) (hA : …)`: the
  relative form, with the hypotheses of Tau Ceti's `quasiIso_vertexι`
  (acyclic on the intervals not contained in `T`, quasi-isomorphisms on
  the arrows that shrink an interval of `T` at its upper end), and
  `quasiIso_vertexHocolimι_top [OrderTop S]`, Pardon's Lemma A.7.3. The
  proof reduces to Tau Ceti's `quasiIso_vertexι` rather than repeating
  it (its cone diagram is `private`). The canonical truncation
  `(embeddingUpIntLE N).truncLEFunctor` keeps the hypotheses, since it
  preserves acyclicity and quasi-isomorphisms, and makes every value
  the extension of a chain complex indexed by `ℕ`, so `hocolimExtendIso`
  carries Tau Ceti's theorem to the truncated diagram. The inclusion of
  the truncated diagram changes `hocolim` only in degrees above
  `N - Nat.card S`, so it is an isomorphism on cohomology in each degree
  for `N` large, compatibly with the vertex maps
  (`vertexHocolimι_hocolimMap`). Tau Ceti's `IsColimit.totalComplex`
  gives the same comparison as a colimit over `N` if that is shorter.
- `TauCeti.IntervalDiagram.hocolimExtendIso (A : IntervalDiagram S (ChainComplex D ℕ)) (N : ℤ) :
  hocolim (A ⋙ (embeddingUpIntLE N).extendFunctor D) ≅
  ((embeddingUpIntLE N).extendFunctor D).obj A.total`, natural in `A`
  (`hocolimExtendIso_hom_naturality`), with
  `vertexHocolimι_hocolimExtendIso_hom` relating the two vertex maps:
  the agreement with Tau Ceti's total in the bounded case, from the
  library's `HomologicalComplex₂.totalExtendIso`
  (`Algebra/Homology/TotalComplex/Extend.lean`). Finiteness of `S` is used only where `6DBAK@1`
  uses it, for the existence of the total.

Names avoid Tau Ceti's `total`, `totalMap`, `totalFunctor`, `vertexι` and
`TopCat.KPresheaf.intervalDiagramTotal`.

### `Algebra/Homology/OrderedCech/IntervalDiagram/Product/Basic.lean`

The product of homotopy colimits (Pardon, Definition A.7.5), in
`ModuleCat R`, `R` commutative, with `S`, `T`, `U` finite posets.

- `TauCeti.IntervalDiagram.tensor (A : IntervalDiagram S D) (B : IntervalDiagram T D) :
  IntervalDiagram (S × T) D` for any monoidal category `D`, here
  `CochainComplex (ModuleCat R) ℤ`, notation-free,
  with value `A[s, s'] ⊗ B[t, t']` on the interval
  `[(s, t), (s', t')]` (`tensor_obj`, `tensor_map`), built from the
  order isomorphism of the intervals of `S × T` with pairs of intervals
  (`NonemptyInterval.prodEquiv`, in `Order/Interval/Basic.lean`);
  functorial in `A` and `B` (`tensorMap`).
- `TauCeti.IntervalDiagram.hocolimTensor A B :
  hocolim A ⊗ hocolim B ⟶ hocolim (tensor A B)`: on the summand of a
  flag `σ` of `S` with `p + 1` vertices and a flag `τ` of `T` with
  `q + 1` vertices, the signed sum over the `(p, q)`-shuffles of the
  staircase flags of `S × T` from `(s₀, t₀)` to `(sₚ, t_q)`, each with
  the identity of `A[s₀, sₚ] ⊗ B[t₀, t_q]`. The staircase flags are the
  simplices into which Pardon subdivides a product of two simplices.
  Shuffles are Tau Ceti's (`GroupTheory/Perm/Shuffle.lean`) if they fit,
  and the sign is that of the Eilenberg–Zilber shuffle map.
  - `ι_hocolimTensor`: its value on a summand;
  - `hocolimTensor_naturality` in `A` and `B`;
  - `hocolimTensor_assoc`, in `IntervalDiagram/Product/Assoc.lean`:
    associativity, the two maps
    `(hocolim A ⊗ hocolim B) ⊗ hocolim C ⟶ hocolim (tensor A (tensor B C))`,
    one through `tensor A B`, `hocolimMap` of `tensorAssocIso` and the
    reindexing along `OrderIso.prodAssoc`, the other through Mathlib's
    associator, agree, by the associativity of shuffles.
- Milestone docstring: `hocolim`, `hocolimTensor` and `hocolimTensor_assoc`,
  with `hocolimConstIso` in `IntervalDiagram/HocolimConst.lean`, together
  carry the line for `9J86N` (see *Milestones*).

The released statement does not ask that the product be a
quasi-isomorphism, and the file does not prove it.

### `Topology/Sheaves/KSheaf/Hocolim.lean`

K-presheaves of interval diagrams of ℤ-graded complexes, Pardon's
Lemma A.8.1 without truncation. A file of its own, beside Tau Ceti's
`KSheaf/IntervalDiagram.lean`; it imports `Cochain.lean`. Variables:
`{X : TopCat.{w}} [T2Space X]`, `C` abelian, `[Finite S]`, and
`F : KPresheaf (IntervalDiagram S (CochainComplex C ℤ)) X`. The glued
K-presheaf is `F ⋙ IntervalDiagram.hocolimFunctor S C`, with no new
definition.

- `TopCat.KPresheaf.isHomotopyKSheaf_comp_hocolimFunctor`: if every
  `F ⋙ evaluation at [s, t]` is a homotopy K-sheaf, so is the glued
  K-presheaf. Proof: `isHomotopyKSheaf_totalComplex` on
  `F ⋙ flagBicomplex`, whose columns are finite coproducts of the values
  (`isHomotopyKSheaf_of_isColimit_cofan`). The hypotheses on colimits are
  those of `isHomotopyKSheaf_totalComplex`.
- `TopCat.KPresheaf.LocallyBoundedBelow.comp_hocolimFunctor`: locally
  bounded below values give a locally bounded below glued K-presheaf,
  with the bound lowered by `Nat.card S - 1`.
- `TopCat.KPresheaf.quasiIso_vertexHocolimι_singleton`: the stalk form of
  `quasiIso_vertexHocolimι` at a point, used by the next file.

### `Topology/Sheaves/KSheaf/Pure/GluingIso.lean`

Pardon's Lemma A.8.2, the third statement of `TX7RC@1`. Variables: `X` a
locally compact Hausdorff space, `R` a ring, `S` a finite join
semilattice (the subsets of a finite set, `Finset A`, in the plan),
`U : S → Opens X`.

- `SymplecticGeometry.IsConvexSupCover U : Prop`, a structure with fields
  `iSup_eq_top : ⨆ s, U s = ⊤`, `inf_le_of_le_of_le : s ≤ t → t ≤ u →
  U s ⊓ U u ≤ U t` and `inf_le_sup : U s ⊓ U t ≤ U (s ⊔ t)`; the two
  conditions of the plan and the covering. Used by the last two theorems
  below; `isConvexSupCover_const_top` is an example.
- `TopCat.Sheaf.extendByZeroIntervalDiagram (G : X.Sheaf D)
  (hU : ∀ ⦃s t u⦄, s ≤ t → t ≤ u → U s ⊓ U u ≤ U t) : IntervalDiagram S (X.Sheaf D)`,
  in `Topology/Sheaves/IntervalDiagram.lean`, for `D` such as `ModuleCat R`
  (`hU` is the field `inf_le_of_le_of_le` of `IsConvexSupCover`),
  with value `(U s ⊓ U t).extendByZero` of the restriction of `G` on
  `[s, t]` and, for `[s', t'] ⊆ [s, t]`, the map induced by
  `U s ⊓ U t ≤ U s' ⊓ U t'`: the plan's
  `G_IJ = j_! j^* G`. API: `extendByZeroIntervalDiagram_obj`,
  `extendByZeroIntervalDiagram_map`, and its stalks
  (`isZero_stalk_extendByZeroIntervalDiagram_obj`, zero off `U s ⊓ U t`;
  `extendByZeroIntervalDiagramObjStalkIso`, `G_x` on it).
- `TopCat.KPresheaf.isPure_comp_hocolimFunctor_of_inter_subset_sup`: the
  ℤ-graded counterpart of Tau Ceti's
  `isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_inter_subset_sup`,
  with Tau Ceti's hypotheses: the two inclusions of `IsConvexSupCover`
  as separate hypotheses, without the covering, which purity does not
  need, and the same hypotheses on the stalks (acyclic off `U s ⊓ U t`,
  quasi-isomorphisms on the arrows shrinking an interval at its upper
  end). Proof as Tau Ceti's: at `x`, the indices `s` with `x ∈ U s` are
  order-connected with a greatest element, and
  `quasiIso_vertexHocolimι_singleton` applies. The module docstring
  credits Tau Ceti's theorem.
- `TopCat.KPresheaf.isPure_comp_hocolimFunctor` and
  `TopCat.KPresheaf.hocolimHomologyZeroIso`: let `F` be a K-presheaf of
  interval diagrams whose values are pure, and
  `e : (extendByZeroIntervalDiagram G hU.inf_le_of_le_of_le ⋙ toKPresheaf) ≅` the diagram of
  the `H⁰` of the values (an isomorphism of interval diagrams of
  K-presheaves, which is what the plan's compatibility asks). Then
  `F ⋙ hocolimFunctor S _` is pure, and
  `hocolimHomologyZeroIso F hF hU e : G.presheaf.toKPresheaf ≅ F ⋙ hocolimFunctor S _ ⋙ homologyFunctor _ _ 0`,
  with `hF` the purity of the values.
  Purity comes from the previous theorem, since the stalks of `e` give
  the hypotheses on stalks. The isomorphism is the map of K-sheaves that
  is, on the compact subsets of `U s`, the inverse of the counit of
  extension by zero along `U s`, then `e` at `[s, s]`, then
  `vertexHocolimι`; these agree on overlaps, glue by the sheaf property of
  `H⁰` (`IsPure.isKSheaf_homology_zero`), and are isomorphisms on stalks.
  Characterizing lemma: `hocolimHomologyZeroIso_hom_app_of_le` for
  `K ⊆ U s`.

The plan's `H⁰ F ≅ G` is stated for K-presheaves, which are sheaves
through `KSheaf/Equivalence.lean`; no statement needs the sheaf form.

### `Topology/Sheaves/KSheaf/Pure/Complex.lean`

The third statement of `JWDR3@1`, Pardon's Proposition A.5.4 for a complex
of pure homotopy K-sheaves. Variables: `X` a compact Hausdorff space, `R`
a ring, `G : KPresheaf (HomologicalComplex₂ (ModuleCat R) (up ℤ) (up ℤ)) X`
(over modules every such double complex has a total complex), whose columns
`G ⋙ eval _ _ p` vanish for `p ∉ [a, b]` and are pure for `p ∈ [a, b]`:
the complex `F₀ ⟶ ⋯ ⟶ Fₙ` of the plan when `[a, b] = [0, n]`.

- `TopCat.KPresheaf.homologyTotalComplexIsoCompactCoverCechHypercohomology' (m : ℤ) :
  ((G.totalComplex (up ℤ)).obj (op ⊤)).homology m ≅
  (compactCoverCechHypercohomology X (ModuleCat R) m).obj
  (G ⋙ (homologyFunctor (ModuleCat R) (up ℤ) 0).mapHomologicalComplex (up ℤ))`,
  the right side being the hypercohomology of `[H⁰F₀ ⟶ ⋯ ⟶ H⁰Fₙ]`.
  Pardon's three steps:
  1. truncating every column to degrees `≥ 0` changes the cohomology of
     the global sections of the total by an isomorphism, since it is a
     quasi-isomorphism on each column (`IsPure.exactAt_of_neg`) and
     `quasiIso_total_map_of_finite_antidiagonals` applies; the truncated
     columns are homotopy K-sheaves, so their total is one
     (`isHomotopyKSheaf_totalComplex`) and its global sections compute
     its hypercohomology
     (`isIso_compactCoverCechHypercohomologyAugmentation`);
  2. the inclusion of the columns truncated to degree `0` into the
     columns truncated to degrees `≥ 0` is a quasi-isomorphism on stalks,
     and both totals vanish below degree `0`, so
     `isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton`
     applies;
  3. the columns truncated to degree `0` are their `H⁰`
     (`CochainComplex.truncLEXIsoHomology`).
- Supporting public lemmas, stated for one pure homotopy K-sheaf `F` and
  used column by column: `TopCat.KPresheaf.IsPure.quasiIso_πTruncGE_app`,
  `IsPure.isHomotopyKSheaf_comp_truncGEFunctor` and
  `IsPure.quasiIso_ιTruncLE_app_singleton`, for Mathlib's
  `(embeddingUpIntGE 0).truncGEFunctor` and
  `(embeddingUpIntLE 0).truncLEFunctor`. Tau Ceti proves these as
  `private` steps of `homologyIsoCompactCoverCechCohomology`, so they are
  not available; the module docstring says that they follow those steps.
- `homologyTotalComplexIsoCompactCoverCechHypercohomology'_naturality`, in
  `G`, for a map to a second such `G'`, whose columns may lie in another
  interval.

The first, second and fourth statements are Tau Ceti's declarations
listed above; the file adds nothing for them. For the second, Tau Ceti's
isomorphism is in degrees `n : ℕ`; in negative degrees the left side
vanishes by `IsPure.exactAt_of_neg` and the plan's Čech cohomology is zero
by its definition, so this is the plan's statement.

### `AlgebraicTopology/Singular/LocalHomology/RelativeCone/Basic.lean`

The K-presheaf of the duality and its purity. `M` is an
`(n + 1)`-dimensional topological manifold with boundary,
`[ChartedSpace (EuclideanHalfSpace (n + 1)) M]`,
`[T2Space M]`, with boundary `(𝓡∂ (n + 1)).boundary M` and interior
`(𝓡∂ (n + 1)).interior M` (Mathlib), and Tau Ceti's charted space on the
boundary (`TauCeti.boundaryChartedSpace`). No second
countability is assumed, as in the plan. `X ⊆ M` is closed and
`N ⊆ ∂M`.

- `SymplecticGeometry.IsTameBoundarySubset (n : ℕ) (N : Set M) : Prop`, a
  structure: `N` is closed, contained in the boundary, and every point of
  the boundary has a partial homeomorphism of the boundary onto an open
  subset of `EuclideanSpace ℝ (Fin n)` that carries `N` to the trace of
  `∅`, of `{y | 0 ≤ y 0}` or of the whole space: the plan's condition on
  `N`. Examples: `isTameBoundarySubset_empty` and
  `isTameBoundarySubset_boundary`. They are in
  `LocalHomology/TameBoundarySubset.lean`.
- `SymplecticGeometry.relativeConeKPresheaf R X N (n + 1) : KPresheaf (CochainComplex A ℤ) (TopCat.of (OnePoint X))`,
  defined for coefficients `R` in an abelian category `A` with coproducts,
  as Tau Ceti's `localChainKPresheaf`, and for any degree `p : ℤ` in
  place of `n + 1` and any space `M`:
  on `K`, Mathlib's `mappingCone` of the map
  `C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)` induced by the
  inclusion, whose term in degree `k` is
  `C_(n - k)(N, N ∖ K) ⊕ C_(n + 1 - k)(M, M ∖ K)`, the plan's cone for a
  manifold of dimension `n + 1`. Here `K` stands for the subset `K ∩ X`
  of `M`, and both sides are `TauCeti.localChainKPresheaf` for the
  monotone map
  `K ↦ (↑) '' ((↑) ⁻¹' K)`, which sends `⊥` to `∅`, the point at infinity
  to nothing, and takes closed values because `X` is closed.
- `isHomotopyKSheaf_relativeConeKPresheaf`, from
  `isHomotopyKSheaf_localChainKPresheaf` twice and
  `isHomotopyKSheaf_mappingConeFunctor`.
- `isPure_relativeConeKPresheaf (hN : IsTameBoundarySubset n N)`: the
  stalk at `x` has cohomology `R` in degree `0` if `x` lies in the
  interior of `M` or in the interior of `N` in `∂M`, and none otherwise;
  in the half-space case of `N`, the local homology of `N` at its boundary
  points vanishes (`isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero`).
  The bounds are Tau Ceti's `isZero_localHomology_of_isCompact_halfSpace`.
  Tau Ceti states these for charts in `↥{x : E | 0 ≤ f x}`; Mathlib's
  `EuclideanHalfSpace (n + 1)` is that half-space for `f` the first
  coordinate, as a subtype, and the file uses the charted space
  transported along this identification (`chartedSpaceHalfSpace`, in
  `Geometry/Manifold/Instances/FunctionalHalfSpace.lean`, as a local
  instance) rather than restating Tau Ceti's lemmas.
- `SymplecticGeometry.relativeConeHomologyZeroIso`, in
  `LocalHomology/RelativeCone/ExtensionByZero.lean`: the `H⁰` of
  `relativeConeKPresheaf` is the K-presheaf of the sheaf
  `f_! i^* j_! j^* 𝔬_M` on `OnePoint X`, where `j` is the inclusion of
  `W = int M ∪ int N`, `i : X → M`, `f : X → OnePoint X`, and `𝔬_M` is the
  pushforward along `int M → M` of the sheaf of the K-sheaf
  `K ↦ H_(n+1)(int M, int M ∖ K)` (`TauCeti.localHomologyKPresheaf`,
  a K-sheaf by `isKSheaf_localHomologyKPresheaf_halfSpace` on the open
  subset `int M`). The map comes from the adjunction
  `extendByZeroAdjunction`, as in Pardon's proof, and is an isomorphism on
  stalks. The statement takes `𝔬_M` to be `orientationSheaf k M I`, from
  `OrientationSheaf/Basic.lean`, which is this same expression.

### `AlgebraicTopology/Singular/LocalHomology/Duality.lean`

Pardon's Lemma A.6.4.

- `SymplecticGeometry.relativeConeHomologyIsoCompactCoverCechCohomology
  (hN : IsTameBoundarySubset n N) (k : ℕ)`: the cohomology in degree `k` of
  the global sections of `relativeConeKPresheaf R X N (n + 1)` (the mapping cone of
  the plan, on `X`) is isomorphic to
  `(compactCoverCechCohomology (OnePoint X) _ k).obj` of the K-presheaf
  of `f_! i^* j_! j^* 𝔬_M`: the plan's `Ȟ^k_c(X; i^* j_! j^* 𝔬_M)`, which
  `034B1` defines on `OnePoint X`, with coefficients extended by zero.
  By `IsPure.homologyIsoCompactCoverCechCohomology` and
  `relativeConeHomologyZeroIso`. In negative degrees the left side
  vanishes (`IsPure.exactAt_of_neg`).
- `SymplecticGeometry.localHomologyIsoCompactCoverCechCohomology
  (h : m + p = n + 1)`: the case `N = ∅`,
  `H_m(M, M ∖ X) ≅ Ȟ^p_c(X; i^* 𝔬_(M rel ∂))`, with
  `j_! j^* 𝔬_M` for `W = int M`, through `TauCeti.localChainKPresheafHomologyIsoOf`;
  for `p > n + 1` the right side vanishes, and for `m > n + 1` the left side.
- `SymplecticGeometry.localHomologyIsoCompactCoverCechCohomology_of_boundaryless`:
  the same for a manifold without boundary, `[ChartedSpace E M]` with
  `finrank ℝ E = n` and `m + p = n`, `Hₘ(M, M ∖ X) ≅ Ȟ^p_c(X; i^* 𝔬_M)`, from
  Tau Ceti's `TauCeti.localHomologyIsoCompactCoverCechCohomology`, which covers dimension
  `0`; the half-space model needs dimension at least `1`.
- Through `TopCat.Presheaf.compactCoverCechCohomologyIso`, the right sides
  are the open-cover Čech cohomology of `OnePoint X`; a corollary states
  that form, `…_cechCohomology`.

Pardon writes `Ȟ_c` as the colimit over compact subsets of Čech cohomology
with supports, Tau Ceti's `TauCeti.Topology.compactSupportCechCohomology`,
and passes to the one-point compactification by his Lemma A.4.7, which
Tau Ceti proves in `Topology/Sheaves/Cech/ExtensionByZero.lean`
(`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtendByZero`).
The milestone takes the plan's definition, so it does not need
that lemma; corollaries `…CompactSupportCechCohomology…` state each
isomorphism in Pardon's form, with `compactSupportCechCohomology` of `X`.

## Milestones

| Item | Declaration | File |
|---|---|---|
| *Cohomology of a pure homotopy sheaf* (`4CXYN`, `JWDR3@1`) | first statement: `TopCat.KPresheaf.IsPure.exactAt_of_neg`, `IsPure.isKSheaf_homology_zero`; second: `IsPure.homologyIsoCompactCoverCechCohomology`; fourth: `TopCat.KPresheaf.forall_quasiIso_app_iff_forall_quasiIso_app_singleton` (all Tau Ceti); third: `TopCat.KPresheaf.homologyTotalComplexIsoCompactCoverCechHypercohomology'` | `Pure/Complex.lean` |
| *Poincaré–Lefschetz duality for closed subsets* (`97HF4`, `7GXWP@1`) | `SymplecticGeometry.relativeConeHomologyIsoCompactCoverCechCohomology` (the general statement), `SymplecticGeometry.localHomologyIsoCompactCoverCechCohomology` (the case `N = ∅`) | `LocalHomology/Duality.lean` |
| *Homotopy colimit over a finite partially ordered set* (`9J86N`, `6DBAK@1`) | the diagrams: `TauCeti.IntervalDiagram`; the homotopy colimit: `TauCeti.IntervalDiagram.hocolim`; the constant diagram: `TauCeti.IntervalDiagram.hocolimConstIso`; the products: `TauCeti.IntervalDiagram.hocolimTensor` with `hocolimTensor_assoc` | `IntervalDiagram/Cochain.lean`, `IntervalDiagram/HocolimConst.lean`, `IntervalDiagram/Product/Basic.lean`, `IntervalDiagram/Product/Assoc.lean` |
| *Gluing pure homotopy sheaves* (`R4NBB`, `TX7RC@1`) | first statement: `TauCeti.IntervalDiagram.quasiIso_hocolimMap`; second: `quasiIso_vertexHocolimι_top`; third: `TopCat.KPresheaf.isPure_comp_hocolimFunctor` and `hocolimHomologyZeroIso` | `IntervalDiagram/Cochain.lean`, `Pure/GluingIso.lean` |

Each new declaration of the table ends its docstring with the milestone
line, saying which statement of the item it is. The statements were
compared with `/atlas/revisions/<statement>@1.md` and with Pardon's
statements in the arXiv version 4 source of [Pardon2016]: they agree, up
to the generality noted above (a ring for a commutative ring, a
preadditive or abelian category for modules, a locally compact space
where the plan has a compact one in the fourth statement of `4CXYN`, a
local lower bound where it has a global one). For `97HF4` the milestone
takes `Ȟ_c` on `OnePoint X`, as the plan does, and the
`…CompactSupportCechCohomology…` corollaries in `LocalHomology/Duality.lean`
state Pardon's form, the colimit over compact subsets of `X`.

## Issues

In this order; 1, 3 and 4 can start at once and side by side.

1. `IntervalDiagram/Cochain.lean`: `flagBicomplex`, `hocolim` and its
   API, `quasiIso_hocolimMap`, `hocolimExtendIso`, then
   `quasiIso_vertexHocolimι` and `quasiIso_vertexHocolimι_top`, which use
   it.
2. `IntervalDiagram/Product/Basic.lean`: `tensor`, `hocolimTensor`, its
   naturality; its associativity in `IntervalDiagram/Product/Assoc.lean`.
   Needs 1.
3. `LocalHomology/RelativeCone/Basic.lean`: `IsTameBoundarySubset` (in
   `LocalHomology/TameBoundarySubset.lean`), `relativeConeKPresheaf`, its
   homotopy axioms and purity, and
   `relativeConeHomologyZeroIso` (in `RelativeCone/ExtensionByZero.lean`).
4. `Pure/Complex.lean`. Independent of 1–3.
5. `KSheaf/Hocolim.lean`. Needs 1.
6. `Pure/GluingIso.lean`. Needs 5.
7. `LocalHomology/Duality.lean`. Needs 3.

*Flow category diagrams* uses 1 and 2; *Virtual fundamental class* uses
5, 6 and, for its orientation sheaves, the expression of `𝔬_M` in 3.
