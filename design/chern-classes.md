# Chern classes

This is the detailed design of part 33 of `DESIGN.md`, *Chern classes*. It
settles what `DESIGN.md` leaves to this file: how the Chern classes are
constructed, how the Euler characteristic formula is proved, and how the part
is split into issues. Its core proves no milestone; its extension (*The
extension for `auxiliary/first-chern-class.md`*, below) proves *First Chern
class of a complex vector bundle*. It gives *Projective
hypersurfaces* (part 34) what the page's milestone *Chern classes of projective
hypersurfaces* needs: Chern classes $c_k$ of complex vector bundles in integral
cohomology, with the Whitney sum formula, $c_1$ equal to Tau Ceti's
`TauCeti.firstChernClass`, the top class equal to Tau Ceti's
`TauCeti.complexEulerClass`, the cohomology ring of $\mathbb CP^n$, and the
value of the Euler class of the tangent bundle of a closed oriented manifold
on its fundamental class.

Sources: Bott–Tu [BottTu1982], §20 (the projective bundle, the
Leray–Hirsch theorem, the definition of Chern classes by the relation of the
tautological class, the splitting principle); A. Hatcher, *Vector Bundles and
K-Theory*, §3.1 (Theorem 3.2 and its proof, in particular the proof of the
Whitney sum formula without a splitting); J. W. Milnor, J. D. Stasheff,
*Characteristic Classes*, §§12 and 14 (the Gysin sequence, the cohomology of
$\mathbb CP^n$, the top Chern class as the Euler class); J. Milnor, *Topology
from the Differentiable Viewpoint*, §6 (Poincaré–Hopf). Only Bott–Tu has a
key in the plan's `references.bib`; the module docstrings cite the others in
full, as Tau Ceti does. The extension also follows J. R. Munkres,
*Topology*, 2nd ed., §50 (the covering dimension of a finite union of closed
sets, and of a compact subset of Euclidean space), and Milnor–Stasheff,
Lemma 5.9, whose gluing of charts Tau Ceti already has; its normalization of
$h$ and its value of $c_1(T\mathbb CP^{n-1})$ follow Bott–Tu, §20 and
Example 21.13, and the Whitney formula for $c_1$ Hatcher [Hatcher2017],
Theorem 3.2.

All statements about Tau Ceti and Mathlib below were checked against the
pinned versions, as for `DESIGN.md`. Tau Ceti paths are relative to
`.lake/packages/TauCeti/TauCeti/`.

## The decisions

### Chern classes by the projective bundle

The classes are defined as Grothendieck does, in the normalization of Bott–Tu,
§20. For a complex vector bundle $E\to B$ of rank $n$ let
$\pi:P(E)\to B$ be its projective bundle, whose fibre over $b$ is the space of
complex lines in $E_b$, and $S\subset\pi^*E$ its tautological line. Put

$$x:=-e(S_{\mathbb R})\in H^2(P(E);\mathbb Z),$$

the first Chern class of the dual of $S$ (Tau Ceti's `complexEulerClass` of
$S$, negated). The restrictions of $1,x,\dots,x^{n-1}$ to each fibre form a
basis of the cohomology of $\mathbb CP^{n-1}$, so by Leray–Hirsch every class
of $P(E)$ is uniquely $\sum_{i<n}\pi^*a_i\,x^i$. The Chern classes
$c_k(E)\in H^{2k}(B;\mathbb Z)$ are the unique classes with $c_0(E)=1$ and

$$\sum_{i=0}^{n}\pi^*c_i(E)\,x^{n-i}=0,$$

and $c_k(E)=0$ for $k>n$. For a line bundle $L$, $P(L)=B$ and $S=L$, so the
relation reads $c_1(L)=-x=e(L_{\mathbb R})$: the normalization agrees with
Tau Ceti's Euler class and with `TauCeti.firstChernClass` on lines.

The reasons for this choice, against a recursive definition through the
Gysin sequence (Milnor–Stasheff, §14) or a classifying space:

- **Tau Ceti has the tools.** The Leray–Hirsch theorem for products,
  with global classes restricting to a basis of every fibre
  (`TopCat.lerayHirsch_fst_bijective_of_fiberwise_basis`,
  `AlgebraicTopology/Cohomology/LerayHirsch/FiberwiseBasis.lean`), is the
  local case, and the Mayer–Vietoris step for the Leray–Hirsch map
  (`TopCat.lerayHirschRestrict_union_bijective`,
  `AlgebraicTopology/Cohomology/LerayHirsch/MayerVietoris.lean`) is the
  induction over a finite trivializing cover. The integral cohomology of
  $\mathbb CP^{n-1}$ is free and finitely generated
  (`TauCeti.ComplexProjectiveSpace.projective_singularHomology`), as
  Leray–Hirsch over $\mathbb Z$ needs.
- **The Whitney formula needs no splitting.** Hatcher's proof (VBKT,
  Theorem 3.2) multiplies the two relations of $E_1$ and $E_2$ on
  $P(E_1\oplus E_2)$. Each vanishes on an open set, the complement of
  $P(E_2)$ or of $P(E_1)$, which deformation retracts onto $P(E_1)$ or
  $P(E_2)$; the two open sets cover $P(E_1\oplus E_2)$, so the product of
  the relative classes is zero, and it is a monic relation of degree
  $n_1+n_2$ whose coefficients are $\sum_{i+j=k}c_i(E_1)c_j(E_2)$. Tau
  Ceti's relative cup product of two open sets
  (`TopCat.singularRelativeCup`, `AlgebraicTopology/Cohomology/Cup/Relative.lean`)
  is the tool.
- **The splitting principle is one step.** $\pi^*$ is injective, and over a
  compact Hausdorff base $\pi^*E\cong S\oplus S^\perp$ for the orthogonal
  complement in a Hermitian metric pulled back from a trivial bundle (Tau
  Ceti's `Topology/VectorBundle/TrivialEmbedding.lean` and
  `Topology/VectorBundle/Complement.lean`). Statements that both sides
  satisfy for sums and for lines are then proved by induction on the rank:
  the top class is the Euler class, and $c_1$ is `firstChernClass`.

### The library's projective bundle, not Tau Ceti's

The classes are built on the library's
`SymplecticGeometry.Bundle.ProjectiveBundle 𝕜 G E`
(`Topology/VectorBundle/ProjectiveBundle/`), and not on Tau Ceti's
projectivization `TauCeti.ProjectiveBundle 𝕜 F E V`
(`Topology/VectorBundle/Projectivization/`), although at the pinned commit
Tau Ceti has, for its own construction, the tautological line bundle, the
maps `map` and `mapOfInjective`, the summand inclusions `inl` and `inr` with
the deformations `lineFstHomotopy`, and the Stiefel–Whitney classes by the
same relation. Both are the bundle of lines in the fibres, but they ask for
different data:

- Tau Ceti's needs `RCLike 𝕜`, fibres `E b` that are normed spaces with inner
  products (`InnerProductSpace 𝕜 (E b)`, `ContinuousFiberNorm F E`) and a
  model space `V` with `Fact (finrank 𝕜 V = finrank 𝕜 F)`, since it is the
  bundle associated with the orthonormal frame bundle. Its `map` takes
  fibrewise isometries. The library's needs a nontrivially normed field and
  fibres that are only topological vector spaces, and its `map` takes
  fibrewise linear isomorphisms.
- The bundles whose Chern classes the library takes have no norm on their
  fibres: `chernClass` is stated for `[∀ b, Module ℂ (E b)]` with
  `[∀ b, TopologicalSpace (E b)]`, and so are the pull-backs, the products
  `E₁ ×ᵇ E₂` and the tautological lines (fibre `p.2.submodule`). On Tau
  Ceti's construction each class would be defined through a Hermitian
  metric on a copy of `E`, as `TauCeti.WithFiberMetric` does for
  Stiefel–Whitney classes. That costs a metric that exists, so a Hausdorff
  base for the Whitney formula and naturality (now `[CompactSpace B]` alone,
  and no hypothesis for the definition), and a proof that the classes do
  not depend on the metric. Tau Ceti proves that for Stiefel–Whitney
  classes only (`TauCeti.stiefelWhitneyClass_withFiberMetric`), where its
  line class is pinned down by the uniqueness of mod `2` Thom classes; over
  `ℤ` that uniqueness fails, and the comparison would rest on the
  naturality of the complex Euler class instead.
- The part is built on the library's construction, from
  `ProjectiveBundle/Basic.lean` to `ChernClass/Whitney.lean`. A move would
  change every file of the part and gain no generality: it would lose the
  metric-free statements and the non-Hausdorff compact bases.

So the library keeps its construction, and "Use Tau Ceti" issues do not
move the Chern classes onto Tau Ceti's projectivization. Its declarations
are not repeats of Tau Ceti's: they hold under weaker hypotheses, as the
check of #15741 found. Lemmas of Tau Ceti that hold for any vector bundle
or for `ℙ 𝕜 V`, and not only for its projectivization, are used as they
are, as this file already does. Stiefel–Whitney classes are Tau Ceti's;
the library defines none. A homeomorphism between the two constructions
for a bundle with fibre inner products is not planned, since no milestone
needs it.

### The Euler characteristic by Poincaré–Hopf for a gradient

For a compact boundaryless smooth manifold $M$ of dimension $m+1$ with an
orientation, the Euler class of $TM$ evaluated on $[M]$ is the alternating
sum of the Betti numbers. Tau Ceti has every step but one:

- `TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`
  (`Topology/VectorBundle/Orientation/SectionIndex.lean`): if a section has
  finitely many zeros, the Euler number adds up its indices at them;
- `TauCeti.VectorBundleOrientation.sectionIndex_eq_sign_det_of_hasFDerivAt`
  (`Topology/VectorBundle/Orientation/SectionIndex/Degree.lean`): where the
  section, written in coordinates whose chart and trivialization agree in
  orientation, has an invertible derivative, its index is the sign of that
  derivative's determinant;
- `TauCeti.exists_isMorse` and
  `TauCeti.IsMorse.finsum_sign_det_vectorFieldChartDerivative_mgradient`
  (`Geometry/Manifold/Morse/PoincareHopf.lean`): a Morse function exists,
  and the signs of the determinants of the chart derivatives of its gradient
  at its zeros sum to the Euler characteristic.

What is missing is that, for the tangent bundle oriented by a manifold
orientation, the local index of a vector field at a nondegenerate zero is
the sign of the determinant of `TauCeti.vectorFieldChartDerivative`: the
chart and its derivative trivialization are oriented together, and the sign
does not depend on the chart, since a change of chart conjugates the
derivative. One issue proves it and the formula. No Poincaré duality is
used, so this part does not wait for *First Chern number*'s Poincaré duality
prerequisites (#806–#810), which `DESIGN.md` listed.

### The cohomology ring of $\mathbb CP^n$ by the Thom isomorphism

Tau Ceti has the additive cohomology of $\mathbb CP^n$ only
(`AlgebraicTopology/Cellular/ComplexProjective/Cohomology/Basic.lean`). For a
complex vector space $V$ of dimension $n+1$ let $T\to\mathbb P(V)$ be the
tautological line. The complement of its zero section is $V\setminus\{0\}$,
which is a sphere of dimension $2n+1$ up to homotopy. In the long exact
sequence of the pair $(T,T_0)$, Tau Ceti's Thom isomorphism
(`TauCeti.thomEquivOfCompactSpace`, `Topology/VectorBundle/Thom/Isomorphism.lean`)
identifies the relative groups with those of $\mathbb P(V)$ shifted by two,
and the composite $H^k(\mathbb P(V))\to H^{k+2}(\mathbb P(V))$ is the cup
product with the Euler class. The cohomology of the sphere vanishes in the
degrees between, so this product is bijective for $k\le 2n-2$. Hence
$h^k$ generates $H^{2k}$ for $k\le n$, with $h=-e(T)$. This is the Gysin
argument of Milnor–Stasheff, §12, without a general Gysin sequence.

### Coefficients and the graded ring

The Chern classes lie in Tau Ceti's `TopCat.integralCohomology`
(`AlgebraicTopology/Cohomology/IntegralCup.lean`), singular cohomology with
chain coefficients `ULift ℤ` and cochain values `ℤ`, with the cup product
`TopCat.integralCup`. This is not the convention of `complexEulerClass` and
`firstChernClass`, whose cochain values are `ULift ℤ`
(`Topology/VectorBundle/Orientation/Complex/EulerClass.lean`,
`design/first-chern-number.md`); `evalFundamentalClass` is generic in the
values and takes either. The classes take values in `ℤ` because Tau Ceti
gives the integral cup product there the laws a ring needs (associativity,
the unit, graded commutativity), and nothing comparable for values in
`ULift ℤ`. Neither library maps cohomology between the two conventions
(`TauCeti.uliftIntIso` acts only on homology), so the part adds the bridge
`TopCat.uliftIntegralCohomologyIso`, compatible with pull-backs and cup
products (see *Files*), and states every comparison with `complexEulerClass`
or `firstChernClass` through it. Bases are `B : Type`, as for these. The
total Chern class and the Whitney formula need a ring. The full ring is
only graded commutative, so the part adds the commutative ring of
even-degree classes, `TopCat.EvenIntegralCohomology X`, the direct sum of the
$H^{2k}(X;\mathbb Z)$ with Mathlib's `DirectSum.GCommRing`. Tau Ceti has a
ring of the same shape, `TopCat.evenSingularCohomologyGCommRing` with the
pull-backs `TopCat.evenSingularCohomologyAlgHom` (`Cup/Ring.lean`), but for
cohomology with unit coefficients: chain coefficients and values
`𝟙_ (ModuleCat k)`. The library keeps its own ring, on
`TopCat.integralCohomology`, for three reasons. Chern numbers are read with
`evalFundamentalClass`, whose chain coefficients are `ULift ℤ`, so Chern
classes in unit coefficients would need `integralCohomologyEquiv` at every
evaluation. For `k = ℤ`, Tau Ceti's ring also needs the local instance
`ModuleCat.instLinear` that its module docstring describes. And the library
proves no ring law of its own: the instance takes associativity, the unit
laws and commutativity from Tau Ceti's lemmas on `integralCup`, with the
product equal to `integralCup` by definition. A structure moved over from
Tau Ceti's through `integralCohomologyEquiv` would have that equality only
as a theorem. Statements of single degrees, such as
$c_k(E_1\oplus E_2)=\sum_{i+j=k}c_i(E_1)\smile c_j(E_2)$, are also given with
`integralCup`, for uses that stay in one degree.

### The bases

The theorems assume `[CompactSpace B]` and, where a Hermitian metric is
needed, `[T2Space B]`. Compactness gives the finite trivializing cover that
Leray–Hirsch uses, as for Tau Ceti's `thomEquivOfCompactSpace`. The
Leray–Hirsch theorem itself is stated for a finite trivializing cover, so a
later extension to other bases changes only hypotheses. Every base in *Projective
hypersurfaces* is compact. The definition of `chernClass` needs no
hypothesis: where Leray–Hirsch fails it has the value `0`, and no theorem
is stated there.

The extension leaves these hypotheses as they are. It concerns only $c_1$,
in the form `firstChernClass`, whose Whitney formula over every base is Tau
Ceti's `TauCeti.firstChernClass_prod_eq_add`, so it needs no finite
trivializing cover. The classes $c_k$ over such bases would
need Leray–Hirsch over the same covers, which the plan does not ask for.

### `FirstChernClass.lean` stays where it is

*First Chern number*'s `Topology/VectorBundle/Complex/FirstChernClass.lean`
(#784) does not move into `ChernClass/`. Parts 13, 31 and 32 import it, and
what it adds to Tau Ceti's `TauCeti.firstChernClass` (invariance under
isomorphisms between bundles with different models, naturality along any
`ContinuousMapClass`, the conjugate bundle, the first Chern number) needs no
projective bundle. The file `ChernClass/FirstChernClass.lean` proves that
$c_1$ equals `TauCeti.firstChernClass` (`chernClass_one_eq_firstChernClass`),
and so the two stay one notion.

### The extension for `auxiliary/first-chern-class.md`

Most of *First Chern class of a complex vector bundle* is merged, and its
Whitney formula over every base is Tau Ceti's. What is missing is the value
of $c_1(T\mathbb CP^{n-1})$, $c_1$ of the tautological line in the form of
`firstChernClass`, and the page's normalization of $h$ by its value on a
projective line. The class is Tau Ceti's `TauCeti.firstChernClass`,
with values in `H²(B; ULift ℤ)` as everywhere in the library; statements
that involve $h$ go through `TopCat.uliftIntegralCohomologyIso`, as
`chernClass_one_eq_firstChernClass` does.

**The milestone.** Each library theorem below carries the line
*Milestone: First Chern class of a complex vector bundle*; together with the
definition and the Whitney formula, which are Tau Ceti's and used as they
stand, they are the page's statement.

- The class: Tau Ceti's `TauCeti.firstChernClass G E`, defined for a
  complex vector bundle over any `B : Type`.
- Naturality: `firstChernClass_pullback_coe` (merged), for every continuous map,
  so for smooth maps in particular.
- The Whitney formula: Tau Ceti's `TauCeti.firstChernClass_prod_eq_add`,
  over any base:
  `firstChernClass (G₁ × G₂) (E₁ ×ᵇ E₂) = firstChernClass G₁ E₁ +
  firstChernClass G₂ E₂`.
- Lines: `firstChernClass_eq_complexEulerClass` (merged), over any base.
- The tautological line:
  `Projectivization.firstChernClass_tautological`, for a finite-dimensional
  complex space `V`, `(uliftIntegralCohomologyIso _ 2).hom
  (firstChernClass ℂ (Tautological ℂ V)) = -hyperplaneClass V`, from
  `firstChernClass_eq_complexEulerClass` and `hyperplaneClass_def`.
- The tangent bundle: `Projectivization.firstChernClass_tangentSpace`, on
  `ℙ ℂ (Fin (m + 1) → ℂ)`, `(uliftIntegralCohomologyIso _ 2).hom
  (firstChernClass (Fin m → ℂ) (TangentSpace 𝓘(ℂ, Fin m → ℂ))) =
  ((m + 1 : ℕ) : ℤ) • hyperplaneClass (Fin (m + 1) → ℂ)`, the degree-one part
  of `totalChernClass_tangentSpace` through
  `chernClass_one_eq_firstChernClass`. The page's $n\ge2$ is $m\ge1$; the
  case $m=0$ holds too and is not excluded.
- The normalization of $h$:
  `Projectivization.complexManifoldEvalFundamentalClass_map_hyperplaneClass`,
  for every complex normed space `W` and injective `ι : (Fin 2 → ℂ) →ₗ[ℂ] W`: the
  pull-back of `hyperplaneClass` along the induced map
  `ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ W`, evaluated by
  `complexManifoldEvalFundamentalClass` (the complex orientation), is `1`.
  With `bijective_zsmul_hyperplaneClass_pow` for `k = 1`, which makes $h$ a
  generator of $H^2$, this identifies `hyperplaneClass` with the page's $h$.
  By `hyperplaneClass_map` it reduces to `ι = id`; there a nonzero linear
  form is a section of `twistCore 1`, whose Euler class is $h$
  (`complexEulerClass_twistCore_one`), with one zero, at which its
  derivative is complex linear and invertible, so of index $1$
  (`sectionIndex_eq_one_of_complexLinear`), and Tau Ceti's
  `evalFundamentalClass_eulerClass_eq_sum_sectionIndex` adds the indices.
  This is the argument of `evalFundamentalClass_hyperplaneClass_pow` of
  *Projective hypersurfaces* for a single linear form.

**Finite trivializing covers.** The library's earlier proof of the Whitney
formula over compact bases rested on a classifying map of each line to a
finite projective space, from a fibrewise injection into a trivial bundle;
and Tau Ceti's
`TauCeti.exists_continuous_injective_pi_of_iUnion_baseSet`
(`Topology/VectorBundle/TrivialEmbedding.lean`) gives such an injection over
any normal base from finitely many linear trivializations whose base sets
cover it. Tau Ceti's `TauCeti.firstChernClass_prod_eq_add` now gives the
Whitney formula over every base, so the milestone no longer rests on a
finite trivializing cover. The covers, the covering dimension below and
the classifying maps they give stay in the library as general results on
bundles and on dimension, and no milestone uses them; the steps that only
the old proof used (the restriction to the two axes of an external tensor
product, and degree two of the cohomology of $X\times\mathbb CP^n$) are
removed. A finite trivializing cover is recorded as a predicate on bundles,
`SymplecticGeometry.Bundle.HasFiniteTrivializingCover 𝕜 F E`, that some
`s : Finset (Trivialization F (π F E))` consists of `𝕜`-linear
trivializations whose base sets cover `B`. Its sources are compactness and
dimension:

- over a compact base, finitely many of the `trivializationAt` suffice;
- given a partition of unity subordinate to the base sets of linear
  trivializations in which every point lies in the support of at most `N`
  functions, Tau Ceti's gap trivializations
  (`PartitionOfUnity.gapTrivialization`,
  `Topology/FiberBundle/GapTrivialization.lean`, whose base sets cover by
  `subset_iUnion_gapTrivialization_baseSet`, linear by
  `isLinear_gapTrivialization` in `Topology/VectorBundle/Countable.lean`)
  are linear trivializations, one for
  each size of a set of indices, and those of size above `N` have empty base
  set (`PartitionOfUnity.subset_finsupport_of_gap_pos`), so the `N` first
  cover `B`. This is Milnor–Stasheff's Lemma 5.9, with the bound on the
  order of the cover making the countable family finite;
- over a Hausdorff σ-compact manifold of dimension `n`, every open cover has
  a subordinate partition of unity in which every point lies in at most
  `3 * (n + 1)` supports, by covering dimension (below).

Tau Ceti's `TauCeti.FiniteBundleAtlas.nonempty` needs a compact manifold,
and its `TauCeti.exists_countable_locallyFinite_trivialization` gives
countably many trivializations only. Two other routes were set aside:
integral Čech cocycles of transition functions, which `DESIGN.md`
(*Departures*) does not build, and a classifying map to an infinite projective
space, whose cohomology neither library has; a class on a non-compact base
is not determined by its restrictions to compact subsets, so finite
projective spaces on compact pieces would not do either.

**Covering dimension.** Tau Ceti's `TauCeti.HasCoveringDimensionLE K n`, for
the subspace `K` of a topological space `X`: every open cover of `K` has an
open refinement in which every point lies in at most `n + 1` members. For
the compact sets on which the library uses it, this agrees with the form for
finite covers. Mathlib has only the small
inductive dimension (`HasSmallInductiveDimensionLT`, in
`Topology/InductiveDimension/`), with no link to covers and no result on
Euclidean space; Tau Ceti's `TauCeti/Topology/Dimension/` has the predicate,
closed subspaces, invariance under homeomorphisms and the finite sum
theorem, and in dimension `n > 1` no Euclidean bound. The
proof that a compact subset of a manifold of dimension `n` satisfies it
follows Munkres, §50, for finite unions; the Euclidean case is proved by an
explicit colouring of cubes.

- **Euclidean compacta.** In `Fin n → ℝ` with the sup norm, take a scale
  $\delta$ smaller than a Lebesgue number of the cover and $u=\delta/(3(n+1))$.
  For each colour $c\in\{0,\dots,n\}$, the grid of colour $c$ has the open
  cubes whose $i$-th side is
  $((3(n+1)k_i+3c+1)u,\,(3(n+1)k_i+3c+3(n+1)-1)u)$ for $k\in\mathbb Z^n$:
  they are disjoint, of diameter less than $\delta$, and a coordinate is
  near a side of the cubes of at most one colour, so with $n$ coordinates
  and $n+1$ colours every point lies in a cube. So each point lies in at
  most $n+1$ cubes. A linear equivalence carries this to any real normed
  space of dimension $n$.
- **Finite unions.** If finitely many closed sets satisfy the bound, so
  does their union (Munkres, Theorem 50.2): Tau Ceti's sum theorem
  `hasCoveringDimensionLE_of_iUnion_eq_univ`, applied in the union.
- **Charts.** The bound passes along closed embeddings (Tau Ceti's
  `IsClosedEmbedding.hasCoveringDimensionLE`). A chart followed by `I` maps
  a compact subset of its source homeomorphically onto a compact subset of
  `E`, and a compact subset of a
  manifold is a finite union of compact subsets of chart sources.
- **σ-compact spaces.** Let `X` be Hausdorff, locally compact and σ-compact,
  with every compact set satisfying the bound for `n`. For a compact
  exhaustion $K_j$, the shell $A_j=K_{j+1}\setminus\operatorname{int}K_j$ is
  compact and lies in the open set
  $O_j=\operatorname{int}K_{j+2}\setminus K_{j-1}$. Refine the cover over
  each $A_j$ by finitely many open subsets of $O_j$; shrinking them first by
  closures and removing the closed set where more than $n+1$ closures meet,
  every point of `X`, not only of $A_j$, lies in at most $n+1$ of them. A
  point lies in at most three of the $O_j$, so the union of these families
  is locally finite of order at most $3(n+1)$, and a subordinate partition
  of unity has the same bound.

**Not the route to the Thom isomorphism.** The predicate unfolds to the
hypotheses of Tau Ceti's `TauCeti.thomEquivOfBiUnionEqUniv` (index type
`Trivialization F (π F E)`, the finite set `s`, `W e := e.baseSet`,
`𝕜 = ℝ`), but neither this part nor *Poincaré duals of submanifolds*
gets a Thom isomorphism from it. That part proves the Thom isomorphism
over Hausdorff, locally compact, second-countable bases by Tau Ceti's
Mayer–Vietoris induction (`design/poincare-duals.md`, *Decisions*), and so
waits for no issue of this extension. Issues 17–23 served the Whitney
formula for $c_1$ alone, which Tau Ceti now proves over every base, so they
serve no milestone.

## Conventions

- **Bundles.** A complex vector bundle is Mathlib's
  `[VectorBundle ℂ G E]` with `[FiniteDimensional ℂ G]` over `B : Type`, as
  for `firstChernClass`. Its rank is `finrank ℂ G`. A direct sum is Mathlib's
  `E₁ ×ᵇ E₂` with model `G₁ × G₂`, the form of Tau Ceti's Whitney formula; a
  pull-back is `f *ᵖ E`.
- **The tautological class.** $x=-e(S)$ and $h=-e(T)$, as above, so that
  $c_1(L)=e(L)$ for lines and $h$ is the class of the hyperplane bundle
  $\mathcal O(1)$ (the dual of $T$).
- **Degrees.** $c_k(E)$ lies in `(TopCat.of B).integralCohomology (2 * k)`.
  The relation is written with
  `TopCat.EvenIntegralCohomology` and the ring map of $\pi$, in which
  $x$ has index $1$.

## Files

All files are under `SymplecticGeometry/`. The Chern classes themselves are
in `Topology/VectorBundle/Complex/ChernClass/`, as in `DESIGN.md`. General
infrastructure that does not mention Chern classes goes into files of its
own, at the place of its subject. No folder here has the name of a Tau Ceti
file at the same place: Tau Ceti has the folders
`AlgebraicTopology/Cohomology/LerayHirsch/`,
`Topology/VectorBundle/Orientation/Complex/` and
`Geometry/Manifold/Orientation/`, and no file named like the folders added
here.

### `AlgebraicTopology/Cohomology/EvenIntegralCohomology.lean`

In the namespace `TopCat`, for `X : TopCat.{0}`:

- `EvenIntegralCohomology X := ⨁ k : ℕ, X.integralCohomology (2 * k)`, with
  the instance `DirectSum.GCommRing (fun k ↦ ↥(X.integralCohomology (2 * k)))`
  whose multiplication is `integralCup (2 * i) (2 * j) (2 * (i + j))` and
  whose unit is `integralCohomologyOne`; associativity, the unit laws and
  commutativity come from `integralCup_assoc`, `integralCup_integralCohomologyOne`,
  `integralCup_integralCohomologyOne_right` and `integralCup_gradedComm`
  (the sign is $+1$ in even degrees). So `EvenIntegralCohomology X` is a
  `CommRing`.
- `evenIntegralCohomologyOf X k`, the inclusion of degree `2 * k`, an
  additive map, with `evenIntegralCohomologyOf_mul` (the product of two
  classes is their cup product) and `evenIntegralCohomologyOf_one`.
- `evenIntegralCohomologyMap (f : X ⟶ Y) : EvenIntegralCohomology Y →+*
  EvenIntegralCohomology X`, the pull-back in each degree, a ring map by
  `integralCup_naturality`, with `evenIntegralCohomologyMap_of`,
  `evenIntegralCohomologyMap_id` and `evenIntegralCohomologyMap_comp`.

### `AlgebraicTopology/Cohomology/IntegralCohomologyULift.lean`

In the namespace `TopCat`, for `X : TopCat.{0}`, with
`H^n(X; ULift ℤ)` for `X.singularCohomology (ModuleCat.of ℤ (ULift ℤ)) ℤ
(ModuleCat.of ℤ (ULift ℤ)) n`, the convention of `complexEulerClass`:

- `uliftIntegralCohomologyIso X n : H^n(X; ULift ℤ) ≅ X.integralCohomology n`,
  the map on cohomology of the cochain map that composes values with
  `TauCeti.uliftIntIso.hom` (`ChainComplex.linearYonedaObjMap`, as in Tau
  Ceti's `FactorPullback.lean`), an isomorphism since `uliftIntIso` is one;
  with its value on a cochain representative.
- `uliftIntegralCohomologyIso_naturality`: it commutes with
  `singularCohomologyMap f` for `f : X ⟶ Y`.
- `uliftIntegralCohomologyIso_singularCup`: the isomorphism carries
  `X.singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
  p q n h a b` to `X.integralCup p q n h` of the images of `a` and `b`, since
  `uliftIntIso` carries Tau Ceti's `ModuleCat.uliftTensorSelfIso ℤ`, the
  multiplication `a ⊗ b ↦ ⟨a.down * b.down⟩` of the values, to
  `integralCoeffMul`.
- the inverse of Tau Ceti's `TopCat.integralCohomologyEquiv X n`, from
  cohomology with chain coefficients and values `ℤ`, in the form
  `TopCat.lerayHirsch` takes for `k = ℤ`, to `X.integralCohomology n`,
  with `integralCohomologyEquiv_symm_naturality`,
  its compatibility with cup products being Tau Ceti's
  `TopCat.integralCohomologyEquiv_integralCup`.

### `AlgebraicTopology/Cohomology/ChangeOfValues.lean`

The change of cochain values in singular cohomology, in the namespace
`TopCat`, for any abelian `C`, is Tau Ceti's: `singularCohomologyValueMap X k g n`
for `g : M ⟶ M'`, the map on cohomology of
`ChainComplex.linearYonedaObjMap k g`, with `_id`, `_comp` and `_naturality`,
and `singularCohomologyValueIso X k e n` for `e : M ≅ M'`
(`TauCeti/AlgebraicTopology/Cohomology/Basic.lean`). This file adds:

- `singularCohomologyValueMap_homologyπ`: its value on a cocycle class.
- `singularCup_singularCohomologyValueMap`: if `(g₁ ⊗ g₂) ≫ μ' = μ ≫ g`, the
  change of values carries the cup product along `μ` to the cup product
  along `μ'`.

### `AlgebraicTopology/Cohomology/LinearCongr.lean`

The change of linear structure in singular cohomology, in the namespace
`TopCat`, for any abelian `C` and two equal structures `L₁ L₂ : Linear k C`:
`singularCohomologyLinearCongr e X R M n` for `e : L₁ = L₂`, the linear
equivalence `LinearEquiv.cast` along `e`, with `_refl`, `_symm` and `_trans`;
maps induced by continuous maps go through Tau Ceti's
`TopCat.singularCohomologyMap_comp_eqToHom`, and cup products through
Tau Ceti's `TopCat.singularCup_eqToHom`. `IntegralCohomologyULift.lean` uses it to pass
from `ModuleCat.instLinear` to `CategoryTheory.Linear.preadditiveIntLinear`.

### Tau Ceti's `AlgebraicTopology/Cohomology/LerayHirsch/MayerVietoris.lean`

The Mayer–Vietoris step for the Leray–Hirsch map of a family of classes.
Issue 3 copied it from Tau Ceti's main branch (commit `ee1e8aa`), before
the pinned version had it; the move to `c9d170eed5a8` (#2025) deleted that
copy and those listed below, and the library uses Tau Ceti's files of the
same paths. For `p : E ⟶ B`,
classes `e d : ι d → Hᵈ(E; k)` and `S ⊆ B`, `TopCat.lerayHirschRestrict p e S n`
is the map `⨁_{d + q = n} ⨁_{i : ι d} H^q(S; k) ⟶ Hⁿ(p⁻¹ S; k)`,
`(a_{d,i}) ↦ ∑ p^*a_{d,i} ⌣ e_{d,i}|`. The theorem
`TopCat.lerayHirschRestrict_union_bijective`: for `U`, `V` open in `U ∪ V`,
if the maps over `U`, `V` and `U ∩ V` are bijective in all degrees `m ≤ n`,
so is the map over `U ∪ V`; `TopCat.lerayHirsch_bijective_of_union_eq_univ`
is the case `U ∪ V = B`. The proof compares the two Mayer–Vietoris
sequences, with a direct sum of copies of the sequence of the base, one for
each class. It uses these files of Tau Ceti, which the library also had
copies of until that move:

- `Algebra/DirectSum/Prod.lean`: `DirectSum.prodLinearEquiv`.
- `AlgebraicTopology/Cohomology/LerayHirsch/Defs.lean`:
  `TopCat.lerayHirsch p n e`, the map over all of `B`, with
  `TopCat.lerayHirsch_lof` and naturality.
- `AlgebraicTopology/Cohomology/LerayHirsch/Restriction.lean`:
  `TopCat.lerayHirschRestrict`, `TopCat.lerayHirschRestrict_empty_bijective`
  and `TopCat.lerayHirschRestrict_univ_bijective_iff`.
- `AlgebraicTopology/Cohomology/MayerVietoris/Basic.lean`,
  `AlgebraicTopology/Cohomology/MayerVietoris/Cup.lean`,
  `AlgebraicTopology/Cohomology/MayerVietoris/Pair.lean` and
  `AlgebraicTopology/Cohomology/Relative.lean`: the declarations that the
  proof of `TopCat.singularCohomologyMayerVietorisδ_singularCup` needs.
- `AlgebraicTopology/Cohomology/MayerVietoris/Module.lean`: the
  Mayer–Vietoris sequence with product middle term and `Function.Exact`.

### `AlgebraicTopology/Singular/MayerVietoris/Swap.lean`

The sign of Tau Ceti's Mayer–Vietoris connecting morphism when the two
pieces are exchanged: `SSet.mayerVietorisδ_flip`, the morphism of
`sq.flip` is the negative of that of `sq`, and `TopCat.mayerVietorisδ_swap`,
the morphism of the open cover `(V, U)` is the negative of that of `(U, V)`
followed by the map of `U ∩ V ⊆ V ∩ U`.

### `AlgebraicTopology/Cohomology/LerayHirsch/Bundle.lean`

The Leray–Hirsch theorem for a fibre bundle `[FiberBundle F Z]` over `Y`
with a finite trivializing cover, `s : Finset Y` with
`⋃ y ∈ s, (trivializationAt F Z y).baseSet = Set.univ`, whose fibre `F` has
homology projective in every degree and finitely generated in degrees
`p ≤ n`:

- `TopCat.lerayHirsch_bijective`, for the map `TopCat.lerayHirsch π n c`
  over all of `Y` (from `LerayHirsch/Defs.lean`, see the previous
  section): if the restrictions of the classes
  `c p i` to the fibre over every point, read through the trivialization at
  that point, form a basis of `Hᵖ(F; k)`, then it is bijective in degree
  `n`. It is Tau Ceti's `TopCat.lerayHirsch_bijective_of_trivializations`
  (`AlgebraicTopology/Cohomology/LerayHirsch/FiniteCover.lean`) for the
  trivializations of the atlas. The fibre inclusion `Bundle.Trivialization.fiberInclusionMap`
  comes from `Topology/FiberBundle/Basic.lean` of *Symplectic vector bundles*.
- `TopCat.lerayHirschEquiv`, the linear equivalence, with its value on
  summands; and Tau Ceti's `TopCat.injective_singularCohomologyMap_of_injective_lerayHirsch`,
  the injectivity of
  `π^*` (the summand of the unit class, when `c 0` is the unit), the form
  the splitting principle uses.
- The integral form, for `TopCat.integralCohomology` and `integralCup`,
  through the inverse of `TopCat.integralCohomologyEquiv`; the
  Chern classes use only this form. Its map `TopCat.integralLerayHirsch` is
  additive, with `TopCat.integralLerayHirsch_bijective`, the additive
  equivalence `TopCat.integralLerayHirschEquiv` and
  `TopCat.singularCohomologyMap_injective_of_integralLerayHirsch_injective`.

### `Topology/VectorBundle/ProjectiveBundle/Basic.lean`

In the namespace `SymplecticGeometry.Bundle`, for a vector bundle `E` over
`B` with finite-dimensional model `G` over a nontrivially normed field `𝕜`
(the Chern classes use `𝕜 = ℂ`; *The library's projective bundle, not Tau
Ceti's* says why it is not Tau Ceti's `TauCeti.ProjectiveBundle`):

- `ProjectiveBundle 𝕜 G E := Bundle.TotalSpace (ℙ 𝕜 G) (fun b ↦ ℙ 𝕜 (E b))`,
  the projective bundle, with its topology and `FiberBundle (ℙ 𝕜 G)`
  structure from Mathlib's `FiberPrebundle`: the pretrivialization of a
  trivialization `e` of `E` sends a line `ℓ ⊆ E b` to `(b, e_b ℓ)`
  (`Projectivization.map`), and its transitions are continuous since the
  coordinate changes of `E` are, and the action of linear maps on `ℙ 𝕜 G` is
  jointly continuous (Tau Ceti's
  `Projectivization.continuousAt_linearProjection`).
- `ProjectiveBundle.projection`, the projection as a continuous map (a
  declaration named `ProjectiveBundle.proj` would take over the field
  notation `p.proj`); over a compact base, for `RCLike 𝕜` and
  finite-dimensional `G`, `CompactSpace` is the instance
  `FiberBundle.compactSpace_totalSpace`; `T2Space` over a Hausdorff base
  is Tau Ceti's instance `TauCeti.FiberBundle.t2Space_totalSpace` (the
  fibre is compact Hausdorff, Tau Ceti's
  `Topology/Algebra/Projectivization.lean`).
- `ProjectiveBundle.map`, the map induced by a fibrewise linear isomorphism
  continuous on total spaces, a homeomorphism over `B`; and
  `ProjectiveBundle.pullbackHomeomorph (f : C(B', B))`, identifying
  `ProjectiveBundle 𝕜 G (f *ᵖ E)` with the pull-back of `ProjectiveBundle 𝕜 G E`
  along `f`, with the map `ProjectiveBundle.pullbackMap f` to
  `ProjectiveBundle 𝕜 G E` over `f`.
- For a direct sum, `ProjectiveBundle.inl` and `ProjectiveBundle.inr`, the
  closed embeddings of `P(E₁)` and `P(E₂)` into `P(E₁ ×ᵇ E₂)`, with disjoint
  ranges; and `ProjectiveBundle.inlRetraction`, the retraction of the
  complement of the range of `inr` onto `P(E₁)`, which for
  `[NormedAlgebra ℝ 𝕜]` is a deformation retraction through the lines
  spanned by $v_1+tv_2$, $t\in[0,1]$
  (`homotopic_inlCompl_comp_inlRetraction`, `inlHomotopyEquiv`).

The file imports *Symplectic vector bundles*'
`Topology/VectorBundle/ZeroSet.lean`, for the closedness of zero sets.

The instance `FiberBundle.compactSpace_totalSpace`, compactness of the total
space of a fibre bundle with compact fibre over a compact base, is Tau Ceti's,
in `TauCeti/Topology/FiberBundle/Proper.lean`, which this file imports.

### `LinearAlgebra/Projectivization/Basic.lean`

Algebraic lemmas on Tau Ceti's `Projectivization.normalizedRep φ x`, the
representative of a point `x` of `ℙ K V` on which a linear form `φ` is `1`,
which Tau Ceti's file of the same path defines with its API (that a
nonzero vector of a line spans it is Tau Ceti's
`Projectivization.mem_submodule_iff`). The path is that of Tau Ceti's file
with `linearProjectionDomain`, which it imports.

### `Topology/Algebra/Projectivization.lean`

`Projectivization.continuousOn_normalizedRep`, that for a continuous `φ` the
normalized representative is continuous on `linearProjectionDomain φ`, is
Tau Ceti's, in its file of the same path, with
`isOpen_linearProjectionDomain`.

### `Topology/Algebra/Module/Equiv/Submodule.lean`

`ContinuousLinearMap.equivMapOfLeftInverse`: a continuous linear map with a
continuous left inverse restricts to a continuous linear equivalence of a
submodule onto its image, the continuous form of Mathlib's
`Submodule.equivMapOfInjective`. The path is that of Mathlib's file with
`ContinuousLinearEquiv.ofSubmodules`.

### `Analysis/LocallyConvex/SeparatingDual.lean`

`SeparatingDual.of_injective`: a topological module with an injective
continuous linear map into one with separating dual has separating dual.

### Separating duals of the fibres

Tau Ceti's `TauCeti.separatingDual_fiber`: for `b : B`, the fibre `E b` of a
vector bundle with model `F` has separating dual when `F` has, through the
trivialization at `b`. With Tau Ceti's `VectorBundle.isTopologicalAddGroup`
and `VectorBundle.continuousSMul`, it gives the fibres `E b` the instances
that `Projectivization.Tautological 𝕜 (E b)` needs.

### `Topology/VectorBundle/ProjectiveBundle/Tautological.lean`

- `Projectivization.Tautological 𝕜 V : ℙ 𝕜 V → Type`, `ℓ ↦ ℓ.submodule`, the
  tautological line over the projective space of a topological vector space
  `V` (not only a normed one, since the fibres `E b` are not normed), a vector
  bundle with model `𝕜` under `[SeparatingDual 𝕜 V]`, trivialized over the affine
  open set of a nonzero continuous functional `φ` by `v ↦ φ v`. And
  `Projectivization.tautologicalComplZeroHomeomorph`: the complement of its
  zero section is homeomorphic to `{v : V // v ≠ 0}` by `v ↦ ([v], v)`.
  Tau Ceti's `finiteGrassmannian.Tautological 𝕜 1 N` lives on a
  Grassmannian of coordinate spaces, not on `ℙ 𝕜 V` for every `V`, which the
  fibres `ℙ 𝕜 (E b)` of a projective bundle need.
- `SymplecticGeometry.Bundle.ProjectiveBundle.Tautological 𝕜 G E`, the
  tautological line over `ProjectiveBundle 𝕜 G E`, with fibre `p.2.submodule`
  over `p`, a vector bundle with model `𝕜`, with the continuous inclusion
  into the pull-back of `E` along `projection`. Its restriction to the fibre over
  `b` is `Projectivization.Tautological 𝕜 (E b)`; its pull-backs along
  `ProjectiveBundle.map`, `pullbackMap`, `inl` and `inr` are the tautological
  lines of the source, by fibrewise isomorphisms continuous on total spaces.

The topology of the second line is Tau Ceti's `TauCeti.subbundleTopology`
(`Topology/VectorBundle/Subbundle.lean`), for the lines as subspaces of the
fibres of that pull-back. The file imports the three files above.

### Tau Ceti's Euler class and Gysin files

The library uses these declarations of Tau Ceti, which it had copied from
Tau Ceti's main branch (commit `aa1b4e9e2a`, later than the pinned
`c9d170eed5a8`, which has all of them too) before the version then pinned
had them; the move to `c9d170eed5a8` (#2025) deleted the copies.

- `Topology/VectorBundle/Smul.lean`:
  `TauCeti.VectorBundle.totalSpaceHomotopyEquiv`, the projection of a real
  vector bundle as a homotopy equivalence.
- `Topology/VectorBundle/EulerClass.lean`: `TauCeti.zeroSectionComplProjHom`
  and the exact sequence of the Thom pair with `Hᵐ(B)` in place of `Hᵐ(E)`.
- `Topology/VectorBundle/Thom/Isomorphism.lean`: `TauCeti.eulerClass_thomMap`.
- `Topology/VectorBundle/Thom/Gysin.lean`:
  `TauCeti.exact_singularCup_eulerClass_singularCohomologyMap`, the
  exactness of the Gysin sequence at `Hᵐ(B)`.

### `AlgebraicTopology/Cohomology/PairChangeOfCoefficients.lean`

The changes of coefficients of `ChangeOfValues.lean`, `LinearCongr.lean` and
Tau Ceti's `singularCohomologyChainCoefficientMap`, for the cohomology of a
pair, in the namespace `TopPair`: Tau Ceti's
`TopPair.singularCohomologyChainCoefficientMap`
(`TauCeti/AlgebraicTopology/Cohomology/Relative.lean`), and the library's
`singularCohomologyValueMap` and `singularCohomologyLinearCongr`, with
`_naturality` (they commute with `TopPair.singularCohomologyMap f`; for
`singularCohomologyValueMap` this is Tau Ceti's
`TopPair.singularCohomologyMap_comp_homologyMap_linearYonedaObjMap`) and
their compatibility with `TopPair.singularCohomologyπ`.

### `Topology/VectorBundle/Thom/ChangeOfCoefficients.lean`

The three changes of `PairChangeOfCoefficients.lean` carry Thom classes to
Thom classes (`TauCeti.IsThomClass.singularCohomologyChainCoefficientMap`,
`…LinearCongr`, Tau Ceti's `TauCeti.IsThomClass.homologyMap_linearYonedaObjMap`
for the values, and their combination
`TauCeti.IsThomClass.uliftIntegralCohomologyEquiv`); that combination
commutes with `TauCeti.eulerClass`
(`TauCeti.eulerClass_uliftIntegralCohomologyEquiv`). Imports
`PairChangeOfCoefficients.lean`.

### `Topology/VectorBundle/Thom/CupEulerClass.lean`

The Gysin step of the Thom argument above, for any real vector bundle and
coefficients: `TauCeti.injective_singularCup_eulerClass`,
`TauCeti.surjective_singularCup_eulerClass` and
`TauCeti.bijective_singularCup_eulerClass`, cup product with `e(u)` when
the Thom map of `u` is injective, surjective or bijective and the cohomology
of `E₀` vanishes in the degree below the target, in the target, or both; and
`TauCeti.bijective_integralCup_complexEulerClass`, the bijective case for
`complexEulerClass` over a compact base, in `TopCat.integralCohomology`.
Imports `Thom/ChangeOfCoefficients.lean`, `IntegralCohomologyULift.lean`
and Tau Ceti's `Thom/Gysin.lean` and `Orientation/Complex/EulerClass.lean`.

### `AlgebraicTopology/Cohomology/ComplSingleton.lean`

- `TauCeti.isZero_singularCohomology_complSingleton_subtype_of_ne`: for a
  real normed space `F` of finite dimension `d` and `x : F`,
  `Hᵐ(F ∖ {x}; R, N) = 0` for `m ≠ 0` and `m + 1 ≠ d`, for projective `R`.
  It serves `ChernClass/ProjectiveSpace.lean`, where the deleted tautological
  line is `{v : V // v ≠ 0}`.

### `Topology/VectorBundle/Complex/ChernClass/ProjectiveSpace.lean`

For a complex vector space `V` with `finrank ℂ V = n + 1`:

- `Projectivization.hyperplaneClass V := -(uliftIntegralCohomologyIso _ 2).hom
  (complexEulerClass ℂ (Projectivization.Tautological ℂ V) _)`, in degree
  two.
- `Projectivization.bijective_zsmul_hyperplaneClass_pow`: for `k ≤ n`,
  `m ↦ m • h ^ k` is a bijection from `ℤ` onto `H^{2k}(ℙ ℂ V; ℤ)` (powers
  in `EvenIntegralCohomology`, read in degree `k`); the proof is the Thom
  argument above.
- `Projectivization.hyperplaneClass_pow_eq_zero`: `h ^ (n + 1) = 0`, since
  `H^{2n+2}` vanishes (Tau Ceti's `isZero_singularCohomology_of_lt`,
  transported along a linear equivalence `V ≃ (Fin (n + 1) → ℂ)` and
  `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`).
- `Projectivization.evenIntegralCohomologyEquiv`, the ring isomorphism
  `ℤ[X] ⧸ (X ^ (n + 1)) ≃+* EvenIntegralCohomology (ℙ ℂ V)` sending `X` to
  `h`; the even degrees above `2n` vanish as above.
- `Projectivization.hyperplaneClass_map`: the map of projective spaces
  induced by a linear injection `V →ₗ[ℂ] W` pulls `h` back to `h`; for a
  linear equivalence this carries the results above from one fibre of a
  projective bundle to another.

### `Topology/VectorBundle/Complex/ChernClass/Basic.lean`

In the namespace `SymplecticGeometry.Bundle`, for a complex vector bundle
`E` with model `G` over `B : Type`, with `n := finrank ℂ G`:

- `projectiveBundleClass G E`, the class $x=-e(S)$ of
  `ProjectiveBundle.Tautological ℂ G E`, in degree two, the image of its
  `complexEulerClass` under `uliftIntegralCohomologyIso`, negated; its
  restriction to each fibre, read through the trivialization there, is
  `hyperplaneClass G`.
- `chernClass G E k : (TopCat.of B).integralCohomology (2 * k)`, defined
  from the inverse of `TopCat.integralLerayHirsch` for the classes $x^i$, $i<n$, applied to
  $-x^n$ when the Leray–Hirsch map is bijective, `1` for `k = 0`, and `0`
  for `k > n` and where the map is not bijective; with `chernClass_def`.
- `totalChernClass G E : TopCat.EvenIntegralCohomology (TopCat.of B)`, the
  sum of the `evenIntegralCohomologyOf _ k (chernClass G E k)` for
  `k ≤ n`; with `totalChernClass_def`.
- Under `[CompactSpace B]`: `sum_chernClass_mul_projectiveBundleClass_pow`,
  the relation $\sum_{i\le n}\pi^*c_i\,x^{n-i}=0$ in
  `EvenIntegralCohomology (TopCat.of (ProjectiveBundle ℂ G E))`;
  `chernClass_eq_of_sum_mul_pow_eq_zero`, the uniqueness: classes $a_i$
  with $a_0=1$ satisfying the relation are the Chern classes;
  `injective_projectiveBundle_proj`, the injectivity of $\pi^*$ in every
  degree, for $E$ of positive rank.
- `chernClass_zero` (`= 1`), `chernClass_eq_zero_of_finrank_lt`, and
  `chernClass_one_eq_complexEulerClass` for a line bundle (`n = 1`) over a
  compact base:
  `chernClass G E 1 = (uliftIntegralCohomologyIso _ 2).hom
  (complexEulerClass G E _)`, from the relation and the injectivity of $\pi^*$.

### `Topology/VectorBundle/Complex/ChernClass/Naturality.lean`

- `chernClass_pullback (f : C(B', B))`, with `B` and `B'` compact: the
  classes of `f *ᵖ E` are the pull-backs, since `pullbackMap` carries the
  tautological class and the relation, and uniqueness applies;
  `totalChernClass_pullback`, through `evenIntegralCohomologyMap`.
- `chernClass_congr`: a complex-linear fibrewise isomorphism continuous on
  total spaces preserves the classes, through `ProjectiveBundle.map`.
- `chernClass_trivial`: the classes of `Bundle.Trivial B G` vanish in
  positive degree, pulled back from a point; `totalChernClass_trivial`.

### `Topology/VectorBundle/Complex/ChernClass/Whitney.lean`

- `totalChernClass_prod`, with `B` compact:
  `totalChernClass (G₁ × G₂) (E₁ ×ᵇ E₂) = totalChernClass G₁ E₁ *
  totalChernClass G₂ E₂`, by Hatcher's argument above: the relations of
  $E_1$ and $E_2$, pulled back to $P(E_1\oplus E_2)$, vanish on the
  complements of the ranges of `inr` and `inl` (by `inlRetraction`, its
  mirror and naturality), so they lift to relative classes, and their
  relative cup product lies in the cohomology of
  $(P,P)$, which is zero.
- `chernClass_prod`, the same in degree `k`, as a sum of `integralCup`s.

### `Topology/VectorBundle/ProjectiveBundle/Splitting.lean`

For `E` of rank `n + 1` over a compact Hausdorff `B`:

- `ProjectiveBundle.tautologicalComplement 𝕜 G E`, for `RCLike 𝕜`, the
  orthogonal complement of the tautological line in the pull-back of `E` to
  `P(E)`, for the Hermitian metric pulled back from a fibrewise injection of
  `E` into a trivial bundle
  (`TauCeti.exists_continuous_injective_fin_of_compactSpace`), as the range
  of the difference of two orthogonal projections (Tau Ceti's
  `rangeVectorBundle`), a complex vector bundle of rank `n` for `𝕜 = ℂ`;
- `ProjectiveBundle.pullbackEquivTautologicalProdComplement`, the
  complex-linear fibrewise isomorphism, continuous on total spaces, of the
  pull-back of `E` with `Tautological ×ᵇ tautologicalComplement`.

With `injective_projectiveBundle_proj` this is the splitting principle in the
one-step form that the inductions below use; `P(E)` is again compact
Hausdorff.

### `AlgebraicTopology/Singular/Kunneth/Connecting.lean`

The connecting morphism on the cross product of the pairs of the file below,
in the second factor, which no file of the library uses any more (#15896):
`TopCat.singularHomologyCrossRelPair_comp_singularHomologyδ_comp_singularHomologyπ`,
that the connecting morphism of `(X × Y, A × Y ∪ X × B)`, followed by the map
to `Hₙ'(A × Y ∪ X × B, A × Y)`, sends `a × b` to `(-1) ^ p` times the image of
`TopCat.singularHomologyCrossRel` of `a` and `δ b` under
`TopPair.prodExcisionFst`. It is a file of its own, beside
`RelativePair.lean`, which it imports.

### `AlgebraicTopology/Singular/Kunneth/RelativePair.lean`

The homology cross product of two pairs, for the Whitney file below:
`TopCat.singularHomologyCrossRelPair`,
`Hₚ(X, A; R) ⊗ H_q(Y, B; S) ⟶ Hₙ(X × Y, fst⁻¹(A) ∪ snd⁻¹(B); R ⊗ S)`, built
from Tau Ceti's shuffle map `TopCat.shufflePair`, with `_def`,
`singularHomologyCrossRelPair_naturality`, and its compatibility with
`TopCat.singularHomologyCrossRel`
(Tau Ceti's `singularHomologyCrossRel_comp_singularHomologyMap`) and with
`TopCat.singularHomologyCross`
(Tau Ceti's `singularHomologyCross_comp_singularHomologyπ_union`).
It uses these Tau Ceti files, of which the library had copies until the
move to `c9d170eed5a8` (#2025):

- `AlgebraicTopology/Singular/Kunneth/Pair.lean`: `TopCat.shufflePair`
  with its characterization and naturality. Tau Ceti's file also has
  the quasi-isomorphism results, such as `TopCat.quasiIso_shufflePair`.
- `AlgebraicTopology/Singular/Excision.lean`: `TopPair.prodUnionTripleFst`
  and `TopPair.prodExcisionFst`.
- `AlgebraicTopology/Singular/Relative.lean`:
  `TopPair.singularChainComplexπ_comp_singularChainComplexMap_of_fst_eq_id`.

### `AlgebraicTopology/Cohomology/Cup/RelativeKronecker.lean`

The Kronecker pairing of the relative cross products, for the Whitney file
below: `TopCat.singularHomologyCrossRelPair_comp_singularKronecker_singularRelativeCross`,
`⟨a × b, x × y⟩ = μ (⟨a, x⟩ ⊗ ⟨b, y⟩)` for Tau Ceti's
`TauCeti.singularRelativeCross` and `TopCat.singularHomologyCrossRelPair`,
with no sign. For coefficient morphisms `u : T ⟶ R ⊗ S` it adds
`TopCat.singularRelativeCup_eq_singularCohomologyChainCoefficientMap_singularRelativeCup` and
`TopCat.singularKronecker_singularRelativeCupPullback_fst_snd`, and the form
for local classes, `TauCeti.singularKronecker_complZeroPairCross`, with
coefficients in modules, which applies to the cup data of
`eulerClass_thomClassOfModel_prod`. The file is in `Cup/`, next to Tau Ceti's
`Cup/Relative.lean`, and not in a folder `Cohomology/CrossProduct/`, which
would be named like Tau Ceti's file `Cohomology/CrossProduct.lean`. Its chain-level
steps, the shuffle map of the pairs into the small chains
(`TopCat.shuffleSmallPair`) and the relative Eilenberg–Zilber homotopy
(`TopCat.shuffleAlexanderWhitneyPairHomotopy`), are public and sit in
`Singular/Kunneth/RelativePair.lean`, which the file imports.

### `AlgebraicTopology/SimplicialSet/TripleAcyclicModels.lean`

Acyclic models for three factors of simplicial chains, which the
associativity of the cross product of pairs needs:
`SSet.tripleTensorChainComplexHomotopy`, a chain homotopy between two
natural families of chain maps
`(C(K; R) ⊗ C(L; S)) ⊗ C(M; T) ⟶ C((K ⊗ L) ⊗ M; U)` that agree in degree
zero, and `SSet.tripleTensorChainComplexHomotopy_hom_naturality`. It adds
the cone `SSet.stdSimplex.tripleProdConeChain` on the chains of
`(Δ[a] ⊗ Δ[b]) ⊗ Δ[c]` and `SSet.tripleTensorChainComplexXDesc`, the maps
out of a triple tensor product of chain groups.

### `AlgebraicTopology/SimplicialSet/ShuffleAssoc.lean`

The chain-level associativity of Tau Ceti's shuffle map, from the file
above: `SSet.shuffleAssocHomotopy`, a chain homotopy between the two
iterated shuffle maps
`(C(K; R) ⊗ C(L; S)) ⊗ C(M; T) ⟶ C(K ⊗ (L ⊗ M); R ⊗ (S ⊗ T))`, with the
parenthesization and associators of `TopCat.singularHomologyCross_assoc`,
and `SSet.shuffleAssocHomotopy_hom_naturality`.

### `Algebra/Homology/Monoidal/SplitMono.lean`

`HomologicalComplex.isSplitMono_tensorHom_f`: the tensor product of two
maps of complexes that are split monomorphisms in each degree is one in each
degree, so that Tau Ceti's `shortExact_tensorRightShortComplex` applies to a
short exact sequence of singular chains already tensored with a complex, as
the file below needs.

### `AlgebraicTopology/Singular/Kunneth/Assoc.lean`

The associativity of the cross product of pairs of `Kunneth/RelativePair.lean`,
from the homotopy of `SimplicialSet/ShuffleAssoc.lean`:
`TopCat.singularHomologyCrossRelPair_assoc`, that the
map induced by the coefficient associator and by the associator
`(X × Y) × Z ≅ X × (Y × Z)` sends `(a × b) × c` to `a × (b × c)`, with no sign;
and `TopCat.singularHomologyCrossRelPair_uliftTensorSelfIso_assoc`, the same
with coefficients in `ULift ℤ` multiplied by
`(ModuleCat.uliftTensorSelfIso ℤ).hom`, for
`SymplecticGeometry.localHomologyCross_assoc` in the file below. The
chain-level steps are `TopCat.shuffleAssocHomotopy`, the homotopy of
`SSet.shuffleAssocHomotopy` on singular chains, and
`TopCat.shufflePairAssocHomotopy`, its descent to the relative chains.

### `AlgebraicTopology/Singular/LocalHomology/Orientation/Cross/Basic.lean`

The cross product of local orientations, for the Whitney file below:
`SymplecticGeometry.localHomologyCross`, the cross product of the pairs
`(X, X ∖ {x})` and `(Y, Y ∖ {y})` read in the local homology of `X × Y` at
`(x, y)` with the coefficients multiplied by `ModuleCat.uliftTensorSelfIso ℤ`;
`SymplecticGeometry.isLocalOrientation_localHomologyCross`, that it carries local
orientations of vector spaces to a local orientation; and
`TauCeti.LocalOrientation.cross`, with `cross_neg_left`, `cross_neg_right`,
and the naturality `cross_map_complZeroPairIso`. The sign
`(-1) ^ ((m + 1) * (n + 1))` comparing it with
`TauCeti.LocalOrientation.prod` (`coe_cross_eq_neg_one_pow_smul`) is in
`Cross/Sign.lean`, from Tau Ceti's
`TauCeti.localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod`.

### `AlgebraicTopology/Singular/MayerVietoris/Connecting.lean`

Tau Ceti's Mayer–Vietoris connecting morphism read through the pair of
one piece, for reading the ordered product with the line on the sheets
(`Orientation/Sheets.lean`) through the sphere generator:
`TopCat.mayerVietorisδ_eq_singularHomologyδ_left`, the composite of
`Hₙ(X) ⟶ Hₙ(X, V)`, the inverse of the excision map of
`TopPair.excisionMap U V` and the connecting morphism of
`TopPair.interPair U V`, with sign `1`, ending with the map induced by
`TopPair.interPairSndIso U V`, the homeomorphism
`TopPair.interPairSndHomeomorph U V` from the subspace of
`TopPair.interPair U V` onto `U ∩ V`, which `Singular/PairMap.lean` defines;
`TopCat.mayerVietorisδ_eq_neg_singularHomologyδ_right`, the same through
`(V, U ∩ V)` with sign `-1`; and
`TopCat.reducedMayerVietorisδ_succ_eq_singularHomologyδ_left` for the
reduced morphism in positive degrees. They come from the simplicial-set
statements `SSet.mayerVietorisδ_comp_homologyMap_of_fst` and `_of_snd`.
`TopCat.singularHomologyπ_ofSubset_inter_eq_add` puts the two pieces
together: `Hₙ(X) ⟶ Hₙ(X, U ∩ V)` is the sum of the two excision composites,
each followed by the inclusion of its pair into `(X, U ∩ V)`.

### `AlgebraicTopology/Singular/LocalHomology/Orientation/Suspension.lean`

The sphere suspension read in the pair `(E, E ∖ {0})`, for the sheets of
`Orientation/Sheets.lean`. For an orthonormal basis `b` of `E` of dimension `m + 2`,
`p` its last vector, `E ∖ {0}` is covered by `SymplecticGeometry.complRay p` and
`SymplecticGeometry.complRay (-p)`, the points off the open rays through `p` and
`-p`. `SymplecticGeometry.mayerVietorisδ_singularHomologyδ_localOrientation`: the
Mayer–Vietoris connecting morphism of this cover sends the boundary of the
local orientation selected by `b.toBasis.orientation` to the image of the
boundary of the one of `(ℝ ∙ p)ᗮ` selected by
`b.orthogonalLast.toBasis.orientation`, under
`SymplecticGeometry.complZeroOrthogonalInclusion p`, with sign `1` for every `m`;
`SymplecticGeometry.singularHomologyComplSingletonIsoOfOrientation_inv_singularHomologyδ_mayerVietorisδ`
is the same for the oriented local homology isomorphisms, with any
coefficients. The file imports Tau Ceti's `Singular/Sphere.lean` and
`LocalHomology/Orientation/Linear.lean`, and
`Topology/Homotopy/PuncturedStarConvex.lean`, which defines
`SymplecticGeometry.complRay` and `SymplecticGeometry.complZeroOrthogonalInclusion`.

### `Topology/VectorBundle/Orientation/Complex/Whitney.lean`

Tau Ceti now proves the integral Whitney formula for Euler classes of
complex bundles in its file of the same path, and the library has no file
for it:

- `TauCeti.complexEulerClass_prod`: `complexEulerClass (G₁ × G₂) (E₁ ×ᵇ E₂) =
  complexEulerClass G₁ E₁ ⌣ complexEulerClass G₂ E₂`, the cup product being
  `singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
  (ModuleCat.uliftTensorSelfIso ℤ).hom` on classes with values in `ULift ℤ`;
  the library's `TauCeti.integralCoeffComul_eq_uliftTensorSelfIso_inv`
  gives it with `integralCoeffComul`.

### `Topology/VectorBundle/Orientation/Complex/Tensor.lean`

- The Euler class of a tensor product of complex lines is the sum of their
  Euler classes over any base: Tau Ceti's
  `TauCeti.firstChernClass_tensorProduct_eq_add`, read through
  `firstChernClass_eq_complexEulerClass`.
- `Projectivization.complexEulerClass_twistCore_one`: on
  `ℙ ℂ (Fin (n + 1) → ℂ)`, the Euler class of Tau Ceti's
  `Projectivization.twistCore 1`, read through `uliftIntegralCohomologyIso`,
  is `hyperplaneClass`, since
  `twistCore (-1)` is the tautological line (`twistTransition_neg_one_mul`)
  and `twistCore 1 ⊗ twistCore (-1)` is trivial (`twistTransition_add`).
  *Projective hypersurfaces* uses this to read the page's $h$.

### `Topology/VectorBundle/FiniteRank/Tensor.lean`

Beside Tau Ceti's `FiniteRank/Tensor.lean`, in Tau Ceti's terms only. Tau
Ceti's file has:

- `TauCeti.FiniteRankBundleCore.tensorFiberEquiv` and
  `continuous_tensorFiberEquiv`: the fibres of `FiniteRankBundleCore.tensor A D`
  are the tensor products of the fibres of `A` and `D`, through
  `TauCeti.piTensorEquiv`, continuously into Tau Ceti's tensor product
  bundle.

### `Topology/VectorBundle/Complex/ChernClass/EulerClass.lean`

- `chernClass_finrank_eq_complexEulerClass`: for `finrank ℂ G = r + 1` and
  `B` compact Hausdorff, `chernClass G E (r + 1)` is the image of
  `complexEulerClass G E _` under `uliftIntegralCohomologyIso` (degrees
  `2 * (r + 1) = 2 * r + 2`). By induction on `r` with the splitting
  principle: for lines `chernClass_one_eq_complexEulerClass`, and
  for `L ×ᵇ Q` both sides are products, by `chernClass_prod` (the top term)
  and `TauCeti.complexEulerClass_prod`, compared by
  `uliftIntegralCohomologyIso_singularCup`.

### `Topology/VectorBundle/Complex/ChernClass/FirstChernClass.lean`

- `chernClass_one_eq_firstChernClass`: for `B` compact Hausdorff,
  `chernClass G E 1 = (uliftIntegralCohomologyIso _ 2).hom
  (firstChernClass G E)`. By induction on the rank with
  the splitting principle: both sides are additive on `L ×ᵇ Q`, the first
  by `chernClass_prod`, the second by Tau Ceti's
  `TauCeti.firstChernClass_prod_eq_add`; on
  lines both are `complexEulerClass` (`firstChernClass_eq_complexEulerClass`).
  Rank zero: both vanish (`chernClass_eq_zero_of_finrank_lt`, and Tau Ceti's
  `TauCeti.firstChernClass_eq_zero_of_finrank_eq_zero`).

### `Geometry/Manifold/Orientation/EulerCharacteristic.lean`

For a compact Hausdorff boundaryless smooth manifold `M` modelled on `E`
with `finrank ℝ E = m + 1` and `o : TauCeti.Manifold.Orientation I M (Fin (m + 1))`:

- `TauCeti.Manifold.Orientation.sectionIndex_eq_sign_det_vectorFieldChartDerivative'`:
  for a continuous vector field `X` and a zero `z` at which
  `vectorFieldChartDerivative I X z` is invertible, the local index of `X`
  for `o.toVectorBundleOrientation` and `o.toHomologicalOrientation` is the
  sign of its determinant;
- `TauCeti.Manifold.Orientation.evalFundamentalClass_eulerClass_eq_sum_finrank_singularHomology`:
  the Euler class of `o.toVectorBundleOrientation` evaluated on the
  fundamental class of `o.toHomologicalOrientation` is
  $\sum_{i\le m+1}(-1)^i\dim_k H_i(M;k)$ for any division ring `k`; and
  `TauCeti.Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar_of_finiteCWType`,
  the same with `TauCeti.eulerChar M` under a finite CW type instance
  argument, which `TauCeti.FiniteCWType.of_isManifold` supplies. Both come
  from a Morse function, a Riemannian metric and the three Tau Ceti results
  above.

Dimension zero is excluded, as in Tau Ceti's homological orientations; odd
dimensions are included (both sides vanish).

### Files of the extension

The last three serve *The extension for `auxiliary/first-chern-class.md`*
above. The others are general results on covering dimension and on vector
bundles that serve no milestone (*Finite trivializing covers*, above).
Neither Mathlib nor Tau Ceti has a file or folder at these paths.

#### `Topology/CoveringDimension/Basic.lean`

In the namespace `TauCeti`, for a topological space `X`:

- `HasCoveringDimensionLE.exists_shrinking_of_subset_iUnion`: in a normal
  space, for `K` closed with `HasCoveringDimensionLE K n` and a finite
  family `U` of open sets covering `K`, there are open `V i ⊆ U i`
  covering `K` with every point of `X` in at most `n + 1` of them (the
  shrinking step above, with Mathlib's
  `exists_subset_iUnion_closure_subset`).

#### `Topology/CoveringDimension/Union.lean`

`TauCeti.hasCoveringDimensionLE_iUnion`: for a finite family of closed
sets with the bound for `n`, so has their union. Munkres, Theorem 50.2.

#### `Topology/CoveringDimension/Euclidean.lean`

`IsCompact.hasCoveringDimensionLE_finrank`: in a finite-dimensional real
normed space `E`, every compact set `K` has
`HasCoveringDimensionLE K (finrank ℝ E)`, by
the colouring of cubes above, in `Fin n → ℝ` with the sup norm and then
through a linear equivalence. The colouring and its properties (open
pieces, disjoint within a colour, of diameter at most the scale, every point
coloured) are public lemmas of the file.

#### `Topology/CoveringDimension/SigmaCompact.lean`

`exists_isSubordinate_card_finsupport_le`: in a Hausdorff, locally compact,
σ-compact space all of whose compact subsets satisfy the bound for `n`,
every open cover `U : ι → Set X` of `X` has a refinement `c : κ → ι` with a
partition of unity `ρ : PartitionOfUnity κ X univ` subordinate to `U ∘ c`
and `(ρ.finsupport x).card ≤ 3 * (n + 1)` for every `x`. The proof takes
Mathlib's `CompactExhaustion` and the shells above.

#### `Geometry/Manifold/CoveringDimension.lean`

`IsCompact.hasCoveringDimensionLE_finrank_of_chartedSpace`: for a charted space
`[ChartedSpace H M]` with a model `I : ModelWithCorners ℝ E H` and
`[FiniteDimensional ℝ E]`, in a Hausdorff `M`, every compact set satisfies
`HasCoveringDimensionLE K (finrank ℝ E)`: finitely many compact subsets of chart
sources cover it, each satisfies the bound through the embedding of the
source into `E` by `I ∘ chartAt`, and `hasCoveringDimensionLE_iUnion` puts them
together.

#### `Topology/VectorBundle/FiniteTrivializingCover.lean`

In the namespace `SymplecticGeometry.Bundle`, for a vector bundle `E` over
`B` with model `F` over a nontrivially normed field `𝕜`:

- `HasFiniteTrivializingCover 𝕜 F E : Prop`: some
  `s : Finset (Trivialization F (π F E))` has `e.IsLinear 𝕜` for every
  `e ∈ s` and `⋃ e ∈ s, e.baseSet = univ`; with
  `hasFiniteTrivializingCover_def`.
- `HasFiniteTrivializingCover.of_compactSpace`, from finitely many of the
  `trivializationAt`.
- `HasFiniteTrivializingCover.of_card_finsupport_le`: from a partition of
  unity `ρ` of `univ` subordinate to the base sets of linear
  trivializations `e : κ → Trivialization F (π F E)`, with
  `(ρ.finsupport x).card ≤ N` for all `x`, through Tau Ceti's
  `PartitionOfUnity.gapTrivialization`, as above.
- `HasFiniteTrivializingCover.exists_continuous_injective_fin`: over a
  normal base, a fibrewise injection into some `Fin N → 𝕜`, continuous on
  the total space, from Tau Ceti's
  `exists_continuous_injective_pi_of_iUnion_baseSet`, as
  `TauCeti.exists_continuous_injective_fin_of_compactSpace` does it.

#### `Geometry/Manifold/VectorBundle/FiniteTrivializingCover.lean`

`HasFiniteTrivializingCover.of_chartedSpace`: every vector bundle over a
Hausdorff σ-compact charted space with a finite-dimensional model `I` has a
finite trivializing cover, from `exists_isSubordinate_card_finsupport_le`
(applied to the base sets of the `trivializationAt`), the previous file
and `IsCompact.hasCoveringDimensionLE_finrank_of_chartedSpace`. Mathlib's instances
make such a space locally compact, paracompact and normal.

#### `Topology/VectorBundle/ProjectiveBundle/ClassifyingMap.lean`

`SymplecticGeometry.Bundle.exists_fiberwise_tautological_fin`: over a
normal base, a line bundle with a finite trivializing cover is the
pull-back of the tautological line of some `ℙ 𝕜 (Fin N → 𝕜)`.

#### `Geometry/Manifold/Projectivization/HyperplaneClass.lean`

`Projectivization.complexManifoldEvalFundamentalClass_map_hyperplaneClass`,
the normalization of $h$ as stated above. It imports
`Topology/VectorBundle/Orientation/SectionIndex/ComplexLinear.lean` and
`Geometry/Manifold/Complex/HomologicalOrientation.lean`.

#### `Topology/VectorBundle/Complex/ChernClass/FirstChernClass.lean` (addition)

`Projectivization.firstChernClass_tautological`, as stated above. It needs
no manifold structure and no Euler sequence.

#### `Geometry/Manifold/Projectivization/ChernClass.lean` (addition)

`Projectivization.firstChernClass_tangentSpace`, as stated above; the file
then imports `ChernClass/FirstChernClass.lean`.

## What the part uses

- From *First Chern number*: `firstChernClass_eq_complexEulerClass` (#784), only in
  `ChernClass/FirstChernClass.lean`; the class `TauCeti.firstChernClass` and
  the determinant line `TauCeti.DetBundle` are Tau Ceti's.
- From *First Chern number*: its file
  `AlgebraicTopology/Singular/LocalHomology/OrientedChart.lean`, only in
  `Geometry/Manifold/Orientation/EulerCharacteristic.lean`, for
  `TauCeti.Manifold.Orientation.localHomologyMap_sub_toHomologicalOrientation`.
- From *Symplectic vector bundles*: `Bundle.Trivialization.fiberInclusionMap`
  (`Topology/FiberBundle/Basic.lean`), only in `LerayHirsch/Bundle.lean`.
- From Tau Ceti: integral cohomology and cup products
  (`AlgebraicTopology/Cohomology/IntegralCup.lean`, `Cup/Relative.lean`),
  the isomorphism `uliftIntIso` of `ULift ℤ` with `ℤ`, the multiplication
  `ModuleCat.uliftTensorSelfIso` of `ULift ℤ`
  (`Algebra/Category/ModuleCat/Monoidal/Unit.lean`),
  Leray–Hirsch for products (`LerayHirsch/`), the Mayer–Vietoris step of
  the Thom isomorphism, the Thom isomorphism, Euler classes of oriented and
  complex bundles and their Whitney formula for model classes, section
  indices, the additive cohomology of $\mathbb CP^n$ and its comparison with
  `ℙ ℂ (Fin (n + 1) → ℂ)`, trivial embeddings and complements of bundles,
  tensor products of bundles, `Projectivization.twistCore`, Morse functions
  and Poincaré–Hopf for their gradients; for the finite trivializing
  covers, its gap
  trivializations of a partition of unity
  (`Topology/FiberBundle/GapTrivialization.lean`,
  `Topology/VectorBundle/Countable.lean`) and its embedding of a bundle with
  finitely many trivializations into a trivial bundle.
- From *Projective hypersurfaces*, merged:
  `sectionIndex_eq_one_of_complexLinear`, only in
  `Geometry/Manifold/Projectivization/HyperplaneClass.lean`.
- From Mathlib: `FiberPrebundle`, `VectorBundle`, `Projectivization`,
  `DirectSum.GCommRing`, `Polynomial`.

## What later parts do with it

*Projective hypersurfaces* reads the page's $h$ through
`complexEulerClass_twistCore_one`, computes total Chern classes with
`totalChernClass_prod`, `totalChernClass_pullback` and `chernClass_congr`,
and gets $\chi(M)=\langle c_n(TM),[M]\rangle$ from
`chernClass_finrank_eq_complexEulerClass` and
`evalFundamentalClass_eulerClass_eq_eulerChar_of_finiteCWType`. Comparing the complex orientation
of $TM$ (`TauCeti.VectorBundleOrientation.complex`) with the manifold
orientation `TauCeti.complexManifoldOrientation` belongs to that part's
design.

*Complex blowup* computes $c_1$ of a blowup with
`TauCeti.firstChernClass_prod_eq_add`, `firstChernClass_pullback_coe`,
`firstChernClass_tautological` and `firstChernClass_tangentSpace`.

## Issues

Each issue is a few hundred lines, in an order where each issue's blockers
come before it. Issues 1, 2, 3, 5, 13 and 16 can start at once.

1. **Even integral cohomology ring.**
   `AlgebraicTopology/Cohomology/EvenIntegralCohomology.lean`.
2. **Integral cohomology with values in `ULift ℤ`.**
   `AlgebraicTopology/Cohomology/IntegralCohomologyULift.lean`, with
   `AlgebraicTopology/Cohomology/ChangeOfValues.lean`.
3. **Leray–Hirsch: the Mayer–Vietoris step.**
   `AlgebraicTopology/Cohomology/LerayHirsch/MayerVietoris.lean`.
4. **Leray–Hirsch for bundles with a finite trivializing cover.**
   `AlgebraicTopology/Cohomology/LerayHirsch/Bundle.lean`. Waits for 3.
5. **The projective bundle.** `Topology/VectorBundle/ProjectiveBundle/Basic.lean`.
6. **Tautological lines.** `Topology/VectorBundle/ProjectiveBundle/Tautological.lean`.
   Waits for 5.
7. **The cohomology ring of $\mathbb CP^n$.**
   `ChernClass/ProjectiveSpace.lean`. Waits for 1, 2 and 6.
8. **Definition of the Chern classes.** `ChernClass/Basic.lean`. Waits for
   2, 4 and 7.
9. **Naturality.** `ChernClass/Naturality.lean`. Waits for 8.
10. **Whitney sum formula.** `ChernClass/Whitney.lean`. Waits for 9.
11. **Integral Whitney formula for Euler classes.**
    `Topology/VectorBundle/Orientation/Complex/Whitney.lean`. Waits for 2.
12. **Euler class of a tensor product of lines, and $\mathcal O(1)$.**
    `Topology/VectorBundle/Orientation/Complex/Tensor.lean`. Waits for 2
    and 7.
13. **Determinant of a direct sum.** Tau Ceti's `TauCeti.DetBundle.prodEquiv`
    compares the determinant lines.
14. **Splitting principle.**
    `Topology/VectorBundle/ProjectiveBundle/Splitting.lean`. Waits for 8.
15. **Top class and first class.** `ChernClass/EulerClass.lean` and
    `ChernClass/FirstChernClass.lean`. Waits for 2, 10, 11, 12, 13, 14 and
    *First Chern number*'s #784 (the second file only; it may be split
    off if #784 is not merged).
16. **Euler characteristic formula.**
    `Geometry/Manifold/Orientation/EulerCharacteristic.lean`.

The issues of the extension for `auxiliary/first-chern-class.md` follow.
Issues 1–16 are merged, so these wait for no part; 17, 22 and 26 can start
at once.

17. **Covering dimension.** `Topology/CoveringDimension/Basic.lean`.
18. **Covering dimension of a finite union.**
    `Topology/CoveringDimension/Union.lean`. Waits for 17.
19. **Covering dimension of Euclidean compacta.**
    `Topology/CoveringDimension/Euclidean.lean`. Waits for 17.
20. **Partitions of unity of bounded order on σ-compact spaces.**
    `Topology/CoveringDimension/SigmaCompact.lean`. Waits for 17.
21. **Covering dimension of compact subsets of manifolds.**
    `Geometry/Manifold/CoveringDimension.lean`. Waits for 18 and 19.
22. **Finite trivializing covers.**
    `Topology/VectorBundle/FiniteTrivializingCover.lean`.
23. **Finite trivializing covers over manifolds.**
    `Geometry/Manifold/VectorBundle/FiniteTrivializingCover.lean`. Waits for
    20, 21 and 22.
24. **The tensor formula over a finite trivializing cover.** The
    generalization of `ClassifyingMap.lean` and of
    `complexEulerClass_tensorProduct`, with their uses. Waits for 22.
    Tau Ceti's `TauCeti.firstChernClass_tensorProduct_eq_add` has since
    replaced the tensor formula.
25. **The Whitney formula for $c_1$ over manifolds.**
    `Geometry/Manifold/VectorBundle/FirstChernClass.lean`. Waits for 23 and
    24. Tau Ceti's `TauCeti.firstChernClass_prod_eq_add` has since replaced
    it, and the file is removed.
26. **$c_1$ on projective space and the normalization of $h$.**
    `Geometry/Manifold/Projectivization/HyperplaneClass.lean` and the
    additions to `ChernClass/FirstChernClass.lean` and
    `Geometry/Manifold/Projectivization/ChernClass.lean`.

Issues 17–25 serve no milestone now. With 26 merged the milestone *First
Chern class of a complex vector bundle* is proved. *Complex blowup*'s
`ChernClass.lean` waits for 26, not for the part as a whole.
