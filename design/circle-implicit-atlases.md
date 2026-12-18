# Circle actions on implicit atlases

This is the detailed design of part 71 of `DESIGN.md`, *Circle actions on
implicit atlases*. It covers three items released by #17329:

- `JD0AN`, *Circle-equivariant implicit atlas* (statement `C5AZ4@1`);
- `3AW8M`, *Circle actions and the virtual fundamental class* (statement
  `7D8SJ@1`);
- `320JQ`, *Circle actions and homology groups* (statement `649FC@1`).

It also settles the question that `DESIGN.md` leaves to this file: which
models of chains the localization in homology uses, and how *Flow category
diagrams* (part 70) carries them in the data of a simplex of its
resolution.

Sources: Pardon [Pardon2016], §8 (Definitions 8.2.1, 8.3.1, 8.4.2, Lemmas
8.1.2–8.1.4, 8.5.1, Proposition 8.5.2, Theorems 8.5.3, 8.6.1, Corollary
8.6.2, §8.7 with Lemmas 8.7.4, 8.7.6, Proposition 8.7.11 and Theorem
8.7.13), and Appendix A.5 (Lemma A.5.5) for purity; A. Dress, *Zur
Spektralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178, which
Pardon's own model of equivariant chains follows and this design does not
need (Decision 1).

Paths of new files are under `SymplecticGeometry/`; Tau Ceti paths are
relative to `.lake/packages/TauCeti/TauCeti/`. All declarations of Tau Ceti
and Mathlib named below were checked against the pinned versions (Tau Ceti
`ee9a02b7a01f`).

## Conventions

Those of *Virtual techniques and Floer cohomology* in `DESIGN.md`. In
addition:

- **The circle.** The acting group is Mathlib's `Circle`, acting by
  `[MulAction Circle X] [ContinuousSMul Circle X]`. No second circle is
  introduced.
- **The universal space.** $ES^1$ is Tau Ceti's Milnor total space
  `TauCeti.MilnorTotalSpace Circle`, which is contractible
  (`TauCeti.MilnorTotalSpace.instContractibleSpace`) and on which
  `Circleᵐᵒᵖ` acts freely and jointly continuously (`instContinuousSMul`,
  `instIsCancelSMulOp`); since `Circle` is commutative, `Chains.lean` reads
  this as a left action of `Circle`. Equivariant homology $H^{S^1}_\bullet$
  of an $S^1$-pair $(Y,Y')$ is the singular homology of the pair of Borel
  constructions $((Y\times ES^1)/S^1,(Y'\times ES^1)/S^1)$.
- **The quotient.** $X/S^1$ is `MulAction.orbitRel.Quotient Circle X` with
  the quotient topology, and $\pi$ is its quotient map. Since `Circle` is
  compact, $\pi$ is proper and closed, so compact sets of $X/S^1$ are the
  images of the invariant compact sets of $X$, and the K-presheaves of
  this part on $X/S^1$ are K-presheaves on $X$ evaluated on invariant
  compact sets $\pi^{-1}(K)$.
- **Coefficients.** `R` is a commutative ring; the orders of the isotropy
  groups $\Gamma_\alpha$ and of the stabilizers $S^1_p$ ($p\in X$) are
  units of `R`, as hypotheses of the statements that need them.
- **Gradings.** Chain complexes of spaces are Tau Ceti's and Mathlib's
  `ChainComplex _ ℕ`. The equivariant chains of Decision 1 are a mapping
  cone, formed with Mathlib's `CochainComplex.mappingCone` after reading
  chains in degree $n$ in cochain degree $-n$, so they are
  `CochainComplex (ModuleCat R) ℤ`; their homology in chain degree $j$ is
  the cohomology in degree $-j$. The equivariant virtual complexes are
  formed, like Tau Ceti's `TauCeti.ImplicitAtlas.Core.virtualComplex`, as
  totals of interval diagrams (`TauCeti.IntervalDiagram.total`).

## What there is, and what is missing

- **Implicit atlases** (Tau Ceti, `Topology/ImplicitAtlas/`):
  `TauCeti.ImplicitAtlas.Core` with thickenings `T I`, actions `act I` of
  $\Gamma_I$, Kuranishi maps `kuranishi`, regular loci `regLocus` and
  footprint maps `footprintMap` (whose ranges are the sets $U_{IJ}$);
  `TauCeti.ImplicitAtlasWithBoundary` with its invariant closed
  `boundary I`; subatlases and shrinkings (`Subatlas.lean`,
  `Shrinking.lean`); local orientability
  `TauCeti.ImplicitAtlas.IsLocallyOrientable` (`LocallyOrientable/`).
- **Virtual complexes** (Tau Ceti): the deformation spaces
  (`DeformationSpace/`), the partial complexes
  `TauCeti.ImplicitAtlas.Core.partialVirtualComplex` built as invariant
  chains (`TauCeti.ImplicitAtlas.invariantChainsFunctor`, through
  `TopPair.diagonalChainAction` of `AlgebraicTopology/Singular/EquivariantChains.lean`),
  their interval diagram `partialVirtualDiagram`, the virtual complex
  `virtualComplex` and the absolute one `absoluteVirtualComplex`, their
  homotopy K-sheaf property (`isHomotopyKSheaf_virtualComplex`), the global
  trace `TauCeti.ImplicitAtlas.Core.globalTrace` with `globalTraceHomology`
  (`Trace/Basic.lean`), and the shuffle product of invariant chains
  `TopPair.invariantShufflePair` (`AlgebraicTopology/Singular/EquivariantChains/Shuffle.lean`).
- **From part 68** (*Virtual fundamental class*): the virtual orientation
  sheaves $\mathfrak o_X$, $\mathfrak o_{X\,\mathrm{rel}\,\partial}$
  (`Topology/ImplicitAtlas/OrientationSheaf.lean`), the calculation of
  virtual cohomology with its isomorphisms on the charts
  (`VirtualCohomology.lean`), the virtual fundamental class and its
  independence of the atlas (`VirtualClass/Basic.lean`,
  `VirtualClass/Properties.lean`).
- **From part 67** (*Homotopy K-sheaves*): pure homotopy K-sheaves
  (`TopCat.KPresheaf.IsPure`), the theorem on their cohomology, the gluing
  theorem, purity on an open set and its closed complement, and
  Poincaré–Lefschetz duality for closed subsets.
- **Universal spaces, bundles and the Gysin sequence** (Tau Ceti): Milnor's
  total space `TauCeti.MilnorTotalSpace G` of any space `G`, with its
  weights, labels, `vertex`, `relabel` and `map`, contractible when `G` is
  nonempty, with the free right action of a group `G` and the local
  trivializations `TauCeti.milnorTrivialization` of its quotient
  (`Topology/FiberBundle/Principal/MilnorJoin/`); principal and associated
  bundles (`Topology/FiberBundle/Principal/`,
  `Topology/FiberBundle/Associated/`); fibre bundles are Serre fibrations
  (`TopCat.mem_serreFibrations_of_exists_trivialization`), weak homotopy
  equivalences of fibrations (`Topology/Homotopy/SerreFibration/`) and
  their singular homology
  (`isIso_singularHomologyMap_of_isWeakHomotopyEquivalence`); the Thom
  isomorphism in homology (`Topology/VectorBundle/Thom/Homology.lean`), the
  Euler class and the Gysin sequence of a vector bundle
  (`Thom/Gysin.lean`, with `TauCeti.eulerClass`, `TauCeti.gysinδ`).
- **Triangulations** (Tau Ceti and Mathlib): geometric simplicial complexes
  (`Geometry.SimplicialComplex`), their subdivisions relative to a
  locally finite family of convex polytopes
  (`Geometry.SimplicialComplex.exists_subdivision_extending`,
  `Analysis/Convex/SimplicialComplex/Subdivision.lean`).
- **Finite groups** (Tau Ceti): the order of a finite group kills the
  positive-degree homology of its classifying space, which vanishes when
  the order is a unit
  (`TauCeti.subsingleton_classifyingSpace_singularHomology_of_isUnit_natCard`,
  `AlgebraicTopology/ClassifyingSpace/Torsion.lean`;
  `groupHomology.natCard_nsmul_eq_zero`).
- **Chains** (Tau Ceti, `AlgebraicTopology/Singular/`): relative singular
  chains `TopPair.singularChainComplexFunctor`, cross products
  (`CrossProduct.lean`), compactly supported chains
  (`CompactSupport.lean`), and the homotopy K-sheaf of local homology
  (`LocalHomology/HomotopyKSheaf.lean`).
- **Missing.** Neither Mathlib nor Tau Ceti has a model of
  $S^1$-equivariant chains, almost free actions, equivariant implicit
  atlases, piecewise linear manifolds, or models of chains generated by
  cells other than simplices and cubes. Contractible free $S^1$-spaces do
  exist: Milnor's total space above, and the unit sphere of
  `ℓ²(ℕ, ℂ)` (`lp.contractibleSpace_sphere`).

## Decisions

### 1. Equivariant chains: the cone of the Borel projection

The plan asks for a functorial complex of free modules computing
$H_\bullet((Y\times ES^1)/S^1)$, injective on invariant subspaces, with a
transfer $\pi^!$ into the chains of $Y$ of one degree higher and a product
with ordinary chains of a second space. Pardon builds it from Dress's
bisimplicial chains of the Borel fibration. This design takes a simpler
model with the same properties, from Pardon's own description of the Gysin
sequence (§8.1): it is the homology sequence of the cone of the projection
of a circle bundle.

For an $S^1$-pair $(Y,Y')$ let $E(Y)=Y\times ES^1$, with the diagonal
action, and $B(Y)=E(Y)/S^1$, its Borel construction, with the quotient map
$\pi:E(Y)\to B(Y)$. This $\pi$ is a principal `Circle`-bundle: over the
open set where the $i$-th Milnor weight of the second coordinate is
positive, the $i$-th label (`TauCeti.MilnorTotalSpace.label`) is
equivariant and trivializes it, as `TauCeti.milnorTrivialization` does for
$ES^1\to BS^1$. Put

$$
C^{S^1}_j(Y,Y')=\operatorname{Cone}\big(C_\bullet(E(Y),E(Y'))\xrightarrow{\pi_*}C_\bullet(B(Y),B(Y'))\big)_{j+2}.
$$

It is free, with the singular simplices of $E(Y)$ and of $B(Y)$ not in
$E(Y')$ and $B(Y')$ as basis, and functorial in equivariant maps of pairs.
For an invariant subpair, $E$ and $B$ of the subpair are subspaces, so the
map of cones is injective.

- The transfer $\pi^!:C^{S^1}_j(Y)\to C_{j+1}(Y)$ is the cone's map to
  the shifted source followed by the projection $E(Y)\to Y$; it is a
  chain map with the sign convention of `CochainComplex.mappingCone`.
- The product $C^{S^1}_\bullet(Y)\otimes C_\bullet(Y')\to
  C^{S^1}_\bullet(Y\times Y')$ ($S^1$ trivial on $Y'$) is the cross
  product on both summands of the cone, through the homeomorphisms
  $E(Y\times Y')\cong E(Y)\times Y'$ and $B(Y\times Y')\cong
  B(Y)\times Y'$. Its associativity with the cross product of ordinary
  chains and its compatibility with $\pi^!$ are those of the cross product.
- The homology is equivariant homology, as the milestone defines it: the
  homology of the cone in degree $j+2$ is that of the pair formed by the
  mapping cylinder of $\pi$ and $E(Y)$, which is homotopy equivalent to the
  pair of the disc and circle bundles of the complex line bundle
  $E(Y)\times_{S^1}\mathbb C$ over $B(Y)$; its Thom isomorphism identifies it with
  $H_j(B(Y),B(Y'))=H^{S^1}_j(Y,Y')$.
- The Gysin sequence is the long exact sequence of the cone, so on
  homology $\pi^!$ is the transfer of the Gysin sequence by construction;
  under the Thom isomorphism the third map is the cap product with the
  Euler class of the line bundle. This is the form in which the proofs use
  it.

The model needs no Dress complex, and everything it uses (Milnor's
universal space, principal bundles, the Thom isomorphism and Gysin
sequences, cross products) is in Tau Ceti. It has no product of two
equivariant chains; Decision 3 gives that for flow category diagrams.

### 2. Localization for the class follows Pardon §8.5–8.6

The equivariant virtual complexes repeat Tau Ceti's construction with
$C^{S^1}_{\bullet-1}$ in place of singular chains. To avoid a second copy
of the interval-diagram machinery, the partial complexes are built from a
functor of $S^1$-pairs with a $\Gamma$-action, as Tau Ceti builds its own
from `TopPair.diagonalChainAction`, and fed to the same
`TauCeti.IntervalDiagram.total` and `TopCat.KPresheaf.intervalDiagramTotal`.
The comparison maps are induced by $\pi^!$.

The proofs follow the source:

- *Orbits.* For a locally compact Hausdorff $S^1$-space and a point $p$
  whose stabilizer is finite of invertible order, there is an invariant
  compact neighbourhood $K$ of the orbit with an equivariant retraction
  onto it. The source cites Tietze and averaging; the formal proof extends
  the function $z\cdot p\mapsto z^{|S^1_p|}$ from the orbit to a
  compact neighbourhood by Tietze (`ContinuousMap.exists_restrict_eq`, a
  compact Hausdorff neighbourhood being normal), averages
  it against Haar measure so that it becomes equivariant of weight
  $|S^1_p|$, and normalizes it where it does not vanish. The Euler class
  of $K$ is then pulled back from the orbit, whose equivariant homology in
  positive degrees is that of $B S^1_p$, zero by Tau Ceti's torsion
  results. So the Gysin sequence of $K$ splits, and for a manifold the
  equivariant local homology at an orbit is computed from duality (part
  67).
- *Purity.* The partial equivariant complexes are homotopy K-sheaves on
  $X/S^1$; near an orbit in $V_I\cap V_J$ their comparison map to the
  non-equivariant ones is injective on cohomology, so they are pure there,
  and they vanish off $(V_I\cap V_J)/S^1$; purity on an open set and its
  closed complement gives purity. Their $H^0$ is computed on stalks, where
  local $S^1$-orientability is used. The gluing theorem of part 67 then
  gives purity of the totals.
- *Calculation, vanishing, dimension zero.* As in Pardon, Theorem 8.5.3,
  Theorem 8.6.1 and Corollary 8.6.2.

### 3. Models of chains for flow category diagrams

The localization in homology needs, for every triple $(\sigma,p,q)$, a
model of chains and of equivariant chains whose products over the flow
category diagram are strictly associative, including a product of two
equivariant chains into equivariant chains of one degree higher for the
diagonal action. Pardon builds no single functor of spaces with this
property, and the cone model of Decision 1 does not have it either. This
design builds Pardon's adapted models (§8.7.1–8.7.3), with the following
choices.

- **Cells are Pardon's PL manifolds with cells, in Euclidean space.** The
  product of two $S^1$-cells (below) has as base a circle bundle over the
  product of their bases, which is not a convex polytope even when the
  bases are; so the cells must be closed under circle bundles, and they
  are Pardon's piecewise linear ones. A cell is a compact polyhedron in
  some `EuclideanSpace ℝ (Fin m)` (the space of a finite geometric
  simplicial complex), stratified by finitely many subpolyhedra with a
  unique maximal stratum; each closed stratum is the closure of its open
  stratum, and its boundary is the union of the closed strata below it.
  Of the PL manifold condition the design asks what Pardon's proofs use:
  each closed stratum has a triangulation in which every simplex lies in a
  top-dimensional one and every codimension-one simplex in one or two,
  those in one making up its boundary, any two top simplices are joined
  through codimension-one ones, and the top simplices carry a coherent
  orientation. This survives subdivision and holds for products and for
  circle bundles. It gives the orientation module of each stratum, free of
  rank one, the incidence signs and the relation between them that makes
  $d^2=0$, and the fundamental chains of Pardon's proof of Lemma 8.7.4.
  Simplices, faces, products, and the cylinders $M\times[0,1]$ whose top
  end is stratified by a triangulation of $M$, which that proof uses, are
  cells. The PL theory needed is small: polyhedra, PL maps (continuous and
  affine on the simplices of a triangulation of the source), products,
  and triangulations of a polyhedron compatible with finitely many
  subpolyhedra and extending given triangulations of them, by Tau Ceti's
  `Geometry.SimplicialComplex.exists_subdivision_extending`; vertex orders
  that make them semisimplicial come from a total order on the vertices.
  Maps from cells to spaces are continuous; no PL structure on the spaces
  is needed.
- **$S^1$-cells are PL circle bundles.** As in Pardon, an $S^1$-cell is a
  principal PL $S^1$-bundle $M\to N$ over a cell $N$ ($S^1=\mathbb R/\mathbb Z$,
  whose translations are affine, acting freely by PL maps, with PL local
  trivializations), with the strata of $M$ pulled back from $N$, and an
  equivariant continuous map $M\to(ES^1)_\mathcal Y$. Both $M$ and $N$ are
  cells. The product of two $S^1$-cells is $M\times M'$ with the diagonal
  action, over the base $(M\times M')/S^1$, a circle bundle over
  $N\times N'$ of dimension $\dim N+\dim N'+1$, with the product of the
  maps into $(ES^1)_\mathcal Y\times(ES^1)_{\mathcal Y'}$; this is the
  product of two equivariant chains into equivariant chains of one degree
  higher. The forgetful map to MF-sets keeps $M$; isomorphisms of
  $S^1$-cells are PL isomorphisms of bundles over PL isomorphisms of the
  bases that commute with the maps to $(ES^1)_\mathcal Y$, so the forgetful
  map sends them to isomorphisms of cells.
- **No PL structure on the universal space.** Pardon asks that
  $(BS^1)_\mathcal Y$ be a union of compact polyhedra and the maps to it PL,
  and approximates singular simplices by PL ones. Here the maps to
  $(ES^1)_\mathcal Y$ are only continuous. The standard simplicial
  $S^1$-MF-set of the proof of Lemma 8.7.6 is indexed by the continuous maps
  $f:\Delta^n\to(ES^1)_\mathcal Y/S^1$, and its bundles over $\Delta^n$ with
  their maps to $(ES^1)_\mathcal Y$ are built by induction on $n$: over
  $\partial\Delta^n$ the bundle glued from the faces is pulled back from
  $(ES^1)_\mathcal Y$ along $f$, which extends over $\Delta^n$, so it has a
  continuous section and, by simplicial approximation, a PL one; changing
  that section by a PL map $\partial\Delta^n\to S^1$ of suitable degree
  (only for $n=2$, since $\pi_{n-1}(S^1)=0$ otherwise) makes the lift of
  $f$ that it defines extend over $\Delta^n$. So every singular simplex of
  the Borel construction is a generator exactly once, and no approximation
  is needed.
- **A contractible universal space.** As in Pardon, *saturated* asks that
  $(ES^1)_\mathcal Y$ be contractible. Here $(ES^1)_\mathcal Y$ is a space
  with a free, jointly continuous action of `Circle` whose quotient map is
  a principal bundle. To embed an $S^1$-MF-set into a saturated one,
  $(ES^1)_\mathcal Y$ is first embedded, as `vertex 0`, into Tau Ceti's
  `TauCeti.MilnorTotalSpace` of it, with `Circle` acting on the labels
  (through `relabel`). That space is contractible
  (`MilnorTotalSpace.instContractibleSpace`), the action on it is free
  because the action on the labels is, and its quotient map is a principal
  bundle, trivialized where a weight is positive and its label lies in a
  trivializing open set of $(ES^1)_\mathcal Y$. The homology computed with
  a saturated $S^1$-MF-set is compared with that of Decision 1 through the
  Borel construction of $Y\times(ES^1)_\mathcal Y\times ES^1$, which maps
  to both Borel constructions by bundles with contractible fibres, hence by
  weak homotopy equivalences.

These models are part of the data of a simplex of part 70's resolution:
`Resolution.lean` of *Flow category diagrams* carries, over each simplex,
a flow module of MF-sets $\mathcal Y$ and of $S^1$-MF-sets
$\mathcal Y_{S^1}$ with a map $\mathcal Y_{S^1}\to\mathcal Y$, as in
Pardon §8.7.4, and defines its augmented virtual complexes with the
chains of $\mathcal Y(\sigma,p,q)$ from the start, so that
$\mathbb H(\mathcal X)$ of part 70 is the group the milestone compares.
The extension step of the trivial Kan fibration uses Pardon's Proposition
8.7.11, which this part proves in `FlowCategory/ChainModel.lean`. That
file needs only `Basic.lean` of part 70, so part 70's `Resolution.lean`
builds on it; the change to the build order of `DESIGN.md` that this
implies is proposed in an issue of its own.

## Files

| File | Contents |
|---|---|
| `Topology/ImplicitAtlas/Circle/Basic.lean` | almost free actions, equivariant implicit atlases, local $S^1$-orientability |
| `Topology/ImplicitAtlas/Circle/Chains.lean` | the cone model of equivariant chains: transfer, product, injectivity, homology, Gysin sequence |
| `Topology/ImplicitAtlas/Circle/Orbit.lean` | equivariant retraction onto an almost free orbit, vanishing of the Euler class near it, equivariant local homology of a manifold at an orbit |
| `Topology/ImplicitAtlas/Circle/VirtualComplex.lean` | equivariant partial and total virtual complexes, comparison maps, the equivariant trace and its square with $s_*$ |
| `Topology/ImplicitAtlas/Circle/Localization.lean` | purity, the calculation, the vanishing of the class, dimension zero |
| `Geometry/PiecewiseLinear/Basic.lean` | polyhedra in Euclidean space, PL maps, relative triangulations |
| `AlgebraicTopology/ChainModel/Cell.lean` | PL manifolds with cells: strata, orientation modules and incidence signs, faces, products, cylinders, triangulations and fundamental chains |
| `AlgebraicTopology/ChainModel/MFSet.lean` | MF-sets, their products, chains $C^\mathcal Y_\bullet$, saturation, comparison with singular homology (Lemma 8.7.4) |
| `AlgebraicTopology/ChainModel/CircleMFSet.lean` | PL circle bundles over cells, $S^1$-MF-sets, their products (including two equivariant factors), equivariant chains, saturation, comparison with equivariant homology and the transfer (Lemma 8.7.6) |
| `AlgebraicTopology/FlowCategory/ChainModel.lean` | flow modules of MF-sets and $S^1$-MF-sets over a flow category diagram, and their construction by induction (Proposition 8.7.11) |
| `AlgebraicTopology/FlowCategory/Circle/Partition.lean` | the doubled atlas of a partition into closed invariant parts, and the invariance of $\mathbb H$ under it |
| `AlgebraicTopology/FlowCategory/Circle.lean` | the five resolutions and the isomorphism $\mathbb H(\mathcal X)\cong\mathbb H(\mathcal X^0)$ |

## Definitions and their API

All in namespace `SymplecticGeometry` except where a Mathlib or Tau Ceti
namespace is named.

### `Circle/Basic.lean`

- `MulAction.IsAlmostFree (G X) : Prop := ∀ x : X, Finite (stabilizer G x)`,
  for a group acting on a type, with `isAlmostFree_iff`, the restriction to
  an invariant subset (`IsAlmostFree.subtype`), and an example: an action
  in which `g • x = x` forces `g = 1` is almost free
  (`IsAlmostFree.of_eq_one`).
- `CircleEquivariantAtlas 𝒜` for `𝒜 : TauCeti.ImplicitAtlasWithBoundary Γ E ρ T act X bd d`
  and `[MulAction Circle X] [ContinuousSMul Circle X]`, a structure with
  fields: `circleAct : ∀ I, Circle →* (T I ≃ₜ T I)`, joint continuity
  `continuous_circleAct`, commutation with `act I`, equivariance of
  `baseHomeomorph` and of `footprintMap`, invariance of `kuranishi`,
  `regLocus` and `boundary`. The invariance of the sets $U_{IJ}$ is a
  theorem (`circleAct_mem_range_footprintMap`), not a field, since it
  follows from the equivariance of the footprint maps.
- Instances on a thickening: `MulAction Circle (T I)` and
  `ContinuousSMul Circle (T I)` from `circleAct`, as local instances in a
  `CircleEquivariantAtlas` namespace; the induced actions on the
  deformation spaces and their supports (Tau Ceti's
  `deformationSpace`, `deformationSupport`), commuting with
  `deformationAction`.
- Restriction to subatlases and to shrinkings of charts
  (`CircleEquivariantAtlas.subatlas`, `.shrink`), along Tau Ceti's
  `Subatlas.lean` and `Shrinking.lean`, which the independence argument
  needs.
- `CircleEquivariantAtlas.orientationSheafAction`: the lift of the action
  to part 68's virtual orientation sheaf of a locally orientable atlas,
  through its characterizing isomorphisms on the charts.
- `CircleEquivariantAtlas.IsLocallyCircleOrientable : Prop`: locally
  orientable, and the stalk of $\mathfrak o_X$ at each point is fixed by
  the stabilizer of that point; with
  `isLocallyCircleOrientable_of_section` (a nowhere vanishing global
  section of $\mathfrak o_X$ suffices, since `Circle` is connected).

### `Circle/Chains.lean`

- `circleUniversalSpace`: `TauCeti.MilnorTotalSpace Circle` with the free
  left action of `Circle` read off the right action of `Circleᵐᵒᵖ`, and
  `ContinuousSMul`, `ContractibleSpace` and freeness for it.
- `CirclePair`: the category of topological pairs with a continuous
  action of `Circle` preserving the subspace, and equivariant maps of
  pairs, with its forgetful functor `CirclePair.forget` to
  `TopPair`.
- `circleBorel P`, for an $S^1$-pair `P`: the pairs $(E(Y),E(Y'))$ and
  $(B(Y),B(Y'))$ of Decision 1 and the projection between them,
  functorial in equivariant maps of pairs; the projection
  $E(Y)\to B(Y)$ as a principal `Circle`-bundle (`circleBorel.isPrincipal`,
  through the trivializations of Decision 1).
- `circleChains R : CirclePair ⥤ CochainComplex (ModuleCat R) ℤ`, the
  cone of Decision 1, with $C^{S^1}_{j-1}$ in cochain
  degree $-j$, so that it replaces the chains of Tau Ceti's partial
  complexes without a second shift; with coefficients in a module with a
  commuting group action (`circleChains.diagonalAction`, the analogue of
  `TopPair.diagonalChainAction`).
- `circleChains.transfer`, from `circleChains R` to the singular chains
  of `CirclePair.forget`, the transfer $\pi^!$ (`transfer_naturality`).
- `circleChains.crossProduct`, the product with the singular chains of a
  trivial $S^1$-space, with `crossProduct_assoc` (against Tau Ceti's cross
  product) and `transfer_crossProduct`.
- `circleChains.mono_map_of_subset`: injectivity for invariant subpairs.
- `circleChains.homologyIso`: the isomorphism of its homology in chain
  degree $j$ with the singular homology of the pair of Borel constructions
  $(B(Y),B(Y'))$ in degree $j$, through the Thom isomorphism of the line
  bundle $E(Y)\times_{S^1}\mathbb C$;
  `circleChains.exact_transfer` and its two neighbours: the Gysin sequence,
  whose third map is identified with the cap product with the Euler class
  of the line bundle (`circleChains.gysin_eq_capEulerClass`).
- `circleChains.transfer_homology_eq_zero_of_trivial`: for a trivial
  action, $\pi^!$ is zero on homology (Pardon, Lemma 8.1.2).
- The homotopy K-sheaf input: Mayer–Vietoris for invariant open covers and
  compact supports, as Tau Ceti's `CompactSupport.lean` and
  `LocalHomology/HomotopyKSheaf.lean` give for singular chains.

### `Circle/Orbit.lean`

- `exists_equivariant_retraction_orbit`: Decision 2's retraction, for a
  locally compact Hausdorff $S^1$-space and a point with finite
  stabilizer.
- `eulerClass_eq_zero_near_orbit`: the Euler class of the Borel line
  bundle restricted to a small invariant compact neighbourhood of an orbit
  is zero when the order of the stabilizer is a unit (Pardon, Lemma 8.1.3).
- `circleChains_localHomology_orbit`: for a topological manifold of
  dimension $m$ with such an orbit, the equivariant local homology at the
  orbit vanishes outside degree $m-1$, and $\pi^!$ identifies it there
  with $\check H^0$ of the orbit with coefficients in the orientation sheaf
  (Pardon, Lemma 8.1.4, through part 67's duality).

### `Circle/VirtualComplex.lean`

For a finite set `B` of indices and `𝒮 : CircleEquivariantAtlas 𝒜`:

- `𝒮.partialVirtualComplex I hJB`, a K-presheaf of cochain complexes on
  $X/S^1$: the $\Gamma_B$-invariant equivariant chains of the deformation
  pair, with coefficients in Tau Ceti's
  `TauCeti.ImplicitAtlas.partialVirtualCoefficients`; its interval arrows,
  weighted as Tau Ceti's `partialVirtualComplexArrow`, and its interval
  diagram.
- `𝒮.virtualComplex B` and `𝒮.absoluteVirtualComplex B`: their totals,
  $C^\bullet_{S^1,\rm vir}(-\,\mathrm{rel}\,\partial;B)$ and
  $C^\bullet_{S^1,\rm vir}(-;B)$.
- `𝒮.comparison B : 𝒮.virtualComplex B ⟶ π_* (𝒜.virtualComplex B)`, and
  the absolute one, induced by the transfer; the map from relative to
  absolute complexes, compatible with them.
- `𝒮.globalTrace B`, the equivariant $s_*$ into the equivariant chains of
  $E_B$ with the trivial action, and `𝒮.comparison_globalTrace`: the
  square with Tau Ceti's `globalTrace` and the transfer commutes.
- Products with the chains of $E$ for a larger index set, as Tau Ceti's
  virtual complexes have them, compatible with the comparison maps.

### `Circle/Localization.lean`

- `isPure_partialVirtualComplex` and the identification of its $H^0$ with
  $\pi_*j_!j^*\mathfrak o_X$ (Pardon, Lemma 8.5.1);
  `isPure_virtualComplex` with $H^0\cong\pi_*\mathfrak o_X$, and the same
  relative to the boundary (Proposition 8.5.2).
- The milestones of *Main results*.

### `Geometry/PiecewiseLinear/Basic.lean`

- `IsPolyhedron (P : Set (EuclideanSpace ℝ (Fin m))) : Prop`: the space of a
  finite geometric simplicial complex (`Geometry.SimplicialComplex`), with
  `IsPolyhedron.isCompact`, products, finite unions, and the example of a
  simplex.
- `IsPL (f : P → Q) : Prop` for polyhedra: continuous and affine on each
  simplex of some triangulation of `P`; closure under composition and
  products; PL homeomorphisms.
- `IsPolyhedron.exists_triangulation`: a triangulation of a polyhedron
  compatible with finitely many subpolyhedra and extending given
  triangulations of them (from Tau Ceti's
  `Geometry.SimplicialComplex.exists_subdivision_extending`), with vertex
  orders that make it semisimplicial.

### `AlgebraicTopology/ChainModel/Cell.lean`

- `PLCell`: a polyhedron with a stratification by subpolyhedra as in
  Decision 3, each closed stratum an oriented pseudomanifold with boundary
  in the sense given there; `PLCell.face`, `.prod`,
  `.cylinder` (the stratification of $M\times[0,1]$ that refines the top
  end by a triangulation), `.simplex n`; PL isomorphisms of cells; the
  orientation module of a stratum, free of rank one, and the incidence
  signs, with `PLCell.incidence_comp_incidence` (the relation that gives
  $d^2=0$).
- `PLCell.exists_triangulation`: triangulations compatible with the strata
  and with given triangulations of the faces, and the fundamental chain of
  a triangulated cell, whose boundary is the sum of those of its
  codimension-one faces with the incidence signs.

### `AlgebraicTopology/ChainModel/MFSet.lean`

- `MFSet`: an index set with a PL cell for each index and
  strictly transitive face identifications; morphisms; the symmetric
  monoidal product; the standard simplicial MF-set; colimits along
  injections (Pardon's existence argument for boundary colimits).
- `MFSet.chains Y X : ChainComplex (ModuleCat R) ℕ`, generated by maps
  from the cells, tensored with their orientation modules; relative chains;
  the cross product `MFSet.chains_prod` and its associativity.
- `MFSet.IsSaturated`, `MFSet.exists_saturated_embedding`, and
  `MFSet.homologyIsoSingular` (Pardon, Lemma 8.7.4), canonical: it does
  not depend on the morphism from the simplicial MF-set.

### `AlgebraicTopology/ChainModel/CircleMFSet.lean`

- `PLCircleBundle N`: a principal PL bundle over a PL cell `N` for
  $S^1=\mathbb R/\mathbb Z$ acting by translations, with PL local
  trivializations; its total space and base as PL cells with the strata
  pulled back from `N`; the product of two bundles with the diagonal
  action, over the quotient of the product, as a bundle over a cell of
  dimension $\dim N+\dim N'+1$.
- `CircleMFSet`: an MF-set of bases with a space $(ES^1)_\mathcal Y$ with a
  free, jointly continuous action of `Circle` whose quotient map is a
  principal bundle, and for each index a `PLCircleBundle` with an
  equivariant continuous map to $(ES^1)_\mathcal Y$, compatible with the
  faces; its forgetful map to MF-sets, which keeps the total spaces;
  products with MF-sets and with $S^1$-MF-sets, the latter through the
  product of bundles, with $(ES^1)_{\mathcal Y\times\mathcal Y'}=
  (ES^1)_\mathcal Y\times(ES^1)_{\mathcal Y'}$.
- `CircleMFSet.chains`, equivariant chains, generated by the equivariant
  maps from the total spaces into $X\times(ES^1)_\mathcal Y$ over the
  given maps, in the degree of the base; the transfer to `MFSet.chains` of
  one degree higher and the products, including the product of two
  equivariant chains into equivariant chains of one degree higher.
- `CircleMFSet.IsSaturated` (contractible $(ES^1)_\mathcal Y$, and every
  bundle over a cell with faces in $\mathcal Y$ occurs),
  `exists_saturated_embedding` (through `TauCeti.MilnorTotalSpace`, as in
  Decision 3), the standard simplicial $S^1$-MF-set of Decision 3, and
  `CircleMFSet.homologyIso` (Pardon, Lemma 8.7.6): the isomorphism with
  $H^{S^1}_\bullet$ of `Circle/Chains.lean`, with the transfer inducing
  $\pi^!$ on homology.

### `AlgebraicTopology/FlowCategory/ChainModel.lean`

- `FlowChainModel 𝒳`: flow modules of MF-sets $\mathcal Y$ and of
  $S^1$-MF-sets $\mathcal Y_{S^1}$ over the flow category diagram `𝒳`
  (part 70's `Basic.lean`), supported in its support, with a map
  $\mathcal Y_{S^1}\to\mathcal Y$, saturated and with injective maps from
  the boundary colimits.
- `FlowChainModel.exists_extension`: a model given on the triples below
  $(\sigma,p,q)$ extends to it (Pardon, Proposition 8.7.11), which part 70's
  `Resolution.lean` uses in its extension step.
- The chains of a triple: generated by maps from a cell of
  $\mathcal Y(\sigma,p,q)$ times simplices indexed by the atlas indices
  over the triple, and the equivariant version, with the proof that they
  compute homology and equivariant homology (Pardon, §8.7.3).

### `AlgebraicTopology/FlowCategory/Circle/Partition.lean`

- For a partition of every $\mathcal X(\sigma,p,q)$ into closed invariant
  parts satisfying the hypotheses of `649FC`: the fixed part `𝒳.part0` as
  an $H$-equivariant flow category diagram, with the restricted atlas and
  orientations; the doubled atlas (Pardon, Theorem 8.7.13, Part I), its
  map to the given atlas, and `homologyGroups_doubled_iso`: $\mathbb H$ does
  not change, by part 70's argument for smaller charts, which uses only
  that the map is a local homeomorphism injective over $\mathcal X$.

### `AlgebraicTopology/FlowCategory/Circle.lean`

- The flow modules $\mathcal V$ and $\mathcal E$ of the proof, the two
  maps $\mathrm{id}\oplus\pi^!$ and $\mathrm{id}\oplus0$ and their equality
  on homology; the three intermediate resolutions and the four maps
  between the five; the milestone.

## Main results

| Result | Lean name | File |
|---|---|---|
| equivariant atlas (`JD0AN`) | `SymplecticGeometry.CircleEquivariantAtlas` | `Circle/Basic.lean` |
| local $S^1$-orientability (`JD0AN`) | `SymplecticGeometry.CircleEquivariantAtlas.IsLocallyCircleOrientable` | `Circle/Basic.lean` |
| equivariant chains (`JD0AN`) | `SymplecticGeometry.circleChains` | `Circle/Chains.lean` |
| equivariant virtual cochains and the square with $s_*$ (`JD0AN`) | `SymplecticGeometry.CircleEquivariantAtlas.virtualComplex`, `.comparison_globalTrace` | `Circle/VirtualComplex.lean` |
| calculation (`7D8SJ`, part 1) | `SymplecticGeometry.CircleEquivariantAtlas.virtualCohomologyIso` | `Circle/Localization.lean` |
| vanishing on pulled-back classes (`7D8SJ`, part 2) | `SymplecticGeometry.CircleEquivariantAtlas.virtualClass_pullback_eq_zero` | `Circle/Localization.lean` |
| dimension zero (`7D8SJ`, part 3) | `SymplecticGeometry.CircleEquivariantAtlas.virtualClass_eq_zero_of_dim_eq_zero` | `Circle/Localization.lean` |
| homology groups (`649FC`) | `SymplecticGeometry.FlowCategoryDiagram.homologyGroupsIsoPart0` | `FlowCategory/Circle.lean` |

The statements, with `𝒜 : TauCeti.ImplicitAtlasWithBoundary Γ E ρ T act X bd d`,
`𝒮 : CircleEquivariantAtlas 𝒜`, `[CompactSpace X]`, and the hypotheses
`hΓ : ∀ α, IsUnit (Nat.card (Γ α) : R)` and
`hstab : ∀ p : X, IsUnit (Nat.card (MulAction.stabilizer Circle p) : R)`:

- **Definition** (`JD0AN`, `C5AZ4@1`). The structure, the predicate, the
  chain model with `transfer`, `crossProduct`, `mono_map_of_subset` and
  `homologyIso`, and the equivariant virtual complexes with
  `comparison_globalTrace`, each docstring with the milestone line naming
  the part of the statement it gives.
- **Calculation** (`7D8SJ@1`, part 1). For a finite index set, with
  `MulAction.IsAlmostFree Circle X` and `𝒮.IsLocallyCircleOrientable`:
  isomorphisms of the cohomology of `𝒮.absoluteVirtualComplex` and
  `𝒮.virtualComplex` with the Čech cohomology of $X/S^1$ in
  $\pi_*\mathfrak o_X$ and $\pi_*\mathfrak o_{X\,\mathrm{rel}\,\partial}$,
  such that the comparison maps correspond to $\pi^*$ under part 68's
  isomorphisms (a commutative square in each degree).
- **Vanishing** (`7D8SJ@1`, part 2). With the same hypotheses and any
  index set: for every class `c` of
  $\check H^d(X/S^1;\pi_*\mathfrak o_{X\,\mathrm{rel}\,\partial})$, part
  68's virtual class evaluates to zero on $\pi^*c$.
- **Dimension zero** (`7D8SJ@1`, part 3). If moreover `d = 0`, the virtual
  class is zero.
- **Homology groups** (`649FC@1`). For an $H$-equivariant flow category
  diagram with atlas and coherent orientations in part 70's setting of the
  homology groups, an action of `Circle` making every atlas a
  `CircleEquivariantAtlas` and every structure map equivariant, and a
  partition with the three hypotheses of the statement (almost free with
  units as orders on the second part; products and faces respecting the
  parts; the condition at the vertices): an isomorphism
  $\mathbb H(\mathcal X)\cong\mathbb H(\mathcal X^0)$, canonical in the
  sense of part 70's uniqueness, both defined with the chain models of
  Decision 3 that the resolution carries.

### Comparison with the source

The statements were compared with Pardon [Pardon2016], read in the arXiv
copy (arXiv:1309.2370, its TeX source). Pardon's Definition 8.2.1 does not
ask for invariant $U_{IJ}$; here it is a theorem, as it is in the plan's
account. Pardon's Theorem 8.5.3 is for finite atlases and Theorem 8.6.1 for
any atlas, as in the plan; the plan's part 2 is Pardon's
$\pi_*[X]^{\rm vir}=0$ in degree $d$, where the class lives. Pardon's chain
model (Dress's) is replaced by Decision 1. Decision 3 keeps his PL manifolds
with cells and his $S^1$-MF-sets, asks of the strata only the
pseudomanifold properties that his proofs of Lemmas 8.7.4 and 8.7.6 use,
and puts no PL structure on the universal spaces; the plan allows another
strictly associative model in place of the adapted ones. No statement is
weaker than the source's, so `ERRATA.md` needs no entry.

## What it uses

- From other parts: part 67's purity, gluing, Čech comparison and duality;
  part 68's orientation sheaves, calculation of virtual cohomology, virtual
  class and its independence; part 70's flow category diagrams
  (`Basic.lean`), atlases and coherent orientations (`ImplicitAtlas.lean`),
  resolution and homology groups (`Resolution.lean`, `Extension.lean`,
  `Homology.lean`), whose resolution carries the models of Decision 3.
- From Tau Ceti: the declarations of *What there is*.
- From Mathlib: `Circle`, `MulAction.orbitRel.Quotient`,
  `MulAction.stabilizer`, `CochainComplex.mappingCone` with its triangle,
  `ContinuousMap.exists_restrict_eq` (Tietze), Haar measure on `Circle`,
  `EuclideanSpace`, `Geometry.SimplicialComplex`, `AddCircle`.

## Building issues

Each is a few hundred lines; each is blocked by the issues it names, and
by the building issues of the other parts named.

1. **Almost free actions and equivariant atlases.** `Circle/Basic.lean`
   without the orientation sheaf part. No blockers.
2. **Equivariant chains.** `Circle/Chains.lean`: the universal space,
   the Borel constructions as principal bundles, the cone, transfer,
   product, injectivity. No blockers.
3. **Equivariant chains compute equivariant homology.** `Circle/Chains.lean`:
   `homologyIso`, the Gysin sequence and the Euler class, the trivial
   action, the homotopy K-sheaf input. Blocked by 2.
4. **Local $S^1$-orientability.** `Circle/Basic.lean`. Blocked by 1 and
   part 68's `OrientationSheaf.lean`.
5. **Orbits.** `Circle/Orbit.lean`. Blocked by 3 and part 67's duality.
6. **Equivariant virtual complexes.** `Circle/VirtualComplex.lean`.
   Blocked by 1 and 2.
7. **Purity and the calculation.** `Circle/Localization.lean`, part 1.
   Blocked by 3–6 and parts 67 and 68 (`VirtualCohomology.lean`).
8. **Vanishing of the class.** `Circle/Localization.lean`, parts 2 and 3.
   Blocked by 7 and part 68 (`VirtualClass/`).
9. **Polyhedra and PL maps.** `Geometry/PiecewiseLinear/Basic.lean`. No
   blockers.
10. **PL manifolds with cells.** `AlgebraicTopology/ChainModel/Cell.lean`.
    Blocked by 9.
11. **MF-sets.** `AlgebraicTopology/ChainModel/MFSet.lean`. Blocked by 10.
12. **$S^1$-MF-sets.** `AlgebraicTopology/ChainModel/CircleMFSet.lean`.
    Blocked by 3 and 11.
13. **Chain models over a flow category diagram.**
    `AlgebraicTopology/FlowCategory/ChainModel.lean`. Blocked by 12 and
    part 70's `Basic.lean`; part 70's `Resolution.lean` is blocked by it.
14. **The doubled atlas.** `FlowCategory/Circle/Partition.lean`. Blocked
    by 1 and part 70's `Homology.lean`.
15. **Localization in homology.** `FlowCategory/Circle.lean`. Blocked by
    7, 13 and 14.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on
  moduli spaces of pseudo-holomorphic curves*, Geom. Topol. 20 (2016),
  779–1034, §8 and Appendix A.5 [Pardon2016].
* A. Dress, *Zur Spektralsequenz von Faserungen*, Invent. Math. 3 (1967),
  172–178.
