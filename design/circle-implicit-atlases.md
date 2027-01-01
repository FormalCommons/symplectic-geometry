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
8.6.2, §8.7 with Lemmas 8.7.7, 8.7.10, Proposition 8.7.11 and Theorem
8.7.13), and Appendix A.5 (Lemma A.5.5) for purity; A. Dress, *Zur
Spektralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178, which
Pardon's own model of equivariant chains follows and this design does not
need (Decision 1); and Rourke–Sanderson [RourkeSanderson1972], Chapters
1–2, for the triangulations of Decision 3.

Paths of new files are under `SymplecticGeometry/`; Tau Ceti paths are
relative to `.lake/packages/TauCeti/TauCeti/`. All declarations of Tau Ceti
and Mathlib named below were checked against the versions pinned when this
file was written (Tau Ceti `ee9a02b7a01f`).

## Conventions

Those of *Virtual techniques and Floer cohomology* in `DESIGN.md`. In
addition:

- **The circle.** The acting group is Mathlib's `Circle`, acting by
  `[MulAction Circle X] [ContinuousSMul Circle X]`. The only other circle
  is the triangulated one of the cells of Decision 3, `AddCircle (1 : ℝ)`,
  on which translations and subtraction are PL; those files carry it to
  `Circle` by `AddCircle.homeomorphCircle` and `AddCircle.toCircle`.
- **The universal space.** $ES^1$ is Tau Ceti's Milnor total space
  `TauCeti.MilnorTotalSpace Circle`, which is contractible
  (`TauCeti.MilnorTotalSpace.instContractibleSpace`) and on which
  `Circleᵐᵒᵖ` acts freely and jointly continuously (`instContinuousSMul`,
  `instIsCancelSMulOp`); since `Circle` is commutative,
  `Circle/Chains/Borel/Basic.lean` reads this as a left action of `Circle`. Equivariant homology $H^{S^1}_\bullet$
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
  chains in degree $n$ in cochain degree $1-n$, so they are
  `CochainComplex (ModuleCat R) ℤ`; their cohomology in degree $-j$ is the
  homology of the chain cone in degree $j+1$, which is $H^{S^1}_{j-1}$. The
  equivariant virtual complexes are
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
  (`Topology/ImplicitAtlas/VirtualOrientationSheaf.lean`), the calculation of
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
- **Piecewise linear topology** (Tau Ceti): PL maps
  `TauCeti.IsPLOn` and `TauCeti.IsPiecewiseAffineOn`
  (`Topology/PL/Map.lean`), with composition (`IsPLOn.comp`), products
  (`Topology/PL/Product.lean`) and inverses (`Topology/PL/Inverse.lean`,
  `Topology/PL/LocalInverse.lean`); on a compact polyhedron a map is PL
  exactly when it is simplicial for a subdivision
  (`Geometry.SimplicialComplex.isPLOn_space_iff_exists_isSubdivision`,
  `Topology/PL/Simplicial.lean`); PL structures `TauCeti.PLStructure`,
  triangulations of a compact space by a finite combinatorial manifold,
  with their PL maps `PLStructure.IsPLMap` read in barycentric
  coordinates (`Topology/PL/Structure.lean`), and the PL groupoid
  `TauCeti.PLGroupoid` (`Geometry/Manifold/PLGroupoid/`); PL
  homeomorphisms of realizations
  (`PreAbstractSimplicialComplex.PLHomeomorphic`,
  `AlgebraicTopology/SimplicialComplex/Realization/PL.lean`); the ordered
  (staircase) product of abstract simplicial complexes
  `AbstractSimplicialComplex.orderedProd`, whose realization is the
  product of the realizations (`orderedProdRealizationHomeomorph`,
  `AlgebraicTopology/SimplicialComplex/Realization/Product/Homeomorph.lean`);
  pure complexes (`PreAbstractSimplicialComplex.IsPure`).
- **Triangulations** (Tau Ceti and Mathlib): geometric simplicial complexes
  (`Geometry.SimplicialComplex`), their subdivisions relative to a
  locally finite family of convex polytopes
  (`Geometry.SimplicialComplex.exists_subdivision_extending`,
  `Analysis/Convex/SimplicialComplex/Subdivision.lean`), the extension of
  a subdivision of a subcomplex to the whole complex
  (`Geometry.SimplicialComplex.IsSubdivision.exists_finite_extension`,
  `Relative.lean`), common subdivisions
  (`Geometry.SimplicialComplex.exists_isSubdivision_isSubdivision`,
  `CommonSubdivision/Basic.lean`), and the comparison of a geometric
  complex with the realization of its vertex scheme
  (`Geometry.SimplicialComplex.realizationHomeomorph`,
  `AlgebraicTopology/SimplicialComplex/Realization/Geometric.lean`).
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
  atlases, triangulations as data with ordered vertices whose complex
  need not be a combinatorial manifold (Tau Ceti's `TauCeti.IsTriangulable`
  is only a proposition), or models of chains generated by cells other
  than simplices and cubes. Contractible free $S^1$-spaces do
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

- **Cells are triangulated compact spaces.** The base of the product of
  two $S^1$-cells (below) is not a subset of the Euclidean spaces of its
  factors, and products of subsets of different Euclidean spaces are not
  strictly associative; so a cell is not a subset of a Euclidean space
  but a type `M` with a triangulation in the shape of
  `TauCeti.PLStructure`: a finite, linearly ordered vertex type `ι`, a
  finite `AbstractSimplicialComplex ι` `K`, and a homeomorphism
  `Realization K ≃ₜ M`. It is stratified by finitely many subcomplexes of
  `K`, the closed strata, with a unique maximal one; each is the closure
  of its open stratum, and its boundary is the union of the closed strata
  below it. In place of Pardon's PL manifold condition, a cell asks these
  pseudomanifold conditions: each closed stratum of dimension $k$ is pure
  (`PreAbstractSimplicialComplex.IsPure`), every $(k-1)$-simplex lies in
  one or two $k$-simplices, those in one making up its boundary, any two
  $k$-simplices are joined through $(k-1)$-simplices, and the $k$-simplices
  carry a coherent orientation. This gives the orientation module of each
  stratum, free of rank one, the incidence signs and the relation between
  them that makes $d^2=0$, and the fundamental chains of Pardon's proof of
  Lemma 8.7.7; the vertex order makes the simplices singular simplices.
  They do not give the compatible triangulations of that proof; the next
  point adds what does.
- **Collared strata.** Pardon's proof of Lemma 8.7.7 first triangulates
  every cell of the saturated MF-set, by induction on dimension, so that
  closed strata are subcomplexes and face identifications are simplicial;
  its inductive step extends a triangulation given on the boundary of a
  cell over the cell. For pseudomanifolds this fails (#25507). The cone
  $M$ on a triangulated torus with an open disk removed, stratified by its
  interior and its boundary torus, satisfies the conditions above, but its
  cone point lies inside the boundary torus and its link there is not a
  disk, so it is a vertex of every triangulation of $M$. Saturation asks
  for a copy of $M$ over every PL homeomorphism of a torus cell onto
  $\partial M$, and no triangulation of the torus cell has every point as
  a vertex. So the design adds the predicate `PLCell.IsCollared X`: for
  each stratum `s`, the boundary $\partial F$ of the face $F$ = `X.face s`
  (the union of its proper closed strata, triangulated by their
  subcomplexes) has a collar, a map $c:\partial F\times\Delta^1\to F$ that
  is `OrderedTriangulation.IsPLMap` for the product triangulation
  (`OrderedTriangulation.prod` with the standard $1$-simplex), injective,
  with $c(x,0)=x$, with $c(\partial F\times(0,1])$ in the open top stratum
  of $F$, and whose restriction to $\partial F\times[0,1)$ is an open
  embedding (`TauCeti.IsCollar`), so that its image is a neighbourhood of
  $\partial F$ in $F$. This
  is the PL collaring theorem (Rourke–Sanderson, Chapter 2) taken as a
  hypothesis: a triangulated PL manifold with cells is collared, while the
  cone above is not (its cone point has no neighbourhood of the form
  $\partial M\times[0,1)$), nor is the disk with two boundary points
  identified. It is a predicate, not a field of `PLCell`, so the existing
  cell files do not change. It is asked of every cell of a saturated
  MF-set, and saturation provides only collared fillers (see
  `MFSet.IsSaturated` under *Files*). It holds and passes on as the proofs
  need:
  - *Faces and isomorphisms.* A face of `X.face s` is a face of `X`, so
    the faces of a collared cell are collared, and a collar is carried
    along an isomorphism of cells, in particular to the cell of a
    retriangulation (`(PLCell.PLTriangulation.ofRetriangulation r).toPLCell`).
  - *Cells with one stratum*, the model circle among them, are collared,
    since their boundary is empty; so
    `MFSet.IsSaturated.exists_nonempty_iso_of_subsingleton` keeps its
    statement.
  - *Simplices.* For a face $F$ of a standard simplex, with barycenter $b$,
    the collar is affine on each simplex of the ordered product
    triangulation of $\partial F\times\Delta^1$ and sends the vertex
    $(v,t)$ to $(1-t/2)v+(t/2)b$; on the prism over a facet of $F$ it is a
    homeomorphism onto the frustum between that facet and its homothetic
    copy towards $b$.
  - *Products.* The closed strata of `X.prod Y` are the products
    $S\times T$ of closed strata, and
    $\partial(S\times T)=\partial S\times T\cup S\times\partial T$.
    Collars $c_S,c_T$ give one by rounding the corner, with collar depth
    $1/4$. For $u\in[0,1]$, let the push along $c_T$ send $c_T(y,b)$ to
    $c_T(y,\max(b,u/4+b/2))$ and fix the points off the image of $c_T$
    (`PLCell.BoundaryCollar.push`), and likewise along $c_S$. For
    $x\in\partial S$ the push of $x=c_S(x,0)$ is $c_S(x,u/4)$, so the map
    `PLCell.BoundaryCollar.prodFun` sending $((x,y),u)$ to the pair of
    pushes is $((x,t),u)\mapsto(c_S(x,u/4),\text{push of }t)$ on
    $\partial S\times T$, symmetrically on $S\times\partial T$, and
    $(c_S(x,u/4),c_T(y,u/4))$ at the corner. It is PL as a pair of PL
    pushes; on $[0,1)$ its image is the set where the smaller of the two
    collar coordinates is less than $1/4$.
  - *Cylinders.* The closed strata of `X.cylinder` are the
    $S\times\Delta^1$, the $S\times\{0\}$ and the simplices of the top end;
    refining the top end does not change the boundary of a closed stratum
    as a set, so the cylinder of a collared cell is collared by the
    points above.
  - *Extension of triangulations*,
    `PLCell.IsCollared.exists_triangulation_extending`. The compatible
    triangulations of Pardon's proof are PL triangulations of a cell, not
    `OrderedTriangulation.Retriangulation`s: the latter are linear
    subdivisions in the cell's barycentric coordinates, and a face
    identification, an arbitrary PL homeomorphism (`PLCell.Iso`), is
    simplicial onto one of them only if it is affine on each simplex of
    the smaller cell's triangulation, which no single triangulation
    arranges for all the face identifications that saturation supplies. A
    PL triangulation of `X` is a cell with the same space and strata
    together with an isomorphism from `X` whose map is the identity: an
    `OrderedTriangulation` of the space for which the identity is a
    `OrderedTriangulation.PLHomeomorph` from that of `X`, with the closed
    strata as subcomplexes. The lemma: for a collared cell `X` and a PL
    triangulation $T$ of $\partial X$ (the union of the proper closed
    strata) with those strata as subcomplexes, there is a PL triangulation
    of `X` that has $\partial X$ as a full subcomplex and restricts to $T$ on
    it. Let $c$ be the collar of $\partial X$. Read in the coordinates of
    $T\times\Delta^1$ and of `X`, $c$ is PL, so it is affine on each
    simplex of a finite subdivision $P$ of $T\times\Delta^1$
    (`TauCeti.IsPLOn.exists_isSubdivision_eqOn`), and, being injective,
    sends each simplex of $P$ onto a simplex: so $c$ is simplicial from
    $P$ onto a geometric complex $c(P)$. Subdivide the triangulation of `X`
    so that each of these finitely many simplices is a union of simplices
    (Tau Ceti's
    `Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty`);
    then the image of $c$ and the closure $Q$ of its complement are
    subcomplexes, meeting in $c(\partial X\times\{1\})$. Take a common
    subdivision $\tilde L$ of the restrictions of $c(P)$ and of that
    subdivision to $c(\partial X\times\{1\})$
    (`Geometry.SimplicialComplex.exists_finite_isSubdivision_isSubdivision`),
    extend $\tilde L$ over $Q$
    (`Geometry.SimplicialComplex.IsSubdivision.exists_finite_extension`),
    and let $L$ be its pullback along $c(\cdot,1)$, a subdivision of the
    top of $P$. Triangulate $\partial X\times\Delta^1$ with $T$ at $0$ and
    $L$ at $1$ by coning off the prisms $\sigma\times\Delta^1$, $\sigma$ in
    $T$, in order of dimension
    (`Geometry.SimplicialComplex.exists_subdivision_extending`). This
    complex, mapped by $c$, and the triangulation of $Q$ agree on
    $c(\partial X\times\{1\})$, where $c$ is simplicial from $L$ onto
    $\tilde L$; glued there they give the PL triangulation of `X`. This is
    the inductive step of Pardon's proof.
- **Why not `TauCeti.PLStructure`.** A `PLStructure` asks that the
  triangulating complex be a combinatorial manifold: every vertex link is
  a combinatorial sphere or ball. Pardon's proofs use the manifold
  condition only through collars, which the point above asks for
  directly; and Tau Ceti does not show that the combinatorial manifold
  condition passes to products: it has
  joins of combinatorial spheres and balls
  (`SimplicialComplex/Join/Combinatorial.lean`), but no product of
  `PLStructure`s. The conditions above are checked directly on the
  staircase simplices of an ordered product. Cells also carry strata and a vertex order, which a
  `PLStructure` does not.
- **PL maps are Tau Ceti's.** A map of cells is PL when, read in
  barycentric coordinates through the two homeomorphisms, it is the
  restriction of a map of coordinate spaces that is `TauCeti.IsPLOn` on
  the image of the source's realization: the condition of
  `TauCeti.PLStructure.IsPLMap`, whose proofs of the identity,
  composition, continuity and inverse laws the cell file adapts and
  credits by name. An isomorphism of cells is a homeomorphism, PL in both
  directions, that maps strata to strata. A retriangulation of a cell is a
  finite complex with a homeomorphism to it that is PL in this sense;
  subdivisions, common subdivisions and the extension of a subdivision of
  a subcomplex come from Tau Ceti's theorems on geometric complexes (*What
  there is*), applied to the realization of `K` in `ι → ℝ`, where
  barycentric coordinates live. These are the triangulations that
  Pardon's proof of Lemma 8.7.7 uses, and they are wider than the
  library's linear `OrderedTriangulation.Retriangulation`s; for the cells
  of a saturated MF-set, the extension of triangulations over collared
  cells builds them, by induction on dimension, so that all face
  identifications are simplicial.
- **Products, and where strict associativity lives.** The product of
  cells `M` and `M'` is `M × M'`, triangulated by
  `AbstractSimplicialComplex.orderedProdLex` on `ι ×ₗ ι'` through
  `orderedProdLexRealizationHomeomorph`, with the products of the strata; the
  lexicographic order is linear and agrees with the coordinatewise one on
  the chains that are the faces. Simplices are the full complexes on
  `Fin (n + 1)`, and the cylinders $M\times[0,1]$ of Pardon's proof of
  Lemma 8.7.7 are products with the standard $1$-simplex whose top end is
  stratified by the simplices of `K`. The model circle is
  `AddCircle (1 : ℝ)`, triangulated by the boundary of the standard
  $2$-simplex through the parametrization that is affine on each third,
  so that translations and subtraction are PL. Under the vertex bijection
  `Equiv.prodAssoc` the two ordered products of three complexes have the
  same faces, the triples whose projections are faces and which form
  chains coordinatewise; so the associator of cells is an isomorphism of
  complexes that keeps the order of the vertices of each simplex, and the
  same holds for the symmetry `Equiv.prodComm`. Strict associativity lives
  in the MF-sets: their product is symmetric monoidal with these
  associators and symmetries, the associativity of a flow module is
  stated with them. Chains are generated by pairs of an index and a map
  from its cell, with no quotient by isomorphisms of cells: an
  orientation-reversing isomorphism that fixes a map would make that
  generator $2$-torsion. So the products of chains are associative, with
  no homotopy, once one side is pushed forward along the associator and
  the symmetry of MF-sets, up to the associator of tensor products of
  complexes.
- **$S^1$-cells are trivial circle bundles.** An $S^1$-cell over a cell
  $N$ is $N\times S^1$, with $S^1$ acting on the second factor, the strata
  pulled back from $N$, and a continuous map $g:N\to(ES^1)_\mathcal Y$; the
  equivariant map from $N\times S^1$ is $(n,u)\mapsto u\cdot g(n)$.
  Isomorphisms over an isomorphism $\varphi$ of bases are
  $(n,u)\mapsto(\varphi(n),u+h(n))$ with $h:N\to S^1$ PL, commuting with
  the maps to $(ES^1)_\mathcal Y$. Pardon allows any PL circle bundle;
  trivial ones are enough, since they are closed under what the proofs
  use: faces, products with cells, cylinders, bundles over simplices, which
  are trivial, and products of two $S^1$-cells. The product of the
  $S^1$-cells over $N$ and $N'$, $(N\times S^1)\times(N'\times S^1)$ with the
  diagonal action, is isomorphic, equivariantly, to the $S^1$-cell over the cell
  $N\times N'\times S^1$, of dimension $\dim N+\dim N'+1$, with the map
  $(n,n',u)\mapsto(u\cdot g(n),g'(n'))$ into
  $(ES^1)_\mathcal Y\times(ES^1)_{\mathcal Y'}$, by the PL map
  $(n,n',u,w)\mapsto(n,u+w,n',w)$ from its total cell to the product. So the
  base of a product is a product of cells and the model circle, and no quotient needs a
  triangulation. This product is associative up to the PL isomorphisms
  $(u,v)\mapsto(u+v,v)$ of the circle factors, which are again
  identifications of the $S^1$-MF-sets. The forgetful map to MF-sets sends
  the $S^1$-cell over $N$ to the cell $N\times S^1$ with the equivariant
  map, and is compatible with products up to the isomorphism above.
- **No PL structure on the universal space.** Pardon asks that
  $(BS^1)_\mathcal Y$ be a union of compact polyhedra and the maps to it PL,
  and approximates singular simplices by PL ones. Here the maps to
  $(ES^1)_\mathcal Y$ are only continuous. The standard simplicial
  $S^1$-MF-set of the proof of Lemma 8.7.10 is indexed by the continuous maps
  $f:\Delta^n\to(ES^1)_\mathcal Y/S^1$, and its generator over $f$ is the
  $S^1$-cell over $\Delta^n$ with a lift of $f$, chosen by induction on
  $n$: over $\partial\Delta^n$ the generators of the faces, glued along
  their identifications, form a circle bundle pulled back from
  $(ES^1)_\mathcal Y$ along $f$, which extends over $\Delta^n$, so it has a
  continuous section and, by simplicial approximation, a PL one; changing
  that section by a PL map $\partial\Delta^n\to S^1$ of suitable degree
  (only for $n=2$, since $\pi_{n-1}(S^1)=0$ otherwise) makes the lift of
  $f$ that it defines extend over $\Delta^n$, and the section gives the
  identifications of the faces. So every singular simplex of the Borel
  construction is a generator exactly once, and no approximation is
  needed.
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
  trivializing open set of $(ES^1)_\mathcal Y$. This embedding is stated
  only for `Y : CircleMFSet.{0}`, whose space is in `Type 0` like its
  MF-set of bases, and its target `Z` is a `CircleMFSet.{0}` too: the
  Milnor total space of $(ES^1)_\mathcal Y$, or of
  $(ES^1)_\mathcal Y\sqcup S^1$ so that it is nonempty, stays in `Type 0`,
  and the map of spaces of `Y ⟶ Z` is `vertex 0`, composed with the
  inclusion `Sum.inl` in the second case. A space in a larger universe
  would not do. If `Z` is saturated and $y\in(ES^1)_\mathcal Z$, the
  circle cell over the point with constant map $y$ has empty boundary, so
  saturation gives an index of `Z` whose map meets the orbit of $y$.
  Hence $(ES^1)_\mathcal Z$ is the union of the orbits of the images of
  the maps of `Z`, indexed by a type in `Type 0` with cells in `Type 0`,
  and its cardinality is that of a type in `Type 0`; no larger
  $(ES^1)_\mathcal Y$ maps injectively into it. The cells attached at the
  later stages are also indexed by continuous maps into
  $(ES^1)_\mathcal Z$, and these indices must lie in `Type 0`. The
  homology computed with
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
file needs only `Basic.lean` and `ImplicitAtlas.lean` of part 70 (the
chains of a triple are indexed by its atlas indices), so part 70's
`Augmented.lean` and `Resolution.lean` build on it, as `DESIGN.md`
records.

## Files

| File | Contents |
|---|---|
| `Topology/ImplicitAtlas/Circle/Basic.lean` | almost free actions, equivariant implicit atlases, local $S^1$-orientability |
| `Topology/ImplicitAtlas/Circle/Chains/Basic.lean` | the cone model of equivariant chains: transfer, injectivity; the universal space and the Borel pairs are in `Topology/ImplicitAtlas/Circle/Chains/Borel/Basic.lean`, the product in `Topology/ImplicitAtlas/Circle/CrossProduct.lean`, the line bundle in `Topology/ImplicitAtlas/Circle/LineBundle/Basic.lean`, the Gysin sequence and the trivial action in `Topology/ImplicitAtlas/Circle/Gysin.lean`, the homotopy K-sheaf input in `Topology/ImplicitAtlas/Circle/LocalChains.lean`, and the homology comparison in `Topology/ImplicitAtlas/Circle/Chains/Homology.lean` |
| `Topology/ImplicitAtlas/Circle/Orbit.lean` | vanishing of the Euler class near an almost free orbit, equivariant local homology of a manifold at an orbit |
| `Topology/ImplicitAtlas/Circle/VirtualComplex/Basic.lean` | equivariant partial and total virtual complexes, comparison maps, the equivariant trace and its square with $s_*$ |
| `Topology/ImplicitAtlas/Circle/Localization.lean` | purity, the calculation, the vanishing of the class, dimension zero |
| `Topology/PL/Triangulation/Basic.lean` | triangulated compact spaces with ordered vertices: PL maps in barycentric coordinates; the model circle is in `Topology/PL/Triangulation/Circle.lean`; products and their associators, and the subtraction of the circle, are in `Topology/PL/Triangulation/Prod.lean` |
| `AlgebraicTopology/ChainModel/Cell/Basic.lean` | cells: strata and their pseudomanifold conditions, orientation modules and incidence signs, faces, cylinders, the model circle, fundamental chains; collared cells and the extension of triangulations over them are in `AlgebraicTopology/ChainModel/Cell/Collar.lean`; products of cells, their symmetry and associator, and the faces of products are in `AlgebraicTopology/ChainModel/Cell/Prod/Basic.lean` |
| `AlgebraicTopology/ChainModel/MFSet/` | MF-sets, their products, chains $C^\mathcal Y_\bullet$, saturation, comparison with singular homology (Lemma 8.7.7) |
| `AlgebraicTopology/ChainModel/CircleMFSet.lean` | $S^1$-cells, $S^1$-MF-sets, their products (including two equivariant factors), equivariant chains, saturation, comparison with equivariant homology and the transfer (Lemma 8.7.10) |
| `AlgebraicTopology/FlowCategory/ChainModel.lean` | flow modules of MF-sets and $S^1$-MF-sets over a flow category diagram, and their construction by induction (Proposition 8.7.11) |
| `AlgebraicTopology/FlowCategory/Circle/Partition.lean` | the doubled atlas of a partition into closed invariant parts, and the invariance of $\mathbb H$ under it |
| `AlgebraicTopology/FlowCategory/Circle.lean` | the five resolutions and the isomorphism $\mathbb H(\mathcal X)\cong\mathbb H(\mathcal X^0)$ |

## Definitions and their API

All in namespace `SymplecticGeometry` except where a Mathlib or Tau Ceti
namespace is named.

### `Circle/Basic.lean`

- `MulAction.IsAlmostFree (G X) : Prop := ∀ x : X, Finite (stabilizer G x)`,
  in `GroupTheory/GroupAction/AlmostFree.lean`, for a group acting on a
  type, with `isAlmostFree_iff`, the restriction to
  an invariant subset (`IsAlmostFree.subtype`), and an example: a free
  action (`IsCancelSMul`) is almost free
  (`IsAlmostFree.of_isCancelSMul`).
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
  (`CircleEquivariantAtlas.subatlas`, for atlases with boundary, and
  `.shrink`), along this library's `Topology/ImplicitAtlas/Subatlas.lean` and
  Tau Ceti's `Shrinking.lean`, which the independence argument needs.
- `CircleEquivariantAtlas.orientationSheafAction` (in `Circle/VirtualOrientation.lean`): the
  lift of the action to part 68's virtual orientation sheaf of a locally orientable atlas,
  through its characterizing isomorphisms on the charts.
- `CircleEquivariantAtlas.IsLocallyCircleOrientable k : Prop` (in
  `Circle/VirtualOrientation.lean`): locally
  orientable, and the stalk of $\mathfrak o_X$ at each point is fixed by
  the stabilizer of that point; with
  `isLocallyCircleOrientable_of_section` (a global section of $\mathfrak o_X$ whose germs
  span the stalks suffices, since `Circle` is connected).

### `Circle/Chains/Basic.lean`

- `circleUniversalSpace` (in `Circle/Chains/Borel/Basic.lean`):
  `TauCeti.MilnorTotalSpace Circle` with the free left action of `Circle` read off the right action of `Circleᵐᵒᵖ`, and
  `ContinuousSMul`, `ContractibleSpace` and freeness for it.
- `CirclePair`: the category of topological pairs with a continuous
  action of `Circle` preserving the subspace, and equivariant maps of
  pairs, with its forgetful functor `CirclePair.forget` to
  `TopPair`; in `Topology/Category/CirclePair.lean`, since it is not
  about atlases.
- `circleBorel P` (in `Circle/Chains/Borel/Basic.lean`), for an $S^1$-pair
  `P`: the pairs $(E(Y),E(Y'))$ and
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
- `circleChains.crossProduct` (in `Circle/CrossProduct.lean`), the product
  with the singular chains of a trivial $S^1$-space, with
  `crossProduct_assoc` (against Tau Ceti's cross product) and
  `transfer_crossProduct`.
- `circleChains.mono_map_of_subset`: injectivity for invariant subpairs.
- `circleChains.homologyIso` (in `Circle/Chains/Homology.lean`): the
  isomorphism of its homology in chain
  degree $j$ with the singular homology of the pair of Borel constructions
  $(B(Y),B(Y'))$ in degree $j$, through the Thom isomorphism of the line
  bundle $E(Y)\times_{S^1}\mathbb C$;
  `circleChains.exact_transfer` and its two neighbours (in
  `Circle/Gysin.lean`): the Gysin sequence,
  whose third map is identified with the cap product with the Euler class
  of the line bundle (`circleChains.gysin_eq_capEulerClass`).
- `circleChains.transfer_homology_eq_zero_of_trivial` (in
  `Circle/Gysin.lean`): for a trivial
  action, $\pi^!$ is zero on homology (Pardon, Lemma 8.1.2).
- The homotopy K-sheaf input (in `Circle/LocalChains.lean`): Mayer–Vietoris for invariant open covers and
  compact supports, as Tau Ceti's `CompactSupport.lean` and
  `LocalHomology/HomotopyKSheaf.lean` give for singular chains.

### `Circle/Orbit.lean`

- `exists_equivariant_retraction_orbit` (in `Topology/Circle/Orbit.lean`):
  Decision 2's retraction, for a locally compact Hausdorff $S^1$-space and
  a point with finite stabilizer.
- `eulerClass_eq_zero_near_orbit`: the Euler class of the Borel line
  bundle restricted to a small invariant compact neighbourhood of an orbit
  is zero when the order of the stabilizer is a unit (Pardon, Lemma 8.1.3).
- `circleChains_localHomology_orbit`: for a topological manifold of
  dimension $m$ with such an orbit, the equivariant local homology at the
  orbit vanishes outside degree $m-1$, and $\pi^!$ identifies it there
  with $\check H^0$ of the orbit with coefficients in the orientation sheaf
  (Pardon, Lemma 8.1.4, through part 67's duality).

### `Circle/VirtualComplex/Basic.lean`

For a finite set `B` of indices and `𝒮 : CircleEquivariantAtlas 𝒜`:

- `𝒮.partialVirtualComplex I hJB`, a K-presheaf of cochain complexes on
  $X/S^1$: the $\Gamma_B$-invariant equivariant chains of the deformation
  pair, with coefficients in Tau Ceti's
  `TauCeti.ImplicitAtlas.partialVirtualCoefficients`; its interval arrows,
  weighted as Tau Ceti's `partialVirtualComplexArrow`, and its interval
  diagram.
- `𝒮.virtualComplex B` and `𝒮.absoluteVirtualComplex B` (the latter in
  `Circle/VirtualComplex/Absolute.lean`): their totals,
  $C^\bullet_{S^1,\rm vir}(-\,\mathrm{rel}\,\partial;B)$ and
  $C^\bullet_{S^1,\rm vir}(-;B)$.
- `𝒮.comparison B : 𝒮.virtualComplex B ⟶ π_* (𝒜.virtualComplex B)` (in
  `Circle/VirtualComplex/Comparison.lean`), and
  the absolute one, induced by the transfer; the map from relative to
  absolute complexes, compatible with them.
- `𝒮.globalTrace B` (in `Circle/VirtualComplex/Trace.lean`), the
  equivariant $s_*$ into the equivariant chains of $E_B$ with the trivial
  action, and `𝒮.comparison_globalTrace`: the
  square with Tau Ceti's `globalTrace` and the transfer commutes.
- Products with the chains of $E$ for a larger index set, as Tau Ceti's
  virtual complexes have them, compatible with the comparison maps.

### `Circle/Localization.lean`

- `isPure_partialVirtualComplex` and the identification of its $H^0$ with
  $\pi_*j_!j^*\mathfrak o_X$ (Pardon, Lemma 8.5.1);
  `isPure_virtualComplex` with $H^0\cong\pi_*\mathfrak o_X$, and the same
  relative to the boundary (Proposition 8.5.2).
- The milestones of *Main results*.

### `Topology/PL/Triangulation/Basic.lean`

- `OrderedTriangulation M`, for a topological space `M`: a finite,
  linearly ordered vertex type, a finite `AbstractSimplicialComplex` on
  it, and a homeomorphism from its `Realization` onto `M`, as in
  `TauCeti.PLStructure` but with a vertex order and without the
  combinatorial manifold condition; with `compactSpace`, the standard
  simplex `OrderedTriangulation.stdSimplex ι`, and transport along a
  homeomorphism.
- `OrderedTriangulation.IsPLMap s t f`: the condition of
  `TauCeti.PLStructure.IsPLMap`, through `TauCeti.IsPLOn` in barycentric
  coordinates; `isPLMap_id`, `IsPLMap.comp`, `IsPLMap.continuous` and
  `IsPLMap.symm`, adapted from Tau Ceti's proofs; PL homeomorphisms.
- `OrderedTriangulation.addCircle`, in `Topology/PL/Triangulation/Circle.lean`:
  `AddCircle (1 : ℝ)` triangulated by the
  boundary of the standard $2$-simplex, with translations PL.
- Retriangulations, in `Topology/PL/Triangulation/Retriangulation.lean`: a
  subdivision of a given one compatible with finitely
  many subcomplexes and extending given subdivisions of them, from Tau
  Ceti's `Geometry.SimplicialComplex.IsSubdivision.exists_finite_extension`
  and `exists_isSubdivision_isSubdivision`.

### `Topology/PL/Triangulation/Prod.lean`

- `OrderedTriangulation.prod`: the triangulation of `M × N` by
  `AbstractSimplicialComplex.orderedProdLex` through
  `orderedProdLexRealizationHomeomorph`, with the projections PL, and
  `prodAssoc`, `prodComm`: the associator and the symmetry as isomorphisms
  of complexes that keep the order of the vertices of each simplex.
- The subtraction of `OrderedTriangulation.addCircle` is PL for the product
  triangulation.

### `AlgebraicTopology/ChainModel/Cell/Basic.lean`

- `PLCell`: a type with an `OrderedTriangulation` and a stratification by
  subcomplexes as in Decision 3, each closed stratum satisfying the
  pseudomanifold conditions given there; `PLCell.face`, `.prod` (in
  `ChainModel/Cell/Prod/Basic.lean`),
  `.cylinder` (the stratification of $M\times[0,1]$ that refines the top
  end by the simplices; in `ChainModel/Cylinder/Basic.lean`), `.simplex n` (in
  `ChainModel/Cell/StdSimplex.lean`), `.circle` (the model circle with
  one stratum); isomorphisms of cells, PL homeomorphisms that keep the
  strata; the orientation module of a stratum, free of rank one, and the
  incidence signs, with `PLCell.incidence_comp_incidence` (in
  `ChainModel/Incidence.lean`; the relation
  that gives $d^2=0$).
- The fundamental chain of a cell for a retriangulation compatible with
  its strata, whose boundary is the sum of those of its codimension-one
  faces with the incidence signs.

### `AlgebraicTopology/ChainModel/Cell/Collar.lean`

- `PLCell.IsCollared`, as in Decision 3; collared cells are closed under
  faces and isomorphisms of cells; cells with one stratum, the model
  circle and the standard simplices are collared; the product of two
  collared cells is collared (in `ChainModel/Cell/Prod/Collar.lean`), and
  so is the cylinder of a collared cell (in `ChainModel/Cylinder/Collar.lean`).
- `PLCell.IsCollared.exists_triangulation_extending`: the extension of a
  PL triangulation of the boundary over a collared cell, with a full
  boundary subcomplex, as in Decision 3
  (in `ChainModel/Cell/PLTriangulation/Collar/Extend.lean`).

### `AlgebraicTopology/ChainModel/MFSet/Basic.lean`

- `MFSet`: an index set with a `PLCell` for each index and
  strictly transitive face identifications; morphisms; the symmetric
  monoidal product, with the associators and symmetries of cells of
  Decision 3 (in `ChainModel/MFSet/Prod.lean` and
  `ChainModel/MFSet/Monoidal.lean`); the standard simplicial MF-set (in
  `ChainModel/MFSet/Simplicial.lean`); colimits along injections (in
  `ChainModel/MFSet/FilteredColimit.lean` and
  `ChainModel/MFSet/Pushout.lean`; Pardon's existence argument for
  boundary colimits).
- `MFSet.chains Y X R : ChainComplex (ModuleCat R) ℕ` (in
  `ChainModel/MFSet/Chains/Basic.lean`), in degree `n` the
  direct sum, over the pairs of an index of `Y` whose cell has a top
  stratum of dimension `n` and a continuous map from that cell to `X`, of
  the orientation module of the top stratum, with no quotient by
  isomorphisms of cells; the differential sums over the codimension-one
  faces, through the face identifications of `Y` and the incidence signs
  `PLCell.incidence`; relative chains; the cross product
  `MFSet.chainsProd` (in `ChainModel/MFSet/Chains/CrossProduct.lean`),
  and its associativity and symmetry, stated after
  pushing forward along the associator and the symmetry of MF-sets, built
  from `PLCell.prodAssoc`, `PLCell.prodComm` and the transport of
  orientations of `ChainModel/IsoOrientation/Prod.lean`.
- `MFSet.IsSaturated` (in `ChainModel/MFSet/Saturated.lean`): every cell
  of `Y` is collared (`PLCell.IsCollared`), and every morphism from the
  boundary of a collared cell into `Y` extends over its faces;
  `MFSet.exists_saturated_embedding`, for an MF-set whose cells are
  collared, such as the standard simplicial one; and
  `MFSet.IsSaturated.homologyIsoSingular` (Pardon, Lemma 8.7.7; in
  `ChainModel/MFSet/Chains/SingularHomology.lean`), canonical: it does
  not depend on the morphism from the simplicial MF-set. Its core, that
  the pushforward `MFSet.chainsPushforward` along a morphism
  `f : MFSet.simplicial ⟶ Y` into a saturated `Y` is a quasi-isomorphism,
  follows the route below.

#### Route: the pushforward from the simplicial MF-set is a quasi-isomorphism

Pardon's proof of Lemma 8.7.7 triangulates every cell of `Y` so that the
face identifications are simplicial and the image of `f` carries the
standard simplices. It then builds a chain map `T` back to the simplicial
chains with `f_* ∘ T` homotopic to the identity, by cylinders over the
triangulated cells folded back into `Y`, and `T ∘ f_*` equal to the
identity. The library's triangulations are `OrderedTriangulation`s, whose
vertices carry one linear order, and the simplices of a fundamental chain
and the faces at the end `1` of a cylinder are read in that order. Then
`T ∘ f_* = 𝟙` cannot be had. Let $c$ be a $2$-cell of `Y` filled by
saturation over the boundary of the standard $2$-simplex with vertices
$A,B,C$, where each of its three edges goes to `f.map 1`, sending
$A,B$, then $B,C$, then $C,A$ to the vertices $0,1$ of the standard
$1$-simplex. If the triangulations are the standard ones on the image of
`f`, each edge of $c$ is a single simplex, so the order of the triangulation
of $c$ would need $A<B<C<A$. So the route subdivides first. Barycentric
subdivision gives every vertex a rank, the dimension of the simplex whose
barycenter it is. Vertices of one simplex have distinct ranks, and a
simplicial isomorphism keeps them. Order the vertices by the order dual of
a linear extension (Mathlib's `LinearExtension`) of inclusion of faces. This
order may put either of two faces first when neither contains the other,
whatever their ranks, but the faces of a simplex form a chain, so along each
simplex the rank strictly decreases. Hence every face identification
preserves the order on each simplex. Along each simplex this order puts the
barycenter of the largest face first, as `TauCeti.BarycentricSubdivision.vertex` does.

The standard simplices on the image of `f` raise a second problem, for
gluing. Pardon's triangulations are semisimplicial, so two of their
simplices may have the same vertices; the library's are simplicial
complexes, in which a simplex is its set of vertices. Let `C` be a
collared $2$-cell whose boundary circle is cut by two points $p$, $q$ into
two arcs, each a stratum, and let both arcs have the face `f.map 1`, with
$p\mapsto 0$ and $q\mapsto 1$ on both; saturation provides such a cell. If
`f.map 1` carries the standard triangulation, a single edge, then both
arcs are the edge with vertices $p$, $q$ in any triangulation of `C`
compatible with its faces, so the two closed strata would be one set. So
the triangulations of step 2 are *chain-stratified*: for every simplex, the
strata of the points of its vertices form a chain, and the simplex lies in
the closed stratum of the greatest of them. A standard simplex is not
chain-stratified, its vertices lying in pairwise incomparable strata, but
its barycentric subdivision is: a simplex of the subdivision is a chain of
faces, the barycenter of a face lies in the open stratum of that face, and
the simplex lies in the largest face of the chain. For chain-stratified
face triangulations, two simplices of the boundary with the same vertices
lie in the closed stratum of the greatest stratum of those vertices, where
both are simplices of one face triangulation, so they are equal, and the
face triangulations glue. Hence step 2 puts the subdivided standard
triangulation on the image of `f`, and after the subdivision that orders
the triangulations, the map `T ∘ f_*` on the image of `f` is the square of
Tau Ceti's singular barycentric subdivision `TauCeti.singularSubdivision`.
That is homotopic to the identity (`TauCeti.singularSubdivisionHomotopy`,
twice), so `f_*` is a homotopy equivalence.

The steps, in building order:

1. **Subdivided cells**, `ChainModel/Cell/Subdivision/Basic.lean`.
   `PLCell.subdivision X`: the cell with the space and strata of `X`,
   triangulated by the barycentric subdivision of its triangulation with
   the vertices ordered by the order dual of a `LinearExtension` of
   inclusion of faces, so that the rank strictly decreases along every
   simplex (`PLCell.strictAntiOn_subdivisionRank`). It is built as the cell of the
   retriangulation (`(PLCell.PLTriangulation.ofRetriangulation r).toPLCell`) whose complex is the
   barycentric subdivision of `X.triangulation.K.coordComplex`, so that
   the pseudomanifold conditions come from
   `PLCell.isPseudomanifold_stratumSubcomplex`. The
   abstract complex and the homeomorphism of realizations are Tau Ceti's
   (`TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision`,
   `AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph`,
   which is affine on each simplex). API: the isomorphism
   `PLCell.subdivisionIso X : X ⟶ X.subdivision`, the identity on points
   (`(PLCell.PLTriangulation.ofRetriangulation r).isoToPLCell`); an isomorphism of cells realized
   by an equivalence of vertices gives one of the subdivisions,
   `PLCell.Iso.subdivision`, realized by the equivalence of faces, which
   is strictly monotone on every face of the subdivision; and the
   fundamental singular chain (`PLCell.fundamentalSingularChain`) of the
   top stratum of `(PLCell.simplex n).subdivision`, with the standard
   orientation and read in Mathlib's topological simplex through
   `PLCell.simplexHomeomorphToTop`, is `TauCeti.singularSubdivisionX`
   of the identity simplex. Both sides are chain maps when applied to
   singular simplices, and they agree in degree `0`, so a sign that the
   orientation conventions could give is forced to be `1`. No blockers.
2. **Compatible triangulations of an MF-set**,
   `ChainModel/MFSet/Triangulation.lean`. `MFSet.Triangulation Y`: for
   each index `i` a PL triangulation of `Y.cell i` (Decision 3), as a
   cell `cell i` with an isomorphism `Y.cell i ⟶ cell i` whose map is the
   identity. For each `i` and stratum `s`, the face identification
   `Y.faceIso i s`, conjugated by these isomorphisms, is realized by an
   equivalence of vertices, as `PLCell.Iso.cylinder` asks. The
   predicate `MFSet.Triangulation.IsOrdered` asks that each of these
   equivalences be strictly monotone on every face of the triangulation.
   `MFSet.Triangulation.subdivision`, which applies step 1 to every cell,
   is ordered. `MFSet.IsSaturated.exists_triangulation`: for `Y`
   saturated and `f : MFSet.simplicial ⟶ Y`, a triangulation of `Y`
   whose PL triangulations are all chain-stratified and for which the
   inverse of `PLCell.subdivisionIso (PLCell.simplex n)`, followed by
   `f.iso n` and the isomorphism of `f.map n`, is realized by an
   equivalence from the vertices of `(PLCell.simplex n).subdivision`
   (`f.map` is injective, since the cells of `MFSet.simplicial` have
   distinct dimensions). Chain-stratified is the predicate
   `OrderedTriangulation.StratifiedPLTriangulation.IsChainStratified`, in
   `Topology/PL/Triangulation/Stratified.lean`, which covers PL
   triangulations of a cell and of its boundary alike: every simplex of
   the triangulating complex lies in the subcomplex of a stratum `u`, and
   the strata of the points of its vertices form a chain whose greatest
   element is `u`. Its API: it is kept by transport along an isomorphism
   of cells (`PLCell.PLTriangulation.map`,
   `PLCell.BoundaryPLTriangulation.map`) and by restriction to a face
   (`PLCell.PLTriangulation.face`), and the PL triangulation that
   `PLCell.subdivisionIso X` gives is chain-stratified for every cell `X`
   (`PLCell.isChainStratified_subdivision`). The proof of
   `exists_triangulation` is the induction on dimension of
   `ChainModel/MFSet/Extension.lean`. On the image of `f` the
   triangulation is that of `(PLCell.simplex n).subdivision`. For any
   other index `i`, the triangulations already chosen on the proper
   faces, carried along `Y.faceIso i s`, agree where two faces meet by the
   axioms of an MF-set. Since they are chain-stratified, they glue into a
   PL triangulation of `∂(Y.cell i)` that is chain-stratified (#27172):
   two simplices of different faces with the same vertices lie in the
   closed stratum of the greatest stratum of their vertices and are
   simplices of its triangulation, so they are one simplex.
   `PLCell.IsCollared.exists_triangulation_extending` extends it over the
   cell. The extension is chain-stratified because its boundary subcomplex
   is full, a simplex whose vertices all lie on the boundary lying in it:
   level `0` of the collar's prism is a full subcomplex
   (`OrderedTriangulation.Retriangulation.isFull_prismLevel`)
   and the rest of the cell has no vertex on the boundary. A simplex with
   a vertex off the boundary then has the greatest stratum among those of
   its vertices, and its face on the boundary is a simplex of the boundary
   triangulation. The extension theorem has this fullness as a
   conclusion. Blocked by step 1 and the collar building issues
   (#25582, #25583).
3. **The cylinder MF-set of an ordered triangulation**,
   `ChainModel/MFSet/TriangulationCylinder.lean`.
   `MFSet.triangulationCylinder (τ.simplicialAssignment hτ)`, for
   `τ : Y.Triangulation` ordered.
   Its indices are those of `Y` at the end `0`, a cylinder
   `(τ.cell i).cylinder` for each index `i` of `Y`, and the standard
   simplices `PLCell.simplex n` at the end `1`. On the copy of `Y` the
   faces are those of `Y`. On the simplices they are those of
   `MFSet.simplicial`. On the cylinder of `i`, the face at `atZero s` is
   `Y.faceIdx i s` at the end `0`, through `PLCell.cylinderFaceAtZeroIso`
   and the isomorphism of `τ`. The face at `interval s` is the cylinder of
   `Y.faceIdx i s`, through the cylinder (`PLCell.Iso.cylinder`) of the
   conjugated face identification. The face at `atOne σ` is the simplex
   of dimension `σ.card - 1`, through `PLCell.cylinderFaceAtOneIso` and
   the increasing identification of `stdSimplex σ` with
   `PLCell.simplex (σ.card - 1)`. Monotonicity on faces is what makes
   the last two kinds compatible. The inclusions
   `MFSet.triangulationCylinderι₀ : Y ⟶ _` and
   `MFSet.triangulationCylinderι₁ : MFSet.simplicial ⟶ _` are injective on
   indices with disjoint ranges, so the morphism from their coproduct
   (`MFSet.sigma`, `MFSet.sigmaDesc`) is injective on indices. Its case of
   `MFSet.simplicial` with its standard triangulation is the cylinder
   MF-set that `ChainModel/MFSet/SimplicialCylinder.lean` reads through
   the standard simplices.
   Blocked by step 2.
4. **The retraction**, in the same file or next to it.
   `MFSet.IsSaturated.exists_triangulationCylinder_retraction`: for `Y`
   saturated, `f : MFSet.simplicial ⟶ Y` and any ordered `τ`, such as
   the subdivision of the triangulation of step 2, there is
   `h : MFSet.triangulationCylinder (τ.simplicialAssignment hτ) ⟶ Y` with
   `MFSet.triangulationCylinderι₀ ≫ h = 𝟙 Y` and
   `MFSet.triangulationCylinderι₁ ≫ h = f`. It is the extension property
   of saturated MF-sets along morphisms injective on indices (#25484),
   applied to the morphism from the coproduct of `Y` and
   `MFSet.simplicial` to `Y` given by `𝟙 Y` and `f`. The cylinders are
   collared because the cells of `Y` are, the isomorphisms of `τ` carry
   collars, and the cylinder of a collared cell is collared (Decision 3).
   These are the cylinders of the cell isomorphic to `Y.cell i` that
   carries the new triangulation, not `(Y.cell i).cylinder`. Blocked by
   step 3, #25484 and the collar building issue.
5. **The map to simplicial chains and the homotopy**,
   `ChainModel/MFSet/Chains/Triangulation/ToSimplicial.lean` (the map) and
   `ChainModel/MFSet/Chains/Triangulation/Cylinder/Homotopy.lean` (the homotopy).
   `MFSet.Triangulation.chainsToSimplicial τ hτ :
   Y.chains X R ⟶ MFSet.simplicial.chains X R`. It sends the summand of
   a generator `(i, σ)` to the pushforward along `σ` of the fundamental
   singular chain of the top stratum of `τ.cell i`, with the orientation
   carried by `PLCell.Iso.orientationEquiv`, read as a chain of
   `MFSet.simplicial`: each of its simplices is a generator of index its
   dimension. It is `MFSet.Family.chainsAlong` of
   `MFSet.cellMapFamilyHomAlong X (τ.simplicialAssignment hτ)`, the map along
   the restrictions of a map on a cell to its simplices. The homotopy: in
   degree `n`, the generator `(i, σ)` goes to the generator of the
   cylinder of `i` with the map `σ` composed with the first projection and
   the orientation `PLCell.orientationCylinderInterval`. Its boundary,
   by `PLCell.incidence_cylinder_orientationCylinderInterval` (faces
   `interval t`) and `PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne`
   (faces `atOne σ`), together with the incidence at the face
   `atZero ⊤`, which `Cylinder/` does not have yet and this step adds
   beside `Cylinder/IncidenceAtOne.lean`, gives a homotopy between the
   pushforwards along `MFSet.triangulationCylinderι₀` and along
   `MFSet.triangulationCylinderι₁` after `chainsToSimplicial`, up to the
   signs of the incidence maps. Blocked by step 3.
6. **The composite on the simplicial MF-set**, in the file of the map of
   step 5.
   For `τ` the subdivision of a triangulation as step 2 gives it for `f`,
   `chainsPushforward f ≫ chainsToSimplicial τ hτ` is, through
   `MFSet.simplicialChainsIso`, the composite of
   `TauCeti.singularSubdivisionChainMap` with itself, by step 1 and the
   transport of fundamental chains along `f.iso n`. The cell there is
   `(PLCell.simplex n).subdivision.subdivision`. Each top simplex of
   `(PLCell.simplex n).subdivision`, read in its vertex order, is an
   affine simplex of the standard simplex, on which the second
   subdivision is the barycentric subdivision of that simplex, so its
   fundamental singular chain is `TauCeti.singularSubdivision` of the
   chain of step 1, by naturality of the singular subdivision. Since
   `MFSet.simplicialChainsIso` takes the MF-set, the space and the ring
   in one universe, so does this step. Blocked by steps 1, 2 and 5.
7. **The quasi-isomorphism**, `ChainModel/MFSet/Chains/QuasiIso.lean`.
   `MFSet.IsSaturated.quasiIso_chainsPushforward`: for `Y` saturated and
   `f : MFSet.simplicial ⟶ Y`, `QuasiIso (MFSet.chainsPushforward X R f)`.
   Pushing the homotopy of step 5 forward along the retraction `h` of
   step 4, and using `MFSet.chainsPushforward_comp`, gives
   `chainsToSimplicial τ hτ ≫ chainsPushforward f` homotopic to the
   identity. Step 6 and `TauCeti.singularSubdivisionHomotopy`, applied
   twice, give the other composite homotopic to the identity, so the two
   maps form a `HomotopyEquiv` and `HomotopyEquiv.quasiIso_hom`
   concludes. Blocked by steps 4 and 6.

The cylinders between two morphisms from `MFSet.simplicial` of #25275,
#25294 and #25295 do not enter this route. They give the independence of
the choice of `f` in `MFSet.IsSaturated.homologyIsoSingular`.

### `AlgebraicTopology/ChainModel/CircleMFSet.lean`

- `CircleCell Y` (in `CircleMFSet/Cell.lean`), for a space `Y` with an action of
  `Circle`: a `PLCell` `N` with a continuous map `N → Y`, read as the equivariant map
  $(n,u)\mapsto u\cdot g(n)$ on $N\times S^1$; its total cell
  `N.prod PLCell.circle`; isomorphisms over isomorphisms of bases, shifted
  by PL maps $N\to S^1$; faces; the product with a `PLCell`, and the
  product of two, over $N\times N'\times S^1$, with the isomorphism of
  Decision 3 from its total cell to the product of their total cells.
- `CircleMFSet`: an MF-set of bases with a space $(ES^1)_\mathcal Y$ with a
  free, jointly continuous action of `Circle` whose quotient map is a
  principal bundle, and for each index a `CircleCell` into
  $(ES^1)_\mathcal Y$, compatible with the faces; its forgetful map to
  MF-sets, which keeps the total cells; products with MF-sets and with
  $S^1$-MF-sets, with $(ES^1)_{\mathcal Y\times\mathcal Y'}=
  (ES^1)_\mathcal Y\times(ES^1)_{\mathcal Y'}$, and their associators.
- `CircleMFSet.chains`, equivariant chains, generated by the pairs of an
  index and an equivariant map from its total cell into
  $X\times(ES^1)_\mathcal Y$ over the given map, with no quotient by
  isomorphisms, in the degree of the base; the transfer to `MFSet.chains` of
  one degree higher and the products, including the product of two
  equivariant chains into equivariant chains of one degree higher, whose
  associativity is stated after pushing forward along the associators of
  $S^1$-MF-sets, with the circle shears $(u,v)\mapsto(u+v,v)$.
- `CircleMFSet.IsSaturated` (in `CircleMFSet/Saturated.lean`;
  contractible $(ES^1)_\mathcal Y$, collared
  bases, and every `CircleCell` over a collared base into
  $(ES^1)_\mathcal Y$ whose faces are in $\mathcal Y$ occurs; total cells
  are then collared, as products with the model circle), `exists_saturated_embedding` (through
  `TauCeti.MilnorTotalSpace`, as in Decision 3, for `Y` and its target `Z`
  in `CircleMFSet.{0}`, with `vertex 0` as the map of spaces: a saturated
  circle MF-set has a space of the size of a type in `Type 0`, being
  covered by the orbits of the maps of its indices), the standard simplicial
  $S^1$-MF-set of Decision 3, and `CircleMFSet.IsSaturated.homologyIso` (Pardon, Lemma
  8.7.10): the isomorphism with $H^{S^1}_\bullet$ of `Circle/Chains/Basic.lean`,
  with the transfer inducing $(-1)^n\pi^!$ on homology for the generator
  `w₀` of step 9b (step 9 of its route).

#### Route: `CircleMFSet.IsSaturated.homologyIso`

**The statement.** For `Y : CircleMFSet.{0}` with `hY : Y.IsSaturated`, a
commutative ring `R : Type` and `X : Type` with a continuous action of
`Circle`, `CircleMFSet.IsSaturated.homologyIso hY X R n` identifies
`(Y.chains X R).homology n` with the cohomology of
`(circleChains R).obj` of the circle pair $(X,\emptyset)$ in cochain degree
$-(n+1)$. It is built through $H_n(B(X);R)$ and composed with the inverse of
`circleChains.homologyIso`, so that `circleChains.transfer` can be read on
it directly; the isomorphism with $H_n(B(X);R)$ is a step of its own
(`homologyIsoBorel`, step 8). Both are natural in continuous equivariant
maps of `X` (stated as squares, with `MFSet.Family.chainsMap` of
`CircleMFSet.equivariantFamilyMap`), and neither depends on the choices
made in the proof. Everything lives in `Type`: `Y` must be a
`CircleMFSet.{0}` (the standard simplicial circle MF-set is indexed by maps
into the orbit space of `Y.space`), and `MFSet.simplicialChainsIso`, used in
step 2, takes the MF-set, the space and the ring in one universe. The
relative version for an invariant subspace of `X` is not part of this
route. The chains of a triple of #17585 may need it; it would follow from
the absolute one by the five lemma, as
`MFSet.IsSaturated.relHomologyIsoSingular` follows from
`MFSet.IsSaturated.homologyIsoSingular`, once circle MF-sets have relative
chains, and that issue should ask for it if it needs it.

**Why the route of Lemma 8.7.7 does not carry over as it is.** Write
$E$ = `Y.space` and $q:(X\times E)/S^1\to E/S^1$ for the map of orbit
spaces. A generator `(i, σ)` of `Y.chains X R` is determined by
$x=\sigma(\cdot,0)$, and its orbit map $n\mapsto[x(n),Y.\mathrm{map}\,i\,n]$
into $(X\times E)/S^1$ does not see the face shifts, which cancel in the
orbit. So `Y.chains X R` maps to the singular chains of $(X\times E)/S^1$
by triangulating the base cells, as `MFSet.Triangulation.chainsToSimplicial`
does (step 5), and the singular chains map back by the pushforward along a
morphism from `CircleMFSet.simplicial hE` (step 2). One composite is
homotopic to the identity by an acyclic-carrier argument on the standard
simplex, which needs no special triangulation of the image (step 5). The
other needs a cylinder, as in step 4 of the route of Lemma 8.7.7, from `Y`
to the simplices of its triangulated cells. Here the two notes of the
reviews of #17359 and #24991 bite: the restriction of `Y.map i` to a
simplex of the triangulation and the lift `CircleMFSet.simplicialLift` of
its image in $E/S^1$ differ by a map to the circle that is only continuous,
while face shifts of circle MF-sets must be PL. So the cylinder ends at a
circle MF-set whose indices are lifted simplices up to PL shifts (step 3),
and one more homotopy, by prisms, passes from there to the chosen lifts
(step 7). Neither the prisms nor the cylinder ask for a lift on a cell
other than a simplex: the prisms are triangulated, and each simplex gets
its lift from `CircleMFSet.exists_lift_simplex_smul_of_faces`.

The steps, in building order:

1. **Orbit spaces of products, and the Borel comparison**,
   `Topology/FiberBundle/Principal/OrbitProd.lean` and
   `Topology/ImplicitAtlas/Circle/Chains/Borel/Universal.lean`. For `Z`
   with `HasPrincipalOrbitBundle Circle Z` and any space `F` with a
   continuous action, the map $(Z\times F)/S^1\to Z/S^1$ induced by
   `Prod.fst` has a `TauCeti.MapFiber.Atlas` with model fibre `F`: over the
   base set of an equivariant chart $u$ of the orbit projection of `Z`
   (`OrbitFiber.trivialization_apply_smul`), $[z,v]\mapsto([z],u(z)^{-1}v)$,
   as `TauCeti.AssociatedBundle.totalSpaceLiftTrivialization` builds its
   charts. Hence it is a Serre
   fibration (`TauCeti.MapFiber.Atlas.mem_serreFibrations`), and when `F`
   is contractible a weak homotopy equivalence, by
   `TauCeti.MapFiber.Atlas.isWeakHomotopyEquivalence`, every fibre being
   homeomorphic to `F`; so it induces
   isomorphisms on singular homology
   (`ContinuousMap.IsWeakHomotopyEquivalence.isIso_singularHomologyMap`). For
   a contractible $E$ with a principal orbit bundle, apply this to
   $W=(X\times E)\times ES^1$ over $X\times E$ (principal by
   `HasPrincipalOrbitBundle.comap` along `Prod.snd`) and to $W$, reordered, over
   $E(X)=X\times ES^1$ (principal by `circleBorel.hasPrincipalOrbitBundle`)
   with fibre $E$. The zigzag gives
   `circleBorel.universalHomologyIso : H_n((X × E)/S¹; R) ≅ H_n(B(X); R)`,
   natural in `X`. No blockers.
2. **The chains of the simplicial circle MF-set are singular chains of the
   orbit space**, `CircleMFSet/Chains/Orbit.lean` (the morphism of
   families) and `CircleMFSet/Chains/Simplicial.lean`. For every circle
   MF-set `Y`, `CircleMFSet.orbitFamilyHom` is the morphism of families over
   `Y.base` from `Y.equivariantFamily X` to
   `Y.base.cellMapFamily ((X × Y.space)/S¹)` sending `σ` to
   $n\mapsto[\sigma(n,0)]$; it commutes with the restrictions to faces
   since the face identifications of `Y.toMFSet` only shift the circle
   coordinate. For `simplicial hE`, whose base is
   `MFSet.singular (E/S¹)`, it is combined with
   `MFSet.singularToSimplicial` into a morphism of families over that
   morphism (`MFSet.Family.HomOver`), whose pushforward
   (`MFSet.Family.chainsPushforward`) followed by
   `MFSet.simplicialChainsIso` is
   `CircleMFSet.simplicialChainsIso hE X R :
   (simplicial hE).chains X R ≅ (singularChains R).obj ((X × E)/S¹)`.
   It is bijective on generators: a singular simplex $\varphi$ of
   $(X\times E)/S^1$ lies over $f=q\circ\varphi$, lifts through the
   principal bundle $X\times E\to(X\times E)/S^1$
   (`TauCeti.MapFiber.Atlas.exists_lift_stdSimplex`) to $(a,b)$, and
   $b=\theta\cdot$ `simplicialLift hE n f` for a unique continuous $\theta$
   (`OrbitFiber.existsUnique_continuousMap_smul_eq`), so $\varphi$ is the
   orbit map of the generator over $f$ with $x=\theta^{-1}a$, and of no
   other. The isomorphisms of cells of `MFSet.singularToSimplicial` are
   identities, so the orientations and face coefficients are those of
   `MFSet.simplicial`, which `MFSet.simplicialChainsIso` already matches
   with the singular signs. Natural in `X`. No blockers.
3. **The circle MF-set of lifted simplices up to PL shifts**,
   `CircleMFSet/Simplicial/PL.lean`. For `hE : HasPrincipalOrbitBundle
   Circle E`, `CircleMFSet.simplicialPL hE`: its indices are pairs of `n`
   and a class of continuous maps `simplex n → E` for the relation
   $g\sim p\cdot g$ with $p$ PL to the circle; its base MF-set has the cells
   and face identifications of `MFSet.simplicial`, the face of a class being
   the class of the restriction, built as `MFSet.singular` is; its map at a
   class is a chosen representative, and its face shifts are the PL maps
   between a representative restricted to a face and the representative of
   the face, unique by freeness. The cells are standard simplices, hence
   collared. `CircleMFSet.simplicialToSimplicialPL hE :
   simplicial hE ⟶ simplicialPL hE` sends `f` to the class of
   `simplicialLift hE n f`, with shift the PL map to its representative; it
   is injective on indices, since the class determines its image in
   $E/S^1$. The orbit map of step 2 is defined on its chains too, as a
   chain map `CircleMFSet.simplicialPLToSingular hE X R` (in
   `CircleMFSet/Chains/Simplicial.lean`) to the singular
   chains of $(X\times E)/S^1$, but it is not injective on generators.
   Blocked by step 2.
4. **Extension into a saturated circle MF-set**,
   `CircleMFSet/Extension.lean`.
   `CircleMFSet.IsSaturated.exists_comp_eq_of_injective`: for `Y`
   saturated, `Z` with collared bases, `ψ : A ⟶ Z` injective on indices,
   `g : A ⟶ Y`, and a continuous equivariant `φ : C(Z.space, Y.space)`
   with `Hom.spaceMap ψ` followed by `φ` equal to `Hom.spaceMap g`, there
   is `h : Z ⟶ Y` with `ψ ≫ h = g` and map of spaces `φ`. It adapts
   `MFSet.IsSaturated.exists_restrict_union_extension` and
   `MFSet.IsSaturated.exists_comp_eq_of_injective`. The induction starts
   from `g` read on `A` with its space changed along `Hom.spaceMap ψ`
   (`CircleMFSet.changeSpace`), and the extension over the circle cell of
   each new index comes from
   `CircleMFSet.IsSaturated.exists_extension_of_spaceMap`, which takes a
   morphism from its boundary with any map of spaces. With `A` without
   indices it gives morphisms
   `simplicialPL Y.hasPrincipalOrbitBundle ⟶ Y`, and every morphism
   `simplicial Y.hasPrincipalOrbitBundle ⟶ Y` extends along
   `simplicialToSimplicialPL` to one with the same map of spaces. No
   blockers.
5. **From equivariant chains to singular chains of the orbit space**,
   `CircleMFSet/Chains/ToSingular/Basic.lean`, and the composite with
   `chainsPushforward F` below in `CircleMFSet/Chains/ToSingular/Simplicial.lean`.
   For an ordered triangulation `τ`
   of `Y.base` (one exists when the cells are collared:
   `MFSet.HasCollaredCells.exists_triangulation` from the MF-set without
   indices, then `MFSet.Triangulation.subdivision`),
   `CircleMFSet.chainsToSingular τ hτ : Y.chains X R ⟶
   (singularChains R).obj ((X × Y.space)/S¹)` is `MFSet.Family.chainsMap`
   of `orbitFamilyHom`, then `MFSet.Triangulation.chainsToSimplicial τ hτ`
   for the space $(X\times E)/S^1$, then `MFSet.simplicialChainsIso`;
   natural in `X`. For `F : simplicial hE ⟶ Y` with $E$ = `Y.space` and
   `Hom.spaceMap F = ContinuousMap.id` (the convention of
   `CircleMFSet.IsSaturated.exists_extension`; every morphism out of
   `simplicial _` or `simplicialPL _` that this route builds has it, and for another map of spaces $\phi$ the composite below
   is followed by $1\times\phi$), the composite of `chainsPushforward F`
   and `chainsToSingular τ hτ`, read through step 2, sends a singular simplex $\varphi$ to
   $\varphi_*(c_f)$, where $c_f$ is a singular chain of the standard
   simplex that depends only on $f=q\circ\varphi$ (the fundamental chain
   of the triangulated cell of `F.base.map f`, read back through
   `F.base.iso f`): the orbit map of the image of a generator is the orbit
   map of the generator read through that isomorphism. These $c_f$ satisfy
   the face relations of a chain map and are the point in degree `0`, so
   a chain $h_f$ with
   $\partial h_f=c_f-\iota_n-\sum_i(-1)^i(d^i)_*h_{f\circ d^i}$ exists by
   induction on `n`, the right side being a cycle of the singular chains of
   the contractible simplex; $\varphi\mapsto\varphi_*(h_{q\circ\varphi})$
   is a homotopy from that composite to the identity. Blocked by step 2.
6. **The cylinder onto lifted simplices**,
   `CircleMFSet/TriangulationCylinder.lean` and
   `CircleMFSet/Chains/Triangulation.lean`. For `τ` ordered, the circle
   MF-set `CircleMFSet.triangulationCylinder τ hτ`, with space `Y.space`:
   `Y` at the end `0`, a cylinder `(τ.cell i).cylinder` over each index
   with map $(n,t)\mapsto$ `Y.map i n` and the face shifts of `Y`, and
   `simplicialPL Y.hasPrincipalOrbitBundle` at the end `1`, the face of
   the cylinder of `i` at `atOne σ` being the class of `Y.map i` on the
   simplex `σ`, with the PL shift to its representative. Its base is
   `MFSet.triangulationCylinder` with the base of `simplicialPL` in place
   of `MFSet.simplicial` at the end `1`: generalize that definition to an
   end-`1` MF-set of simplices with an assignment of the simplices of `τ`
   compatible with faces, the existing one being the case of
   `MFSet.simplicial` with the assignment by dimension. Unlike
   `MFSet.simplicial`, that end needs classes up to PL shifts: with the
   lifted simplices themselves, the faces of faces through `interval s`
   and through `atOne σ` would be two indices, differing by the face shift
   of `Y`. Step 4 gives `h : triangulationCylinder τ hτ ⟶ Y` with
   `ι₀ ≫ h = 𝟙 Y`, and `G : simplicialPL _ ⟶ Y` its restriction to the
   end `1`. The circle forms of `MFSet.Triangulation.chainsToSimplicial`
   and `MFSet.Family.CylinderData.chainsCylinderHomotopy`, for
   `Y.equivariantFamily`, give a chain map `T` to the chains of
   `simplicialPL` with `T ≫ chainsPushforward G` homotopic to the
   identity, and `T ≫ simplicialPLToSingular = chainsToSingular τ hτ`. Write
   the circle forms by generalizing the MF-set ones to families where
   that is shorter than adapting them, and credit what they adapt.
   Blocked by steps 3, 4 and 5.
7. **The prism homotopy**, `CircleMFSet/Prism.lean` and
   `CircleMFSet/Chains/Prism.lean`. Let $\rho$ be
   `simplicialPLToSingular` followed by the inverse of
   `CircleMFSet.simplicialChainsIso`. For `G : simplicialPL hE ⟶ Y`,
   `chainsPushforward G` with `Hom.spaceMap G = ContinuousMap.id` (so
   $E$ = `Y.space`) is homotopic to $\rho$ followed by
   `chainsPushforward (simplicialToSimplicialPL hE ≫ G)`. Take
   `Q := simplicialPL` of $E\times[0,1]$ (with `Circle` acting on $E$;
   principal by `HasPrincipalOrbitBundle.prod`) and its two ends
   `ι₀, ι₁ : simplicialPL hE ⟶ Q`. The prism operator `P` of degree `1`
   sends the generator of a class `[g]` of dimension `k` to the
   alternating sum of the generators of the classes of lifts of the
   staircase `(k+1)`-simplices of $\Delta^k\times\Delta^1$ over
   $(p,t)\mapsto([g(p)],t)$. These lifts are chosen by induction on `k`,
   and inside a prism by dimension, with
   `CircleMFSet.exists_lift_simplex_smul_of_faces`: the representative of
   `[g]` at $t=0$, `simplicialLift` of $q\circ g$ at $t=1$, the lifts of
   the prisms of the faces of `g` on the sides, and on interior faces the
   lifts already chosen. Then $\partial P+P\partial$ is the difference of
   the two ends, with the signs of the singular prism operator. Step 4
   extends `G` on both ends at once, along the morphism from
   `simplicialPL` of $E\times\{0,1\}$ (disjoint, so injective), to
   `K : Q ⟶ Y` with map of spaces the projection $E\times[0,1]\to E$, and
   `P ≫ chainsPushforward K` is the homotopy. Blocked by steps 2, 3 and
   4.
8. **The quasi-isomorphism and the isomorphism**,
   `CircleMFSet/Chains/QuasiIso.lean` and `CircleMFSet/Chains/Homology.lean`.
   With `F := simplicialToSimplicialPL _ ≫ G`, the maps
   `chainsToSingular τ hτ` and $\Psi$ (the inverse of
   `CircleMFSet.simplicialChainsIso` followed by `chainsPushforward F`)
   are inverse homotopy equivalences: one composite by step 5, the other
   by steps 6 and 7. The `G` of step 6 has the identity as map of spaces,
   since `ι₀ ≫ h = 𝟙 Y`, and by step 4 every `F : simplicial _ ⟶ Y` with
   `Hom.spaceMap F = ContinuousMap.id` is of this form, with such a `G`.
   So for these `F`, `chainsPushforward F` is a quasi-isomorphism
   (`CircleMFSet.IsSaturated.quasiIso_chainsPushforward`, stated with the
   hypothesis `Hom.spaceMap F = ContinuousMap.id`), and since each
   `chainsToSingular τ hτ` is a homotopy inverse of each such $\Psi$, the
   map on homology depends neither on `τ` nor on `F`. The route needs no
   morphism out of `simplicial _` or `simplicialPL _` with another map of
   spaces. This step defines
   `CircleMFSet.IsSaturated.homologyIsoBorel`, the homology of
   `chainsToSingular` followed by `circleBorel.universalHomologyIso` of step
   1, and `CircleMFSet.IsSaturated.homologyIso`, its composite with the
   inverse of `circleChains.homologyIso`, with their naturality in `X`.
   Their docstrings call them the library's form of Pardon's Lemma 8.7.10
   and point to the `ERRATA.md` entries on the cells of MF-sets and on
   circle cells, since they cover none of Pardon's $S^1$-MF-sets
   literally. Blocked by steps 1, 5, 6 and 7.
9. **The transfer**, `CircleMFSet/Chains/HomologyTransfer.lean`. Let
   `w₀` be the generator of `PLCell.circle.orientation ⊤` fixed in step
   9b. On homology in degree `n`, `homologyIso` followed by
   `circleChains.transfer` (read on $H_{n+1}(X;R)$ through Mathlib's
   identification of the homology of a shifted complex, which has no sign,
   and `circleChains.chainsFunctorHomologyIso`) is $(-1)^n$ times
   `CircleMFSet.transfer X R w₀` followed by the map to $H_{n+1}(X;R)$
   given by an ordered triangulation `τ'` of `Y.toMFSet`
   (`MFSet.Triangulation.chainsToSimplicial` and
   `MFSet.simplicialChainsIso`). The factor $(-1)^n$ cannot be avoided:
   in Mathlib's cone, the component of a chain map into
   `(circleChains R).obj` of $(X,\emptyset)$ that lands in the chains of
   $E(X)$ anticommutes with the differentials, since the cone's
   differential is $(a,b)\mapsto(-da,\pi_*a+db)$, while
   `CircleMFSet.transfer` and the triangulation maps commute with them.
   `Y.toMFSet` has collared cells
   (`CircleMFSet.IsSaturated.hasCollaredCells_toMFSet`), so `τ'` exists,
   but it is not saturated: glue a solid torus to the total cell over a
   circle base along its boundary torus, so that the disc fills the fibre
   circle; it is collared, but no total cell over a base bounded by that
   circle extends the identification, since the fibre circle of a total
   cell never bounds in it. So `MFSet.IsSaturated.homologyIsoSingular`
   does not apply to it, and the triangulation map replaces it. On the
   image of the transfer the statement itself shows that this map does not
   depend on `τ'` on homology; this step does not need more.

   The proof builds a chain map into the cone, not on `Y` but on the
   simplicial circle MF-set `S := simplicial hE`, $E$ = `Y.space` and
   `hE := Y.hasPrincipalOrbitBundle`, whose bases are standard simplices.
   Its second component is then chosen by acyclicity of the simplices,
   and no cell of a disc bundle is needed. On a base cell that is not
   acyclic, such as the model circle, which a saturated `Y` contains, the
   homotopy of step 9d could not be built. The statement passes to `Y`
   along `chainsPushforward F` for `F : S ⟶ Y` with
   `Hom.spaceMap F = ContinuousMap.id`, which is a quasi-isomorphism by
   step 8. The steps, in building order:

   a. **Sections of families**, `MFSet/Chains/Family/Section.lean` and
      `CircleMFSet/Chains/Section.lean`. `MFSet.Family.Section F`, for a
      family `F` over an MF-set: an element `val i` of `F.obj i` for every
      index, with `F.res i t (val i) = val (Y.faceIdx i t)`, and `@[ext]`.
      For a circle MF-set `Y`, a section `e` of `Y.equivariantFamily F`
      gives the morphism of families `CircleMFSet.pairSection e` from
      `Y.equivariantFamily X` to `Y.equivariantFamily (X × F)` that pairs
      the first component of a generator with that of `e`; followed by
      `CircleMFSet.equivariantFamilyMap` of `Prod.fst` it is the identity.
      `CircleMFSet.exists_equivariantFamily_section`: if the bases of `Y`
      are collared and `F` is contractible, with a continuous action of
      `Circle`, a section exists. Choose it by induction on the
      dimension of the indices: on the boundary of a base cell the
      sections of the faces agree on the faces of faces (`cast_res_res`)
      and glue; the glued map extends over the cell through a collar,
      the contraction of `F` filling the collar. This step proves that
      extension itself; for the induction and the gluing the precedent is
      `MFSet.IsSaturated.exists_restrict_union_extension` and
      `MFSet.IsSaturated.exists_comp_eq_of_injective`. Here
      $F=ES^1$, the second factor of $E(X)$. No blockers.
   b. **The Thom cocycle on a fibre circle**,
      `Circle/Chains/FibreCycle/Basic.lean`. For a circle pair
      $P=(X,\emptyset)$, a point $v$ of $E(X)$ and `w`, let $a_v$ be the
      fundamental chain of `PLCell.circle` with orientation `w` pushed
      forward along $u\mapsto u\cdot v$, and $b$ the pushforward along
      the constant map at $\pi(v)$ of a chain of the point whose
      boundary is $\pi_*a_v$ read at the point, so that $(-a_v, b)$ is a
      cycle of the cone in cochain degree $-1$. Then
      `thomComparison` of this cycle is homologous to $\pm[\pi(v)]$, the
      sign being `+1` for exactly one of the two generators `w`; that
      generator is `w₀`. The proof works in the fibre over $\pi(v)$,
      where the relative cycle of $(L_X, L_X\setminus 0)$ made of the
      chain homotopy of `circleBorel.sphereBundleHomotopy` at $a_v$ and
      the zero section of $b$ has boundary $\pm a_v$ in the unit circle
      bundle, and `circleBorel.isThomClass_thomCocycle` with
      `circleBorel.lineBundleOrientation` gives its value. The step also
      proves whether `w₀` runs in the direction of the complex
      orientation of the fibre or against it; that depends on Mathlib's
      sign conventions for `Homotopy` and for
      `CochainComplex.HomComplex.Cochain.ofHomotopy` in
      `circleChains.thomComparisonApp`, which this design does not
      settle. No blockers.
   c. **The chain map into the cone**,
      `CircleMFSet/Chains/ToCircleChains/Basic.lean`. Fix a section `e` of
      `S.equivariantFamily` $ES^1$ (step 9a; the bases of `S` are standard
      simplices, which are collared) and an ordered triangulation `τ''`
      of `S.toMFSet` (`CircleMFSet.hasCollaredCells_toMFSet`). For a
      generator `g = (f, σ)` of degree `n`, with first component
      $x:\Delta^n\to X$, let $k_g:\Delta^n\to B(X)$ be
      $p\mapsto[x(p),e_f(p)]$. The component in the chains of $E(X)$ of
      `CircleMFSet.toCircleChains` is $(-1)^{n+1}$ times
      `chainsMap (pairSection e)`, then `CircleMFSet.transfer X R w₀`,
      then the triangulation map of `τ''` for the space
      $X\times ES^1=E(X)$. Its component in the chains of $B(X)$ is
      $(k_g)_*D_f$, for chains $D_f\in C_{n+2}(\Delta^n)$ chosen by
      induction on `n` so that the cone's equation holds:
      $\partial D_f$ is $\pm$ the projection to $\Delta^n$ of the
      `τ''`-fundamental chain of $\Delta^n\times S^1$ plus the faces
      $D_{f\circ d^i}$ with their face signs. The right side is a cycle
      by induction, and $\Delta^n$ is contractible
      (`TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace`),
      in degree $n+1\ge1$. The projection to $B(X)$ of the first
      component is $(k_g)_*$ of that projected chain, since
      $\pi(u\cdot x,u\cdot e)=[x,e]$, which is what makes $D$ work.
      The source is `(S.chains X R)` extended to `ℤ` as
      `circleChains.baseChains` places chains, degree `n` in cochain
      degree $-(n+1)$. `toCircleChains_comp_transfer`: followed by
      `(circleChains.transfer R).app`, it is $(-1)^n$ times
      `CircleMFSet.transfer X R w₀` followed by the triangulation map of
      `τ''` for `X`, on the nose: `circleChains.transfer` goes through
      `circleChains.triangleMor₃`, Mathlib's `mappingCone.triangle.mor₃`,
      which carries $-$`fst`; `Prod.fst` undoes `pairSection`; and the
      triangulation maps are natural in the space. In degree `0` the
      image of a generator is a cycle $(-a_v, D)$ as in step 9b. Blocked by 9a
      and 9b.
   d. **The comparison with the orbit space**,
      `CircleMFSet/Chains/ToCircleChains/Homotopy.lean`. Let $\Psi$ send a
      generator `g` to $(k_g)_*$ of the fundamental chain of $\Delta^n$
      (`chainsMap (pairSection e)` followed by `chainsToSingular` of step
      5 for the space $X\times ES^1$, then the projection
      $(X\times ES^1\times E)/S^1\to B(X)$). Then
      `CircleMFSet.toCircleChains` followed by `thomComparison` is
      homotopic to $\Psi$, placed as `circleChains.baseChains`. Both send
      `g` into $(k_g)_*$ of the chains of $\Delta^n$: the first by the
      naturality of the cap product
      (`TopPair.absolutePushforwardCapChainMap_naturality`) and of the
      chain homotopy of `circleBorel.sphereBundleHomotopy`
      (`TopCat.Homotopy.singularChainComplexFunctorObjMap_hom_comm`),
      along the map $\Delta^n\times\mathbb C\to L_X$,
      $(p,z)\mapsto[(x(p),e_f(p)),z]$, under which the face shifts of
      `S` become rotations of the fibre, which fix the zero section and
      commute with the radial homotopy. So the homotopy is chosen on
      generators by induction on `n`, in the chains of $\Delta^n$: their
      homology vanishes in degree $n\ge1$, and in degree `0` the
      difference vanishes by step 9b. The orbit space projections send
      $\Psi$ to `chainsToSingular` for `X` (by 9a) and to the map into
      $B(X)$, so with `circleBorel.universalHomologyIso` of step 1, through
      $W$ with its factors reordered, and with step 5, on homology
      `toCircleChains` is `homologyIso` composed with that of
      `chainsPushforward F`. Blocked by 9c and steps 1, 2 and 5.
   e. **Triangulation maps under pushforward, and the theorem**,
      `CircleMFSet/Chains/HomologyTransfer.lean`. For `F` as above and
      ordered triangulations `τ''` of `S.toMFSet` and `τ'` of
      `Y.toMFSet`, `chainsPushforward (Hom.toMFSet F)` followed by the
      triangulation map of `τ'` and the triangulation map of `τ''` agree
      on homology: on a generator both are chains of the total cell
      $\Delta^m\times S^1$ ($m\ge0$) pushed forward along its map, so a
      homotopy is chosen by induction in the chains of that cell. Their
      homology vanishes in degree $m+1\ge2$, and in degree `1` both are
      fundamental cycles of the same orientation of the circle, which
      `PLCell.orientationEquivSingularHomology` identifies. Then, with
      `CircleMFSet.transfer_comp_truncate_map_chainsPushforward`, 9c, 9d,
      and `chainsPushforward F` being a quasi-isomorphism (step 8), the
      statement above follows for `Y`. Its docstring credits Pardon's
      Lemma 8.7.10, says how it differs from it, and points to the
      `ERRATA.md` entry *Pardon's Lemma 8.7.10: the transfer through a
      triangulation of the total cells*. Blocked by 9c, 9d and step 8.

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
| local $S^1$-orientability (`JD0AN`) | `SymplecticGeometry.CircleEquivariantAtlas.IsLocallyCircleOrientable` | `Circle/VirtualOrientation.lean` |
| equivariant chains (`JD0AN`) | `SymplecticGeometry.circleChains` | `Circle/Chains/Basic.lean` |
| equivariant virtual cochains and the square with $s_*$ (`JD0AN`) | `SymplecticGeometry.CircleEquivariantAtlas.virtualComplex`, `.comparison_globalTrace` | `Circle/VirtualComplex/Basic.lean`, `Circle/VirtualComplex/Trace.lean` |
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
  `MulAction.IsAlmostFree Circle X` and `𝒮.IsLocallyCircleOrientable R`:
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
copy (arXiv:1309.2370v6, its TeX source). Pardon's Definition 8.2.1 does not
ask for invariant $U_{IJ}$; here it is a theorem, as it is in the plan's
account. Pardon's Theorem 8.5.3 is for finite atlases and Theorem 8.6.1 for
any atlas, as in the plan; the plan's part 2 is Pardon's
$\pi_*[X]^{\rm vir}=0$ in degree $d$, where the class lives. Pardon's chain
model (Dress's) is replaced by Decision 1. Decision 3 keeps his MF-sets and
$S^1$-MF-sets, takes as cells triangulated compact spaces whose strata
are pseudomanifolds, asks of the cells of saturated MF-sets only that the
boundaries of their closed strata be collared, which is how his proofs of
Lemmas 8.7.7 and 8.7.10 use the manifold condition, takes only trivial circle bundles as $S^1$-cells, and puts
no PL structure on the universal spaces; the plan allows another
strictly associative model in place of the adapted ones. The wider class
of cells makes saturation, and Lemmas 8.7.7 and 8.7.10 as the library
states them, not comparable with Pardon's, which `ERRATA.md` records
(*Cells of MF-sets are wider than Pardon's PL manifolds with cells*). The
trivial circle bundles make the saturation of $S^1$-MF-sets ask, over
each base, only for the trivial bundle, where Pardon's asks for every
bundle pulled back from $(BS^1)_\mathcal Y$, which `ERRATA.md` records
too (*Circle cells of $S^1$-MF-sets are trivial circle bundles*).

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
  `Geometry.SimplicialComplex`, `AddCircle` with `AddCircle.toCircle` and
  `AddCircle.homeomorphCircle`.

## Building issues

Each is a few hundred lines; each is blocked by the issues it names, and
by the building issues of the other parts named.

1. **Almost free actions and equivariant atlases.** `Circle/Basic.lean`
   without the orientation sheaf part. No blockers.
2. **Equivariant chains.** `Circle/Chains/Borel/Basic.lean` and
   `Circle/Chains/Basic.lean`: the universal space, the Borel constructions as principal bundles, the cone, transfer,
   injectivity; the product in `Circle/CrossProduct.lean`. No blockers.
3. **Equivariant chains compute equivariant homology.**
   The line bundle in `Circle/LineBundle/Basic.lean`; then `homologyIso`, in
   `Circle/Chains/Homology.lean`; in `Circle/Gysin.lean` and
   `Circle/LocalChains.lean` respectively, the Gysin sequence with its
   identification with the Euler class (which comes after `homologyIso`) and the trivial
   action, the homotopy K-sheaf input. Blocked by 2.
4. **Local $S^1$-orientability.** `Circle/Basic.lean`. Blocked by 1 and
   part 68's `Topology/ImplicitAtlas/VirtualOrientationSheaf.lean`.
5. **Orbits.** `Circle/Orbit.lean`. Blocked by 3 and part 67's duality.
6. **Equivariant virtual complexes.** `Circle/VirtualComplex/Basic.lean`.
   Blocked by 1 and 2.
7. **Purity and the calculation.** `Circle/Localization.lean`, part 1.
   Blocked by 3–6 and parts 67 and 68 (`VirtualCohomology.lean`).
8. **Vanishing of the class.** `Circle/Localization.lean`, parts 2 and 3.
   Blocked by 7 and part 68 (`VirtualClass/`).
9. **Triangulated spaces.** `Topology/PL/Triangulation/Basic.lean`. No
   blockers.
10. **Cells.** `AlgebraicTopology/ChainModel/Cell/Basic.lean`; then
    collared cells, `AlgebraicTopology/ChainModel/Cell/Collar.lean`, which
    the saturation of 11 and Lemma 8.7.7 need. Blocked by 9.
11. **MF-sets.** `AlgebraicTopology/ChainModel/MFSet/Basic.lean`. Blocked by 10.
12. **$S^1$-MF-sets.** `AlgebraicTopology/ChainModel/CircleMFSet.lean`.
    Blocked by 3 and 11.
13. **Chain models over a flow category diagram.**
    `AlgebraicTopology/FlowCategory/ChainModel.lean`. Blocked by 12 and
    part 70's `Basic.lean` and `ImplicitAtlas.lean`; part 70's
    `Augmented.lean` and `Resolution.lean` are blocked by it.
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
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear
  Topology*, Springer (1972), Chapters 1–2, for triangulations, their
  products and subdivisions, and for collars [RourkeSanderson1972].
