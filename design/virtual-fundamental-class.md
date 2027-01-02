# Virtual fundamental class

This is the detailed design of part 68 of `DESIGN.md`, *Virtual fundamental
class*. It covers six items that #17329 lists from the plan's page *Virtual
Techniques* (`VVR8A`):

| Item | Statement | Main declarations |
|---|---|---|
| `2JTFD` *Virtual orientation sheaf* | `TRYF2@1` | `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable`, `orientationSheaf`, `orientationRelBoundarySheaf`, `virtualOrientationSheaf`, `virtualOrientationRelBoundary`, `virtualOrientationSheafChartIso`, `existsUnique_virtualOrientationSheafIso` |
| `XZYGS` *Virtual cochain complexes* | `CF3FA@1` | Tau Ceti's `TauCeti.ImplicitAtlas.Core.virtualComplex`, `TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplex`, `TauCeti.ImplicitAtlas.Core.globalTrace`; the library's `virtualComplexEnlarge` |
| `C5TRZ` *Calculation of virtual cohomology* | `NHFBJ@1` | `isPure_virtualComplex`, `isPure_absoluteVirtualComplex`, `virtualComplexHomologyZeroIso`, `absoluteVirtualComplexHomologyZeroIso`, `virtualCohomologyIso`, `absoluteVirtualCohomologyIso`, `virtualCohomologyIso_comp_δ` |
| `2CW15` *Virtual fundamental class* | `K62P0@1` | `virtualClassOf`, `virtualClass`, `virtualClassPushforward` |
| `F4776` *Properties of the virtual fundamental class* | `R7AS3@1` | `virtualClass_restrict`, `TauCeti.ImplicitAtlas.Core.Shrinking`, `virtualClass_shrinking`, `virtualClass_restrictRegLocus`, `virtualClass_restrictThickening`, `virtualClass_union`, `virtualClass_boundaryAtlas`, `virtualClass_boundaryAtlas_comp_restrict`, `virtualClass_eq_fundamentalClass` |
| `Z9RRD` *The zero set of a section as a space with an implicit atlas* | `TDZSB@1` | `sectionZeroSetAtlas`, `sectionZeroSetAtlasOfBoundaryless`, `virtualOrientationSheafSectionZeroSetIso`, `virtualClass_sectionZeroSetAtlas` |

All six follow Pardon [Pardon2016]: Definitions 4.1.1–4.1.3 and A.6.2,
Definitions 4.2.1 and 4.2.4–4.2.7, Lemma 4.3.1, Proposition 4.3.3, Theorem
4.3.4 and Proposition 4.4.2, Definition 5.1.1, Lemmas 5.2.1–5.2.6, and
Definition 5.3.1 with Proposition 5.3.4. Each statement below was compared
with the released statement and with these results of Pardon, read in the
arXiv copy (arXiv:1309.2370).

Names without a namespace are in `SymplecticGeometry`; a declaration about a
Tau Ceti structure is in that structure's namespace, as `AGENTS.md` asks.
Paths of new files are under `SymplecticGeometry/`; Tau Ceti paths are
relative to `.lake/packages/TauCeti/TauCeti/`, at Tau Ceti `ee9a02b7a01f`.

## Setting and notation

The conventions are those of *Virtual techniques and Floer cohomology* in
`DESIGN.md`. In Lean:

- An atlas is `𝒜 : TauCeti.ImplicitAtlasWithBoundary Γ E ρ T act X bd d`,
  with index type `A`, `[DecidableEq A]`, finite groups `Γ α`, obstruction
  spaces `E α` with representations `ρ α`, thickenings `T I` with actions
  `act I`, base `X`, boundary `bd ⊆ X` and virtual dimension `d : ℤ`. An atlas
  without boundary enters through `TauCeti.ImplicitAtlas.toImplicitAtlasWithBoundary`.
- `k` is a commutative ring and `hΓ` Tau Ceti's hypothesis that the orders of
  the groups are units of `k`, in the form `TauCeti.ImplicitAtlas.Core.virtualComplex`
  takes it.
- A *finite subatlas* is a `B : Finset A` whose regular footprints cover `X`,
  the covering hypothesis of `TauCeti.ImplicitAtlas.restrict` for `↑B`; Tau
  Ceti's `exists_finset_iUnion_footprint_eq_univ` gives one when `X` is
  compact. The plan's finite atlas $A$ is such a `B`: Tau Ceti builds the
  virtual complexes of `B` inside the atlas indexed by `A`, with the same
  deformation spaces as those of the subatlas.
- Sheaves are `TopCat.Sheaf (ModuleCat k) (TopCat.of X)`. The Čech
  cohomology $\check H^n(X;\mathcal F)$ of a sheaf `𝓕` is Tau Ceti's,
  `(TauCeti.Topology.cechCohomology (TopCat.of X) (ModuleCat k) n).obj 𝓕.val`
  (`Topology/Sheaves/Cech/Colimit.lean`). Tau Ceti's
  `TopCat.Presheaf.compactCoverCechCohomologyIso` (Pardon, Lemma A.4.11),
  natural in the sheaf as `compactCoverCechCohomologyNatIso`, identifies it
  with the compact-cover Čech cohomology of the K-presheaf of germs
  `𝓕.val.toKPresheaf`, in which Tau Ceti states its purity results. The
  part gives neither a name of its own.
- The virtual dimension enters Čech degrees as `n : ℕ` with
  `hn : (n : ℤ) = d`. For negative `d` the Čech groups vanish and the class
  is zero; no declaration is needed for that case.

**Parities.** The plan treats orientation lines as $\mathbb Z/2$-graded, of
the parity of their dimension. Tau Ceti records no parities: its sign
lemmas take the dimensions as integers and give the Koszul signs
explicitly, such as the sign $(-1)^{n(q-d)}$ of
`virtualComplexReindexIso`. The library does the same, so every
isomorphism below that reorders tensor factors of orientation lines states
its sign.

## What Tau Ceti has, and what the part adds

Tau Ceti `ee9a02b7a01f` formalizes most of Pardon's Sections 3 and 4:

- implicit atlases with and without boundary, the boundary atlas
  (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`), subatlases
  (`Topology/ImplicitAtlas/Subatlas.lean`), the two shrinkings
  `restrictThickening` and `restrictRegLocus` (`Shrinking.lean`), sums of
  atlases over `A₁ ⊕ A₂` (`Sum.lean`) and products (`Prod.lean`);
- the regular footprints `TauCeti.ImplicitAtlas.Core.footprint`, with
  `isOpen_footprint`, `iUnion_footprint`,
  `footprint_inter_footprint_subset_footprint` and
  `footprint_inter_footprint_subset_footprint_union` (`Basic.lean`), and the
  local homeomorphism property of the footprint maps
  (`isLocalHomeomorphOn_footprintMap`, `LocalHomeomorph.lean`);
- local orientability of an atlas without boundary, with integral
  coefficients (`TauCeti.ImplicitAtlas.IsLocallyOrientable`,
  `LocallyOrientable/Basic.lean`), with its behaviour under subatlases,
  shrinkings, sums and products (`LocallyOrientable/`); the transport of
  local orientation lines between the lifts of a point of $V_I$,
  `TauCeti.ImplicitAtlas.orientationTransport` and `liftTransport`, with
  `IsLocallyOrientable.liftTransport_comp` and
  `isLocallyOrientable_iff_orientationTransport_eq_id`
  (`LocallyOrientable/Transport.lean`); and the sign of the normal
  directions of a coordinate change,
  `localHomologyMap_act_eq_sign_det_smul_of_kuranishiZeroSet`
  (`LocallyOrientable/CoordinateChange.lean`). Tau Ceti's docstrings say
  that the line of $\mathfrak o_X$ and the sheaf itself are not built;
- the deformation spaces `D_(I,J,B)` (`DeformationSpace/Basic.lean`), with
  the maps `deformationMap` for $I\subset I'\subset J'\subset J\subset
  B\subset B'$, which are Pardon's (4.2.1);
- the relative and absolute partial complexes
  (`PartialComplex/Basic.lean`, `PartialComplex/Absolute.lean`), their
  homotopy K-sheaf property, and the virtual cochain complexes
  `TauCeti.ImplicitAtlas.Core.virtualComplex` (relative to the boundary) and
  `TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplex`, flag totals of
  the interval diagrams with arrows weighted by $|\Gamma_{J\setminus
  J'}|^{-1}$, with `isHomotopyKSheaf_virtualComplex`,
  `isHomotopyKSheaf_absoluteVirtualComplex` and the restriction
  `virtualComplexToAbsolute`;
- the obstruction complex `TauCeti.ImplicitAtlas.obstructionComplex` with
  its generator `obstructionComplexGenerator` (Pardon's $[E_B]$) and
  `obstructionComplexHomologyZeroEquiv` (its cohomology in degree $0$ is
  `k`, the generator going to `1`);
- the global trace `TauCeti.ImplicitAtlas.Core.globalTrace` and its map in
  degree `d`, `globalTraceHomology`, with its compatibility with
  restrictions of atlases (`Trace/Restrict.lean`) and reindexing
  (`Trace/Reindex.lean`, `Trace/Codimension.lean`);
- the zero-set atlas of a $C^1$ map between vector spaces,
  `TauCeti.ImplicitAtlas.ThickeningData.zeroSetAtlas`, with its local models
  `exists_openPartialHomeomorph_zeroSet` (`ZeroSet.lean`, `ZeroSet/Smooth.lean`);
- the orientation K-sheaf of a manifold without boundary,
  `TauCeti.orientationKSheaf`, and the local homology K-presheaf
  `TauCeti.localHomologyKPresheaf`, a K-sheaf on a half-space manifold
  (`isKSheaf_localHomologyKPresheaf_halfSpace`) whose stalks vanish on the
  boundary (`AlgebraicTopology/Singular/LocalHomology/KSheaf.lean`);
- orientation lines of vector spaces, `Orientation.orientationModule` and
  `TauCeti.dualOrientationModule`; Čech cohomology of sheaves with its long
  exact sequence, disjoint unions and closed embeddings
  (`Topology/Sheaves/Cech/`), and of K-sheaves
  (`compactCoverCechCohomologyδ`); purity, with
  `TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`
  (Pardon, Proposition A.5.4);
- extension by zero along an open inclusion,
  `TopologicalSpace.Opens.extendByZero`, with the restriction
  `TopologicalSpace.Opens.sheafRestrict` and their adjunction
  (`Topology/Sheaves/ExtensionByZero.lean`), which the part uses for every
  $j_!$ and $j^*$ below;
- twisted Thom classes `TauCeti.twistedThomClass`
  (`Topology/VectorBundle/Thom/Sign/Class.lean`), the orientation local
  system of a bundle `TauCeti.VectorBundleOrientationCover.signLocalSystem`,
  and relative fundamental classes
  (`AlgebraicTopology/Singular/LocalHomology/RelativeFundamentalClass.lean`).

It has none of the following, which the part adds: the orientation sheaves
$\mathfrak o_M$ and $\mathfrak o_{M\,\mathrm{rel}\,\partial}$ of a manifold
with boundary as $j_*$ and $j_!$; local orientability of an atlas with
boundary; the virtual orientation sheaf; the purity of the virtual
complexes and the identification of their cohomology; virtual complexes
built from chains other than singular chains; the enlargement maps
(4.2.13)–(4.2.14); shrinkings other than Tau Ceti's two, as maps of
atlases; the virtual class as a map out of Čech cohomology, and
its properties; the atlas of a section of a bundle over a manifold with
boundary; and a comparison of singular with Čech cohomology. Searches of
Tau Ceti, Mathlib and the library for `virtualOrientation`,
`virtualClass`, `fundamentalCycle`, `singularCohomology` next to `Cech`,
`Shrinking` in `Topology/ImplicitAtlas/`, and for maps of the virtual complexes
from `B` to `B'` found only the declarations listed above.

## Decisions

**The virtual complexes are Tau Ceti's.** `CF3FA` asks for the deformation
spaces, the partial complexes, their homotopy colimits, the map $s_*$ and
the maps for larger atlases. Tau Ceti's objects agree with it, as follows.

- Its `deformationSpace I hJB` is the set of $(e,t,x)\in E_B\times\mathbb
  R^B\times X_J$ with $t\ge 0$, $t_\alpha=0$ off $I$, $s_\alpha(x)=t_\alpha
  e_\alpha$ on $J$ and the footprint of $x$ at $\{\alpha:t_\alpha>0\}$
  regular; regularity of $x$ in $X_J$ follows from the last condition by the
  first transversality axiom, as the plan's condition $x\in X_J^{\rm reg}$
  asks.
- Its partial complex is $C_{d+m_B-\bullet}(D,D\setminus Z_K;\mathfrak
  o_{E_B}^\vee)^{\Gamma_B}$, the plan's relative partial complex. Its
  absolute partial complex is the mapping cone of the chains on the
  physical boundary, with the two summands in the opposite order and the
  boundary complex `boundaryPartialComplex` in the degrees in which the
  plan writes $C^{\bullet-1}_{\rm vir}(K\cap\partial X;A)_{IJ}$, since the
  boundary atlas has dimension $d-1$; the two cones are isomorphic by the
  swap of summands, which this part does not need, since it uses Tau Ceti's
  cone throughout.
- Its homotopy colimit is the flag total of `TauCeti.IntervalDiagram`,
  Pardon's Definition A.7.2, with the arrows $|\Gamma_{J\setminus J'}|^{-1}$
  times the maps of (4.2.8), as in the plan.
- Its singular chains are simplicial, with the Eilenberg–Zilber product
  where products occur, as the plan asks.

**The map $s_*$ is Tau Ceti's weighted trace.** The plan, following Pardon's
(4.2.12), takes $s_*$ to be the unweighted pushforward along $(e,t,x)\mapsto
e$ on the flags of length zero and zero on the longer ones. With the
weighted arrows this is not a chain map once a group is nontrivial: on a
flag $I_0\subsetneq I_1$ of length one, $s_*\circ d$ is $(1-|\Gamma_{I_1
\setminus I_0}|^{-1})$ times the pushforward, and $d\circ s_*$ is zero. A
point with $\Gamma_\alpha=\mathbb Z/2$ acting trivially and $E_\alpha=0$
gives a nonzero pushforward. Tau Ceti's `globalTrace` weights the leg at the
interval $(I,J)$ by $|\Gamma_J|^{-1}$ instead, which makes the legs a cocone
(`partialVirtualComplexArrow_app_comp_partialVirtualTrace`). The two agree on
the interval $(\varnothing,\varnothing)$, and everywhere when all groups are
trivial. The library uses `globalTrace`; `ERRATA.md` records the error
under `XZYGS`. The enlargement maps below keep $J$, so they commute with the
weighted trace exactly as Pardon's commute with his.

**The enlargement maps are built for any chain functor with a product by
singular chains at one index.** *Flow category diagrams* (part 70) builds
its augmented complexes from Tau Ceti's construction with the chains of a
`FlowChainModel` of *Circle actions on implicit atlases* (part 71) in
place of singular chains, and composes them with the enlargement by the
cycles $[E_\alpha]$ (Pardon, §8.7.3). Those chains, for a finite index set
$S$, are generated by maps from a cell times one simplex for each index
of $S$; the product with a singular chain of a pair at a new index
$\alpha$ adds a simplex at $\alpha$. They are not functorial in a single
chain of $E_{B'\setminus B}$, only in one chain of each $E_\alpha$. So the
part states:

- `IndexedChains k A`: for each finite `S : Finset A`, a functor
  `chains S : ModuleCat k ⥤ TopPair ⥤ ChainComplex (ModuleCat k) ℕ`, of
  coefficients and pairs, as Tau Ceti's `singularChainComplexFunctor` is;
  for `α ∉ S`, a chain map `cross S α` from `chains S L P` tensored with
  the singular chains of a pair `Q` with coefficients `L'` to
  `chains (insert α S) (L ⊗ L') (P × Q)`, `P × Q` the product pair of
  Tau Ceti's `TopCat.shufflePair`, natural in `L`, `L'`, `P` and `Q`; and
  `cross_comm`: the products at two indices commute, up to the symmetry
  of the product of pairs and the sign of Tau Ceti's
  `TopCat.tensorBraiding_hom_comp_shufflePair`.
- `IndexedChains.singular k A`: singular chains at every `S`, with
  `TopCat.shufflePair` as the product. Its `cross_comm` needs the
  chain-level associativity of the shuffle map as an equation (#17530)
  and `TopCat.tensorBraiding_hom_comp_shufflePair`.
- The partial and virtual complexes of an `IndexedChains`, built as Tau
  Ceti builds its own, with `chains B` and the diagonal action in place of
  `TopPair.diagonalChainAction`, so that the virtual complexes of
  `IndexedChains.singular` are isomorphic to Tau Ceti's; and the
  enlargement at one index, `virtualComplexEnlargeAt`, with its
  compatibility with the global trace.

Part 71's chains of a triple are an instance, which part 70 builds. The
milestone's map for $B\subseteq B'$, `virtualComplexEnlarge`, keeps
Pardon's form with singular chains of $E_{B'\setminus B}$, and for
$B'=B\cup\{\alpha\}$ it is the map at one index of
`IndexedChains.singular`.

**Local orientability of an atlas with boundary is built from Tau Ceti's.**
Tau Ceti's `IsLocallyOrientable` is stated for an atlas without boundary, with
integral coefficients, through the local homology
$H_n(X_I,X_I\setminus\{x\};\mathbb Z)$. At a boundary point of $X_I^{\rm
reg}$ this group is zero, so the same condition on an atlas with boundary
says nothing there. The plan instead asks for the action on a germ of
$\mathfrak o_{X_I^{\rm reg}}=j_*\mathfrak o$ at $x$, a line. At a
boundary point that stalk maps isomorphically and equivariantly to the
stalk of $\mathfrak o_{\partial X_I^{\rm reg}}$ by the boundary map of the
pair (Pardon's (A.6.3)), and every element of the stabilizer keeps the
inward direction. So the library defines

```
TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable 𝒜 : Prop :=
  (Tau Ceti's condition on 𝒜.toCore, at the regular zeros off ∂X_I) ∧
  𝒜.boundaryAtlas.IsLocallyOrientable
```

and proves that it agrees with Tau Ceti's predicate on an atlas without
boundary and with the plan's condition over any nonzero `k` in which the
orders of the groups are units (see `LocallyOrientable/Boundary/Basic.lean`). This
is not a second definition of local orientability: it reduces to Tau
Ceti's, and it is the only form in which an atlas with boundary can state
it. Tau Ceti's condition takes the local homology in $X_I$ and the plan's
in $X_I^{\rm reg}$; they agree by excision, as Tau Ceti's docstring says.

**The orientation sheaves of a manifold build on Tau Ceti's.** For a
manifold with boundary `M` charted on a half-space,
`orientationRelBoundarySheaf` is the sheaf of Tau Ceti's K-sheaf
`localHomologyKPresheaf` with coefficients in `k`, and `orientationSheaf` is
the pushforward along the inclusion of the interior of Tau Ceti's
`orientationKSheaf` of the interior. The theorem
`orientationRelBoundarySheafIso` identifies the first with
$j_!\,\mathfrak o_{M\setminus\partial M}$, which Tau Ceti's docstring leaves
open. These files go under `AlgebraicTopology/Singular/LocalHomology/`, as
the review of #17332 asked.

**The virtual orientation sheaf is glued from the charts.** For each finite
$I$, let $V_I\subset X$ be Tau Ceti's regular footprint
`TauCeti.ImplicitAtlas.Core.footprint`, the image of the regular zeros
$Z_I=\{x\in X_I^{\rm reg}:s_I(x)=0\}$, open by `isOpen_footprint`, and let
$\mathcal L_I$ be the sheaf on $V_I$ of $\Gamma_I$-invariant sections of the
pushforward along $Z_I\to V_I$ of $\mathfrak o_{X_I^{\rm reg}}\otimes
\mathfrak o_{E_I}^\vee$. The footprint maps give isomorphisms $\mathcal
L_I\cong\mathcal L_J$ on $V_I\cap V_J$ for $I\subset J$ (the footprint maps are local
homeomorphisms on the regular zeros, Tau Ceti's
`isLocalHomeomorphOn_footprintMap`), and
`virtualOrientationSheaf` is the sheaf of compatible families: the limit,
over the pairs $I\subset J$ of finite sets and the opens of $V_I\cap V_J$,
of the pushforwards of the
$\mathcal L_I$, which Mathlib's limits of sheaves make a sheaf. Local
orientability and the invertibility of the orders make $\mathcal L_I$ a
line bundle on $V_I$ whose pullback to $Z_I$ is $\mathfrak o_{X_I^{\rm
reg}}\otimes\mathfrak o_{E_I}^\vee$; that is the chart isomorphism of
`TRYF2`. On stalks these are Tau Ceti's lift transports, which local
orientability makes independent of the group element, and the comparison
for $I\subset J$ is the footprint map on $Z_{IJ}$ with the normal sign of
`CoordinateChange.lean`; the library builds only the sheaves and their
gluing from them. These Tau Ceti results are stated for atlases without boundary;
for an atlas with boundary the file applies them off $\partial X_I$, where
the stalk of $j_*\mathfrak o$ is the local homology, and to
`𝒜.boundaryAtlas` at boundary points, through `orientationSheafStalkIso`,
as the definition of local orientability does. Defining $\mathfrak o_X$ as $H^0$ of a virtual complex would need a
finite subatlas and a compact $X$, which `TRYF2` does not assume.

**The two cohomologies.** `NHFBJ` identifies virtual cohomology with Čech
cohomology. The library states it, the class and its properties in Tau
Ceti's Čech cohomology of sheaves, `TauCeti.Topology.cechCohomology`, which
has the connecting maps (`cechCohomologyδ`), disjoint unions
(`Cech/DisjointUnion.lean`) and closed embeddings
(`cechCohomologyPushforwardIso`, `Cech/ClosedEmbedding.lean`) that `R7AS3`
and `K62P0` use. Purity computes the cohomology of a virtual complex as
compact-cover Čech cohomology (the one-column case of the library's
`homologyTotalComplexIsoCompactCoverCechHypercohomology'`, which is natural,
unlike Tau Ceti's `IsPure.homologyIsoCompactCoverCechCohomology`),
and Tau Ceti's `compactCoverCechCohomologyIso` carries that to the Čech
cohomology of the sheaf. The comparison is Tau Ceti's, not *Homotopy
K-sheaves*'.

**Singular cohomology enters only through a comparison.** The pushforward
of `K62P0` and the class $c\in H^d(B;\mathfrak o_B\otimes\mathfrak
o_E^\vee)$ of `TDZSB` are singular classes on a finite CW complex and on a
manifold. The part maps them to Čech cohomology by
`singularToCech`: for a paracompact Hausdorff, locally contractible space
`Y`, a compact `K ⊆ Y` and a local system `L` on `Y`, the natural map
$H^n(Y;L)\to\check H^n(K;L|_K)$, the inverse of the comparison
isomorphism $\check H^n(Y;L)\cong H^n(Y;L)$ followed by restriction. This is
`Topology/Sheaves/Cech/Singular/`, the largest new piece of the part;
its issue may split it.

**The pushforward is a functional on singular cohomology.** `K62P0`
identifies $H_d(Y;R)$ with $\operatorname{Hom}(H^d(Y;R),R)$ for a finite CW
complex and a field, and defines $f_*[X]^{\rm vir}$ on that side. The
library defines it there, as
`virtualClassPushforward : Module.Dual k (H^n(Y; k))`, which needs no
universal coefficient theorem.

**Disjoint unions with one index set.** `R7AS3` takes the union of two
atlases with the same index set, whose thickenings are $X_I\sqcup Y_I$.
Tau Ceti's `sum` indexes the union by $A_1\oplus A_2$ instead, a different
atlas. The library adds the union with one index set,
`TauCeti.ImplicitAtlasWithBoundary.union`, in
`Topology/ImplicitAtlas/Union.lean`, with its local orientability.

**Shrinkings are maps of atlases.** The shrinking property of `R7AS3`
(Pardon, Lemma 5.2.3) compares `𝒜` with any atlas `𝒜'` on the same `X`,
with the same index set, groups and obstruction spaces, whose $X'_I$,
$U'_{IJ}$ and $X'^{\rm reg}_I$ are open subsets of those of `𝒜`. Tau Ceti's
two shrinkings do not reach all of these, nor does their composite:
`restrictThickening` asks for $\psi_{IJ}^{-1}(O_I)=Z_{IJ}\cap O_J$, which on a
fixed base makes $U'_{IJ}=U_{IJ}\cap O_I$, while a shrinking may make
$U'_{IJ}$ smaller by removing zeros of $s_{J\setminus I}$ from $X_J$ whose
images stay in $X'_I$. So the library states the property for a map of
atlases, `TauCeti.ImplicitAtlas.Core.Shrinking 𝒜' 𝒜`, modelled on Tau
Ceti's `TauCeti.ImplicitAtlas.Core.Iso`: open embeddings
$\iota_I:X'_I\to X_I$, equivariant, compatible with the Kuranishi maps and
the footprint maps, with $X'^{\rm reg}_I\subseteq\iota_I^{-1}(X^{\rm
reg}_I)$, and over the identity of `X` at $I=\varnothing$. In Tau Ceti's
atlases $U'_{IJ}$ is the image of $\psi'_{IJ}$, so its being open in
$U_{IJ}$ follows from the embeddings, and the axioms of `𝒜'` are those of an
atlas, as Pardon assumes. The maps $\iota_J$ embed the deformation spaces of
`𝒜'` in those of `𝒜` over the same compact sets of `X`, which gives the map
of virtual complexes of Pardon's proof; Tau Ceti's maps for
`restrictThickening` and `restrictRegLocus`
(`partialVirtualComplexInclusion`, `virtualComplexInclusionTop`) are the
model for it.

**The atlas of a section has indices with $E_\alpha=\mathbb R^n$.** The
plan's index set ranges over all finite-dimensional vector spaces, which is
not a type. The library's index type `SectionThickeningIndex` has triples
$(V_\alpha,n_\alpha,\lambda_\alpha)$ with $E_\alpha$ =
`EuclideanSpace ℝ (Fin n_α)`; every finite-dimensional space is isomorphic
to one of these, so the atlas has a copy of every index of the plan's.
`ERRATA.md` records this under `Z9RRD`. Its submersion axiom is proved in
the interior by the proof of Tau Ceti's `exists_openPartialHomeomorph_zeroSet`, after
a chart of `B` and a trivialization of the bundle, and at the boundary from
a half-space form of the same lemma, which the part adds.

## Files

### `AlgebraicTopology/Singular/LocalHomology/OrientationSheaf/Basic.lean`

For a Hausdorff `M` charted on the half-space `{x | 0 ≤ f x}` of a real
normed space of dimension `n`, `f ≠ 0`, and coefficients `k`:

- `orientationRelBoundarySheaf k M hf : TopCat.Sheaf (ModuleCat k) (TopCat.of M)`,
  the sheaf of Tau Ceti's K-sheaf `localHomologyKPresheaf` in degree `n`
  (`isKSheaf_localHomologyKPresheaf_halfSpace`), with
  `orientationRelBoundarySheaf_def`;
- `orientationSheaf k M I`, for any model with corners `I` on a
  finite-dimensional real normed space, the
  pushforward along `I.interior M → M` of the
  sheaf of `TauCeti.orientationKSheaf` of the interior, with
  `orientationSheaf_def`; for a boundaryless `M`,
  `orientationSheafIsoOfBoundarylessManifold` with the sheaf of `orientationKSheaf` itself;
- `orientationRelBoundarySheafIso`, in
  `AlgebraicTopology/Singular/LocalHomology/OrientationSheaf/ExtensionByZero.lean`:
  $\mathfrak o_{M\,\mathrm{rel}\,\partial}
  \cong j_!\,j^*\mathfrak o_M$, $j$ the inclusion of the interior;
- `orientationSheaf_isLocallyConstant`, for any model with corners `I`, and
  the same for the interior: the sheaves are locally isomorphic to the
  constant sheaf `k`;
- `orientationSheaf_shortExact`, in
  `AlgebraicTopology/Singular/LocalHomology/Boundary/OrientationSheaf/Basic.lean`:
  the sequence
  $0\to\mathfrak o_{M\,\mathrm{rel}\,\partial}\to\mathfrak o_M\to
  i_*\mathfrak o_{\partial M}\to 0$ of Pardon's (A.6.3), the last map
  `orientationSheafBoundaryMap` (below), short exact;
- `orientationSheafStalkIso`, in
  `AlgebraicTopology/Singular/LocalHomology/Boundary/OrientationSheaf/Basic.lean`
  with `orientationSheafBoundaryIso`: at a boundary point the stalk of
  $\mathfrak o_M$ maps isomorphically to that of $\mathfrak o_{\partial M}$,
  naturally under homeomorphisms of `M`.

Sources: Pardon, Definition A.6.2. About 450 lines.

#### The boundary map `orientationSheafBoundaryMap`

The last map of `orientationSheaf_shortExact` is

```
orientationSheafBoundaryMap k M hf hn :
  orientationSheaf k M I ⟶
    (TopCat.Sheaf.pushforward _ i).obj
      (orientationSheaf k (I.boundary M) 𝓘(ℝ, LinearMap.ker f))
```

for `I = f.halfSpaceModelWithCorners hf`, `i : I.boundary M → M` the
inclusion and the boundary charted on `LinearMap.ker f`
(`ContinuousLinearMap.halfSpaceBoundaryChartedSpace`), in the generality
of the rest of the file: `M : Type w` Hausdorff, `E` of finite dimension
`n + 1` (`hn`; it is at least `1`, since `f ≠ 0`), so that the boundary has
dimension `n`; #18583 writes `n` for `finrank ℝ E`. This is the statement
of #18583; only its lemma on germs changes (below).

**Route: the relative cone of the boundary.** Pardon defines the map by
the connecting map of the pair $(M,\partial M)$, which on a compact
$K\subseteq M$ is
$H_{n+1}(M,(M\setminus K)\cup\partial M)\to H_n(\partial M,\partial
M\setminus K)$. The library does not use these groups: $(M\setminus
K)\cup\partial M$ is not open, so their K-sheaf axioms would need excision
across $\partial M$, that is a collar. It uses instead their chain-level
form, the mapping cone of $C_{n+1-\bullet}(\partial M,\partial M\setminus
K)\to C_{n+1-\bullet}(M,M\setminus K)$, which is the relative cone
K-presheaf of *Homotopy K-sheaves* for $N=\partial M$
(`relativeConeKPresheafOf`, `RelativeCone.lean`). It is a homotopy
K-sheaf with no collar (`isHomotopyKSheaf_relativeConeKPresheafOf_coeOrderHom`),
its $H^0$ is the K-sheaf `relativeConeHomologyZeroKSheaf` (the whole
boundary is tame, `isTameBoundarySubset_boundary`), and the projection of
the cone onto its shifted first term is a connecting morphism
$H^0\to H_n(\partial M,\partial M\setminus K)$ that is natural in $K$, so
it is a morphism of K-sheaves and gives a morphism of sheaves with no
choices. The map is this morphism after an isomorphism
$\mathfrak o_M\cong\mathcal G$, $\mathcal G$ the sheaf of the $H^0$, which
is the comparison of *Homotopy K-sheaves* at $N=\partial M$ (below).
Collars enter only in the lemma on germs, which is pointwise, so nothing
has to be glued and no independence of the collar is needed.

The two other routes of #18606 were set aside. Collars along compact sets
of $\partial M$ (Tau Ceti's `TauCeti.IsCollar.localHomologySuccIso`
extended from a point) would define the map through local collars and
then need the suspension to be independent of the collar in order to glue;
that is not proved anywhere, and it cannot be proved from Tau Ceti's
public API at Tau Ceti `ee9a02b7a01f`, the commit pinned when this was
written, which hides the construction of the
suspension (see the lemma on germs below). The triple
$(M,(M\setminus K)\cup\partial M,M\setminus K)$ itself is the route
above without the mapping cone, and needs the excision that the cone
avoids. *Homotopy K-sheaves*' boundary map of #18221 is the same
connecting morphism, at a point and for a tame $N$; the model-free part
below serves both.

**Models and universes.** `RelativeCone.lean` states the K-sheaf of the
$H^0$ for `M` charted on `EuclideanHalfSpace (n + 1)`, in any universe.
*Homotopy K-sheaves* compared its sheaf with the orientation sheaf only for
`M : Type` and the model `𝓡∂ (n + 1)`: `relativeConeHomologyZeroSheafRestrictIso`
over $M^\circ$ (`RelativeCone/Interior/Basic.lean`), the morphism over
$W=M^\circ\cup\operatorname{int}N$ of #18613 and the isomorphism
$\mathcal G|_W\cong\mathfrak o|_W$ of #18615. This comparison is built
once, in the generality of this file. #18613 and #18615 build it in their
setting; step 4 then generalises the three declarations to `M : Type w`
and a model `I` on `E : Type w` of dimension `n + 1` whose interior in
`M` is that of `𝓡∂ (n + 1)` for a charted space on
`EuclideanHalfSpace (n + 1)`, and step 5 applies them at $N=\partial M$,
where $W=M$. Nothing forces `Type` there: the K-presheaf comparison
`relativeConeHomologyZeroKPresheafPullbackIso` is already in universe
`w`, and `orientationSheaf` depends on the model only through
`I.interiorOpens M` and `E`. The statements for `𝓡∂ (n + 1)` and
`M : Type` become instances of the general ones, and no alias is kept.

**Files and steps**, in the order to build them, each a few hundred
lines; the issues may move a declaration to the file of its topic.

1. `AlgebraicTopology/Singular/LocalHomology/RelativeCone/Boundary/Basic.lean`,
   for any space `M`, any `N ⊆ M` and support map `Z` (no manifold):
   - `relativeConeHomologyZeroδ R N Z k`: for $p=k+1$, the morphism of
     K-presheaves from the $H^0$ of `relativeConeKPresheafOf R N Z (k + 1)` to
     $K\mapsto H_k(N,N\setminus Z K)$, the connecting morphism of the
     short exact sequence of the cone (Tau Ceti's
     `CategoryTheory.NatTrans.mappingConeInrShortComplex` and
     `shortExact_mappingConeInrShortComplex`), read in homology through
     `TauCeti.localChainKPresheafHomologyIsoOf` (Tau Ceti's
     `TauCeti.localChainKPresheafHomologyIso` for any `Z`), with the sign that makes
     the collar lemma below hold as stated, so that it agrees with the
     connecting morphisms of pairs and triples
     (`TopTriple.singularHomologyδ`) and with Pardon's;
   - its exactness with the inclusion into the cone, and
     `isIso_relativeConeHomologyZeroδ_app`: it is an isomorphism at `K`
     when $H_p(M,M\setminus ZK)$ and $H_{p-1}(M,M\setminus ZK)$ vanish,
     a monomorphism when the first does;
   - `relativeConeHomologyZeroδ_collarSegment`: for a collar `c` of a
     subset `D ⊆ N` of a space `M` (`IsCollar (Subtype.val : D → M) c`),
     `z ∈ D`, $p=c(z,1/2)$ and $\sigma$ =
     `TauCeti.IsCollar.collarSegment c z`, with $N\cap\sigma\subseteq\{z\}$: the
     restriction of the $H^0$ from $\sigma$ to $\{p\}$, read in
     $H_p(M,M\setminus p)$ (the cone at a compact set that misses $N$ is
     its second term, `CochainComplex.mappingCone.isIso_inr_of_isZero`),
     followed by the connecting morphism of
     `TauCeti.IsCollar.collarSegmentTriple`, is the value of
     `relativeConeHomologyZeroδ` at $\sigma$, read in
     $H_{p-1}(N,N\setminus z)$, followed by the inclusion
     $(N,N\setminus z)\to(M\setminus p,M\setminus\sigma)$. By naturality of
     the connecting morphism along the map of cones that $N\subseteq
     M\setminus p$ induces, the second cone being that of the triple.
   #18614 is the value at a point: if it lands first, this step states it
   as that value; otherwise #18614 takes its map from here.
2. `Geometry/Manifold/Instances/FunctionalHalfSpace.lean`: a charted space
   on `{x | 0 ≤ f x}`, with `finrank ℝ E = n + 1`, as a charted space on
   `EuclideanHalfSpace (n + 1)` (a `def`, used as a local instance, like
   `chartedSpaceHalfSpace`, from the homeomorphism of half-spaces that a
   linear isomorphism `E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))` carrying `f`
   to a positive multiple of the first coordinate induces), and the equalities of
   `(𝓡∂ (n + 1)).boundary M` and `(𝓡∂ (n + 1)).interiorOpens M` for it with
   `I.boundary M` and `I.interiorOpens M`.
3. `AlgebraicTopology/Singular/LocalHomology/RelativeCone/Boundary/Map.lean`:
   with $\mathcal G$ = `relativeConeHomologyZeroSheaf (ModuleCat.of k k)`
   for $N=\partial M$ under step 2 (no new definition):
   - `relativeConeHomologyZeroSheafBoundaryMap`: $\mathcal G\to
     i_*\mathfrak o_{\partial M}$, the sheaf of the K-sheaf morphism of
     step 1, followed by the identification of the K-presheaf
     $K\mapsto H_n(\partial M,\partial M\setminus K)$ with the pushforward
     along the closed, hence proper, inclusion `i` of the K-sheaf
     `TauCeti.orientationKSheaf` of $\partial M$, by
     `TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`, and by
     `orientationSheafIsoOfBoundarylessManifold` of the boundaryless $\partial M$;
   - at a boundary point its stalk map is an isomorphism (step 1 at
     $\{z\}$, with Tau Ceti's
     `isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero`),
     and at an interior point the target stalk vanishes.
4. The generalisation of the comparison, in the files and under the names
   that `relativeConeHomologyZeroSheafRestrictIso`, #18613 and #18615 give
   it: for `M : Type w` Hausdorff with
   `[ChartedSpace (EuclideanHalfSpace (n + 1)) M]`, a tame `N`, and a model
   `I : ModelWithCorners ℝ E H` with `[ChartedSpace H M]`,
   `finrank ℝ E = n + 1` and `I.interiorOpens M =
   (𝓡∂ (n + 1)).interiorOpens M`, the isomorphism of the restrictions to
   $M^\circ$ of $\mathcal G$ and of `orientationSheaf k M I`, the morphism
   $\mathcal G|_W\to\mathfrak o|_W$, and the isomorphism
   $\mathcal G|_W\cong\mathfrak o|_W$, with their lemmas. Their proofs do
   not change. The first two, over the open $M^\circ$ =
   `⟨I.interior M, _⟩` of `M`, take `N ⊆ I.boundary M` in place of the
   equality of interiors. Waits for #18613 and #18615.
5. `AlgebraicTopology/Singular/LocalHomology/Boundary/OrientationSheaf/Basic.lean`:
   `orientationSheafRelativeConeIso : orientationSheaf k M I ≅ 𝒢`, the
   inverse of the comparison map of step 4 at $N=\partial M$ under step 2,
   which is an isomorphism since $W$ is all of `M`. Its stalk maps are
   those of step 4: at interior points those of
   `relativeConeHomologyZeroSheafRestrictIso`, at boundary points those of
   #18615.
6. Same file: `orientationSheafBoundaryMap`, the isomorphism of step 5
   followed by the map of step 3, with `orientationSheafBoundaryMap_def`,
   and the lemma on germs `orientationSheafBoundaryMap_germ`: for `z ∈ ∂M`,
   a collar `c` of a neighbourhood `D` of `z` in `∂M` whose points of
   positive depth are interior, and a section `s` over an open `U ⊇ σ`, the
   germ at `z` of the image of `s`, in $H_n(\partial M,\partial M\setminus z)$,
   is the inverse of `localHomologyCollarSuspensionIso` applied to the
   value of `s` at $p$ in $H_{n+1}(M,M\setminus p)$ (its germ at $p$ through
   `orientationSheafStalkIsoOfMemInterior`), by step 1's collar lemma.

**The lemma on germs is stated through the collar suspension
`TauCeti.IsCollar.localHomologyCollarSuspensionIso` of `Boundary/Triple.lean`,
not through `TauCeti.IsCollar.localHomologySuccIso`**, which #18583 named. At Tau Ceti
`ee9a02b7a01f`, the commit pinned when this was written, Tau Ceti keeps the lemma that unfolds the suspension private
(`localHomologySuccIso_hom`), so outside its file the suspension is known
only on restrictions of classes of $H_{k+1}(X,\partial X)$ for a collar of
all of $\partial X$
(`TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ`). Near a
boundary point those groups vanish (a collared chart neighbourhood is a
product with its boundary), so this lemma says nothing there. The triple
of `Boundary/Triple.lean` is the one Tau Ceti builds the suspension from,
by naturality along the collar; once Tau Ceti exposes that unfolding, the
form of #18583 is a short corollary.

`orientationSheaf_shortExact` and `orientationSheafStalkIso` then follow
from the stalks of steps 3 and 5 and from
`isZero_stalk_orientationRelBoundarySheaf`.

### `Topology/ImplicitAtlas/LocallyOrientable/Boundary/Basic.lean`

- `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable 𝒜`, as in
  *Decisions*, with `isLocallyOrientable_iff`;
- `TauCeti.ImplicitAtlas.isLocallyOrientable_toImplicitAtlasWithBoundary_iff`:
  for an atlas without boundary it is Tau Ceti's predicate;
- `IsLocallyOrientable.boundaryAtlas`, and
  `isLocallyOrientable_of_forall_eq_one`, `isLocallyOrientable_of_subsingleton`
  (trivial stabilizers), the examples a predicate needs;
- `isLocallyOrientable_iff_stalk`: for `[Nontrivial k]` with `hΓ`, the atlas
  is locally orientable if and only if every stabilizer acts trivially on
  the stalk at the regular zero of `orientationSheaf k (X_I^reg)` tensored
  with the dual orientation line of $E_I$ over `k`. This is the plan's
  definition; the forward direction holds for every `k`.

Milestone line, on `IsLocallyOrientable` and `isLocallyOrientable_iff_stalk`:
*Virtual orientation sheaf* (`2JTFD`, `TRYF2@1`), the definition of local
orientability.

### `Topology/ImplicitAtlas/OrientationSheaf.lean`

For a locally orientable atlas with boundary `𝒜` on a Hausdorff `X`, with
`hΓ`:

- `chartOrientationSheaf 𝒜 k I`, the sheaf $\mathcal L_I$ on Tau Ceti's
  open set `𝒜.footprint I` (Step 1 of the plan's proof of `NHFBJ` is Tau
  Ceti's: `isOpen_footprint`, `iUnion_footprint`,
  `footprint_inter_footprint_subset_footprint` and
  `footprint_inter_footprint_subset_footprint_union`).

`chartOrientationSheafIso 𝒜 k h` for `h : I ⊆ J` on $V_I\cap V_J$ is in
`ImplicitAtlas/OverlapOrientation.lean`, for every atlas and every `k`.
That file imports this one, through `FootprintOverlap.lean`, so what
uses `chartOrientationSheafIso` is in a file downstream of it.

### `Topology/ImplicitAtlas/VirtualOrientationSheaf.lean`

For a locally orientable atlas with boundary `𝒜` on a Hausdorff `X`, with
`hΓ`:

- the cocycle identity `chartOrientationSheafRestrictIso_trans`;
- `virtualOrientationSheaf 𝒜 k`, the sheaf $\mathfrak o_X$ of compatible
  families, with `virtualOrientationSheaf_def`;
- `virtualOrientationSheafChartIso 𝒜 k I`, in the file
  `Topology/ImplicitAtlas/VirtualOrientationChart.lean` beside this one: the
  isomorphism of the pullback of $\mathfrak o_X$ along $Z_I\to X$ with
  $\mathfrak o_{X_I^{\rm reg}}\otimes\mathfrak o_{E_I}^\vee$ on $Z_I$;
  `virtualOrientationSheafChartIso_equivariant` (it commutes with the
  action of $\Gamma_I$) and `virtualOrientationSheafChartIso_footprint` (it
  is compatible with $\psi_{IJ}$);
- `existsUnique_virtualOrientationSheafIso`, also in
  `Topology/ImplicitAtlas/VirtualOrientationChart.lean`: a sheaf with such a compatible
  family of equivariant isomorphisms is isomorphic to $\mathfrak o_X$ by a
  unique isomorphism compatible with them;
- `IsLocallyOrientable.virtualOrientationSheaf_isLocallyConstant`:
  $\mathfrak o_X$ is locally
  isomorphic to the constant sheaf `k`, without `hΓ` or a Hausdorff `X`;
- `virtualOrientationRelBoundary 𝒜 k`, $j_!j^*\mathfrak o_X$ for the
  inclusion $j$ of $X\setminus\partial X$, with its definition lemma, and
  `virtualOrientationSheaf_shortExact`: the sequence $0\to\mathfrak
  o_{X\,\mathrm{rel}\,\partial}\to\mathfrak o_X\to i_*\mathfrak
  o_{\partial X}\to0$, with $\mathfrak o_{\partial X}$ the virtual
  orientation sheaf of `𝒜.boundaryAtlas` and the last map
  `virtualOrientationSheafBoundaryMap`, glued from signed boundary maps of
  the charts. These two are in
  `Topology/ImplicitAtlas/VirtualOrientationBoundary.lean`, beside this
  file, with the boundary maps of the charts in two files before it, as
  *The boundary map of the virtual orientation sheaf* below says;
- `virtualOrientationSheafRestrictIso`, in
  `Topology/ImplicitAtlas/VirtualOrientationSubatlas.lean`: a subatlas has the
  same virtual orientation sheaf, through the unique isomorphism (shrinkings
  are in `Shrinking.lean`);

Milestone line, on `virtualOrientationSheaf`,
`virtualOrientationSheafChartIso`, `existsUnique_virtualOrientationSheafIso`
and `virtualOrientationRelBoundary`: *Virtual orientation sheaf* (`2JTFD`,
`TRYF2@1`). About 900 lines; its issue may split the gluing (the first three
items) from the rest.

#### The boundary map of the virtual orientation sheaf

Notation, for a finite `I`: $e_I$ = `Module.finrank ℝ (∀ α : I, E α)`;
$\partial V_I$ = `𝒜.boundaryAtlas.footprint I`, which is $V_I\cap\partial X$
seen in `bd` (Tau Ceti's `footprint_boundaryAtlas`); $i_I\colon\partial
V_I\to V_I$ and $i\colon\partial X\to X$ the inclusions; $\iota_I\colon
V_I\to X$ and $\iota^\partial_I\colon\partial V_I\to\partial X$ those of the
footprints; $\mathcal L^\partial_I$ the chart sheaf
`chartOrientationSheaf` of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary`
at `I`. Let $\delta_I\colon\mathcal L_I\to(i_I)_*\mathcal L^\partial_I$ be
the *raw* chart map: `orientationSheafBoundaryMap` on $X_I^{\rm reg}$, with
the charts `regLocusChartedSpace I`, its target read in the regular locus
of the boundary atlas through `regLocusBoundaryInclusion` (an open
embedding onto it, `Boundary/RegLocusBoundary.lean`) and
`OrientationSheaf/Homeomorph.lean`; restricted to $Z_I$, whose points on
$\partial X_I^{\rm reg}$ form the regular zero set of the boundary atlas;
twisted by $k\otimes\mathfrak o_{E_I}^\vee$, with the identity on the
twist; and passed to $\Gamma_I$-invariants of the pushforward to $V_I$. For
$\dim X_I^{\rm reg}=0$ the model is not a half-space, $\partial X_I^{\rm
reg}$ is empty and $\delta_I=0$.

**The sign.** Let $I\subseteq J$ and $r=e_J-e_I=\dim E_{J\setminus I}$.
Near the slice over $X_I^{\rm reg}$, the comparison
`chartOrientationSheafRestrictIso` writes the orientation of $X_J^{\rm reg}$
as $a\times u$, with $a$ in the line of the normal factor $E_{J\setminus
I}$ (written first, `Orientation/Cross/Line.lean`) and $u$ in that of
$X_I^{\rm reg}$, cancels $a$ against $\mathfrak o_{E_{J\setminus I}}^\vee$,
and splits $\mathfrak o_{E_J}$ with a Koszul sign that depends on $e_I$
and $r$ only, so is the same for $\mathcal L$ and for $\mathcal
L^\partial$. The boundary of $X_J^{\rm reg}$ near the slice is
$E_{J\setminus I}$ times that of $X_I^{\rm reg}$, and the connecting map
satisfies $\delta(a\times u)=(-1)^r\,a\times\delta u$. So on
$U\subseteq V_I\cap V_J$ the raw maps satisfy
$\varphi^\partial_{IJ}\circ\delta_I=(-1)^{r}\,\delta_J\circ\varphi_{IJ}$, for
$\varphi_{IJ}$ the comparison of $\mathcal L_I$ with $\mathcal L_J$ and
$\varphi^\partial_{IJ}$ that of the boundary atlas, on the preimage of
$U$ in $\partial X$ (both pushed forward to $U$). The library puts the sign
on the chart maps:

$$\delta'_I=(-1)^{e_I}\,\delta_I,$$

`chartOrientationSheafBoundaryMap 𝒜 k I`. Then
$\varphi^\partial_{IJ}\circ\delta'_I=\delta'_J\circ\varphi_{IJ}$ with no
sign, and the maps glue.

**Why the sign is put there, and only there.**

- Gluing fixes it up to one constant. If maps $\varepsilon_I\delta_I$ with
  $\varepsilon_I=\pm1$ glue, then $\varepsilon_I=(-1)^{r}\varepsilon_J$
  wherever $V_I\cap V_J$ meets $\partial X$, so $(-1)^{e_I}\varepsilon_I$
  takes one value on every chain of such overlaps. The library takes it to
  be $1$ for every `I`, so that $\delta'_\varnothing=
  \delta_\varnothing$: for the atlas of a manifold with boundary (no
  obstruction spaces) the boundary map is `orientationSheafBoundaryMap`
  itself. The other choice that #21026 mentions, $(-1)^{\dim X_I^{\rm
  reg}}=(-1)^{d+e_I}$, differs from this one by $(-1)^d$ for every chart.
- The comparison isomorphisms are on `main`, with their cocycle identity,
  `virtualOrientationSheaf`, `virtualOrientationSheafChartIso` and the
  sheaf $\mathfrak o_{\partial X}$ of the boundary atlas built from them;
  a sign there would change all of these. The glued map has no index, so it
  cannot carry a sign that depends on `I`.
- The signs of the virtual complexes do not depend on the chart. Tau Ceti's
  cone and its reindexing in `Boundary/Shift.lean` give the sign
  $(-1)^{q+1}$ in cochain degree $q$ (`boundaryPartialVirtualComplexShiftIso`),
  and `virtualComplexReindexIso` the sign $(-1)^{n(q-d)}$; both depend on
  degrees only, so in $H^0$ they give one sign for all intervals and cannot
  stand in for $(-1)^{e_I}$. On a diagonal interval $(I,I)$ of a finite
  subatlas $B$, Pardon's Lemma 4.3.2 reads the absolute partial complex
  as the mapping cone of the map from the chains of the product of
  $E_{B\setminus I}$ with $\partial X_I^{\rm reg}$ to those of its product
  with $X_I^{\rm reg}$, with coefficients in
  $\mathfrak o_{E_B}^\vee$ and the factor $E_{B\setminus I}$ first, as in
  Tau Ceti's deformation space inside $E_B\times\mathbb R^B\times X_J$.
  There the connecting map of the cone on $H^0$ is, by the same formula,
  $(-1)^{\dim E_B-e_I}$ times $\delta_I$, that is $(-1)^{\dim E_B}$ times
  $\delta'_I$, a sign fixed by `B`. Tau Ceti's map from the cone to the
  boundary term, `absolutePartialVirtualComplexToBoundary`, is $-1$ times
  that connecting map on $H^0$ (step 5 of `PartialComplex/` below). So the
  boundary square of the $H^0$ isomorphisms
  (`absolutePartialVirtualComplexHomologyZeroIso_boundary`, in
  `PartialComplex/HomologyZero.lean`, #17426) and
  `absoluteVirtualCohomologyIso_naturality_boundary` (#17427), both stated
  with Tau Ceti's map, hold with `virtualOrientationSheafBoundaryMap` up to
  the sign $(-1)^{\dim E_B+1}$, the second in every degree; each states
  that sign.
  It does not depend on the interval: #17426 builds those isomorphisms on
  the slices $t|_I=1$ of the deformation spaces, so the directions of
  $t\in\mathbb R^I$ bring in no sign, and they commute with the weighted
  arrows (with the factor $|\Gamma_{J\setminus J'}|^{-1}$, which stays as
  it is), while the glued map is a single map.

Pardon leaves this sign implicit: the boundary map is odd in his graded
convention. `ERRATA.md` records how to translate (*Signs of the boundary
maps of the virtual orientation sheaf on the charts*).

**Files**, in the order to build them:

1. `Topology/ImplicitAtlas/Boundary/Chart/OrientationSheaf.lean` (#26867):
   `footprintBoundaryInclusion I :
   C(𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.footprint I,
   𝒜.footprint I)`, the inclusion $i_I$;
   `chartOrientationSheafBoundaryMap 𝒜 k I : 𝒜.chartOrientationSheaf k I ⟶
   (Sheaf.pushforward _ (ofHom (𝒜.footprintBoundaryInclusion I))).obj
   (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.chartOrientationSheaf k I)`,
   the map $\delta'_I$ above, with `chartOrientationSheafBoundaryMap_def`
   and its value on germs at points of $Z_I\cap\partial X_I$, through
   `orientationSheafBoundaryMap_germ`; the $\Gamma_I$-equivariance of the
   map on $X_I^{\rm reg}$, from the naturality of
   `orientationSheafBoundaryMap` under homeomorphisms and
   `regLocusBoundaryInclusion_act`; and
   `chartOrientationSheaf_shortExact`: $0\to(j_I)_!j_I^*\mathcal
   L_I\to\mathcal L_I\to(i_I)_*\mathcal L^\partial_I\to0$ is short exact on
   $V_I$, checked on stalks as `orientationSheaf_shortExact` is; it needs
   no `hΓ`.
2. `Topology/ImplicitAtlas/Boundary/Chart/OrientationRestrict.lean`
   (#26868): `chartOrientationSheafBoundaryMap_restrictIso`, for `h : I ⊆ J`
   and `U ⊆ V_I ∩ V_J`, the equation
   $\varphi^\partial_{IJ}\circ\delta'_I=\delta'_J\circ\varphi_{IJ}$ on `U`,
   with `chartOrientationSheafRestrictIso` of `𝒜` and, on the preimage of
   `U` in `bd`, of the boundary atlas, transported by the pushforward along
   $i$. It is checked on germs at points of $Z^\partial_J$, as
   `chartOrientationSheafRestrictIso_trans` is. Its step on the slice is
   the formula $\delta(a\times u)=(-1)^r\,a\times\delta u$ for
   `IsNormalCoordinate.sliceOrientationSheafIso`, which is stated for any
   manifold with boundary beside that isomorphism
   (`OrientationSheaf/Slice/`), and is where the sign $(-1)^r$ is proved.
3. `Topology/ImplicitAtlas/VirtualOrientationBoundary.lean` (#26866,
   #26869): `virtualOrientationRelBoundary` as above;
   `virtualOrientationSheafBoundaryMap 𝒜 k : virtualOrientationSheaf 𝒜 k ⟶
   (Sheaf.pushforward _ (ofHom ⟨Subtype.val, _⟩)).obj
   (virtualOrientationSheaf 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary k)`,
   for `𝒜.boundaryAtlas` locally orientable by
   `IsLocallyOrientable.boundaryAtlas`. Pushforward along $i$ is a right
   adjoint (Mathlib's `TopCat.Sheaf.pullbackPushforwardAdjunction`), so it
   carries the limit defining $\mathfrak o_{\partial X}$ to a limit, and
   the map is the lift into it of the family
   $(\iota_I)_*\delta'_I\circ$`virtualOrientationSheafπ 𝒜 k I`, read in
   $i_*(\iota^\partial_I)_*\mathcal L^\partial_I$ by
   $\iota_I\circ i_I=i\circ\iota^\partial_I$; the family is compatible by
   step 2. With it, `virtualOrientationSheafBoundaryMap_π`: followed by
   $i_*$ of the projection at `I` of $\mathfrak o_{\partial X}$, it is the
   projection at `I` followed by $\delta'_I$; and
   `virtualOrientationSheaf_shortExact`, checked on stalks as
   `chartOrientationSheaf_shortExact` is: at a point of $\partial X$ in
   $V_I$ the boundary map is an isomorphism on stalks by
   `virtualOrientationSheafBoundaryMap_π`, since the projections at `I`
   and $\delta'_I$ are.

### `Topology/ImplicitAtlas/PartialComplex/Purity.lean`

Step 2 of the plan's proof of `NHFBJ`, Pardon's Lemma 4.3.1, with the
local description of his Lemma 4.3.2 and the boundary square that his
proof of Proposition 4.4.2 checks on stalks. Throughout, `𝒜` is an atlas
with boundary on a Hausdorff `X`, `k` a commutative ring, `B` a finite
subatlas and $I\subseteq J\subseteq B$ (`hIJ : I ⊆ J`, `hJB : J ⊆ B`);
$m_B=\dim E_B$ and $e_I=\dim E_I$. Write $Y_{IJ}$ for `𝒜.regLocusSlice hIJ`,
the points of $X_J^{\rm reg}$ in the zero set of $s_{J\setminus I}$ whose
footprint $\psi_{IJ}$ is regular. Through $\psi_{IJ}$, a local
homeomorphism onto an open set of $X_I^{\rm reg}$
(`isLocalHomeomorph_regLocusSliceFootprint`), it is a manifold of
dimension $d+e_I$ with boundary $Y_{IJ}\cap\partial X_J$. For $K\subseteq X$
let $L_K\subseteq Y_{IJ}$ be its points in the zero set of $s_I$ that lie
over `K`. Since footprints are unions of orbits, these are the points of
$Z_J$ over $K\cap V_I\cap V_J$. Let $W_{IJ}$ be the open set $V_I\cap V_J$,
as the `Opens X` given by `𝒜.footprint I ∩ 𝒜.footprint J` and
`isOpen_footprint`. It is not $V_J$: Tau Ceti's
`footprint_inter_footprint_subset_footprint` gives only
$V_I\cap V_K\subseteq V_J$ for $I\subseteq J\subseteq K$, and its
docstring gives an atlas with $V_\varnothing=\varnothing\ne V_{\{\alpha\}}$.
Write $\mathcal H^0(F)$ for the K-presheaf `F ⋙ homologyFunctor _ _ 0`.

**Route.** Pardon computes $R_{IJ}(K)$ for every compact `K` by
Poincaré–Lefschetz duality on the manifold with corners $D_{(I,J,B)}$, then
removes the factor $\mathbb R_{>0}^I$ by the Künneth formula, then takes the
quotient by $\Gamma_J$. The library reads $R_{IJ}$ on the slice
$t|_I=1$ instead. On the open set $D^+$ of $D_{(I,J,B)}$ where $t_\alpha>0$
for every $\alpha\in I$, the equations solve for $e_\alpha=t_\alpha^{-1}
s_\alpha(x)$, $\alpha\in I$. So $D^+\cong\mathbb R_{>0}^I\times E_{B\setminus
I}\times Y_{IJ}$, and the support $Z_K$ meets $D^+$ in $\mathbb R_{>0}^I\times
\{0\}\times L_K$. The rest of $Z_K$ lies in the faces where some $t_\alpha$,
$\alpha\in I$, vanishes, and local homology of $D_{(I,J,B)}$ vanishes along
closed subsets of those faces. So the chains of
$(E_{B\setminus I}\times Y_{IJ},E_{B\setminus I}\times Y_{IJ}\setminus
\{0\}\times L_K)$ compute $R_{IJ}(K)$. These are local homology of a manifold
along $\{0\}\times L_K$, which is empty unless $K$ meets $W_{IJ}$ and is
finite at a point, and from them follow purity and the $H^0$ isomorphisms.
For $I=J$ this is Pardon's Lemma 4.3.2, with the support written as
`ERRATA.md` says (*Support of Pardon's local description of the
diagonal partial complexes*), and the library proves it for every
interval. The route needs neither duality on a manifold with corners nor
Čech cohomology with compact supports of $\mathbb R_{>0}^I$. It replaces
those steps of Pardon's because it is easier in Lean, not because one of
them fails.

**Steps**, in the order to build them, each a file under
`Topology/ImplicitAtlas/`:

1. `DeformationSpace/Slice/Basic.lean` (about 250 lines), for `hIJ` and `hJB`.
   - `deformationSpacePos 𝒜 hIJ hJB`, the open set $D^+$, and
     `deformationSpacePosHomeomorph 𝒜 hIJ hJB : 𝒜.deformationSpacePos hIJ hJB
     ≃ₜ (I → Set.Ioi (0 : ℝ)) × ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ`,
     $(e,t,x)\mapsto(t|_I,e|_{B\setminus I},x)$, with its inverse and its
     $\Gamma_B$-equivariance (`deformationSpacePosHomeomorph_smul`: $\Gamma_B$
     acts by $\rho$ on $E_{B\setminus I}$, through $\Gamma_B\to\Gamma_J$ on
     $Y_{IJ}$, and trivially on `t`).
   - `deformationSlice 𝒜 hIJ hJB : C(((α : ↥(B \ I)) → E α) ×
     𝒜.regLocusSlice hIJ, 𝒜.deformationSpace I hJB)`,
     $(e',x)\mapsto(e'+s_I(x),1_I,x)$, the inverse of the homeomorphism at
     $t=1_I$; it is equivariant, and
     `preimage_deformationSlice_deformationSupport` says that the preimage of
     $Z_K$ is $\{0\}\times L_K$.
   - The same for `𝒜.boundaryAtlas`, whose slice is $E_{B\setminus I}$ times
     the boundary of $Y_{IJ}$, compatibly with Tau Ceti's
     `deformationBoundary` through `deformationBoundaryHomeomorph`
     (Tau Ceti's `Boundary/Shift.lean`).
2. `DeformationSpace/Face.lean` (about 250 lines): local homology along
   the faces.
   - `isZero_localHomology_deformationSpace_singleton_of_param_eq_zero`: at a point
     of $D_{(I,J,B)}$ on one of these faces, local
     homology vanishes in every degree. In the corner chart of Tau Ceti's
     `Core.exists_homeomorph_deformationSpace_of_openPartialHomeomorph` the
     point has a zero corner coordinate, and the complement of a point
     with a zero corner coordinate in the quadrant is contractible (Tau
     Ceti's `contractibleSpace_quadrant_diff`). Near $\partial X_J$ the
     half-space coordinate is one more corner coordinate, as in
     `isZero_localHomology_of_homeomorph_prod_nnreal_quadrant`. Excision
     moves the result from the chart to $D_{(I,J,B)}$ (Tau Ceti's
     `isIso_localHomologyMap`).
   - `isZero_localHomology_deformationSpace_of_subset_face`: the same along
     every closed set $W$ in the union of these faces, compact or not. The
     local chains along $W$ form a pure homotopy K-sheaf on the one-point
     compactification $W^+$ (Tau Ceti's
     `isPure_localChainKPresheaf_onePointPreimage_of_isZero`, with the first
     point and `isZero_localHomology_of_isCompact_deformationSpace`). Its
     stalks are acyclic, so it is acyclic on $W^+$
     (`IsHomotopyKSheaf.acyclic_of_forall_acyclic_singleton`).
   - `isIso_localHomologyMap_deformationSpacePos`: for every closed
     $T\subseteq D_{(I,J,B)}$, such as $Z_K$ for a closed $K\subseteq X$,
     the inclusion $(D^+,D^+\setminus T)\to(D_{(I,J,B)},D_{(I,J,B)}\setminus
     T)$ is an isomorphism on singular homology with coefficients in any
     module. Below, $T=Z_K$.
     The third term of the triple $(D,D^+\cup(D\setminus Z_K),D\setminus
     Z_K)$ is the local homology along $W=Z_K\setminus D^+$, which vanishes
     by the second point. Its second term is that of $(D^+,D^+\setminus Z_K)$
     by excision of the closed set $D\setminus D^+$.
3. `PartialComplex/Local.lean` (about 300 lines): the local description.
   - `partialVirtualSliceComplex 𝒜 k hIJ hJB` and
     `absolutePartialVirtualSliceComplex`: the K-presheaves on `X` of
     $\Gamma_B$-invariant chains of $(E_{B\setminus I}\times Y_{IJ},
     E_{B\setminus I}\times Y_{IJ}\setminus\{0\}\times L_K)$, with Tau
     Ceti's coefficients $k\otimes\mathfrak o_{E_B}^\vee$ and in the degrees
     of `partialVirtualComplex`. The absolute form is the mapping cone
     (`NatTrans.mappingConeFunctor`, the convention of Tau Ceti's
     `absolutePartialVirtualComplex`) of the invariant chains of the
     boundary slice $N=E_{B\setminus I}\times\partial Y_{IJ}$ into those of
     $M=E_{B\setminus I}\times Y_{IJ}$. Before invariants it is the
     library's `relativeConeKPresheafOf` for `N`, `M`, the support map
     $K\mapsto\{0\}\times L_K$ and the top degree, with coefficients
     $k\otimes\mathfrak o_{E_B}^\vee$, and Tau Ceti's
     `supportPairInvariantChainsRetract` (with `hΓ`) makes each value of
     the invariant cone a retract of it. Steps 4 and 5 use the library's
     results on that cone; no second theory of the cone is built.
   - `partialVirtualSliceComplexHom` and its absolute form: the maps to
     `partialVirtualComplex` and `absolutePartialVirtualComplex` induced by
     `deformationSlice`.
   - `quasiIso_partialVirtualSliceComplexHom_app` and its absolute form:
     these maps are quasi-isomorphisms at every compact set. The slice
     $t=1_I$ is a homotopy equivalence of pairs onto $(D^+,D^+\setminus
     Z_K)$, since $\mathbb R_{>0}^I$ is contractible and the support is a
     product with it. The inclusion of $D^+$ is step 2, and the cones
     follow by the five lemma. On invariant chains, Tau Ceti's
     `supportPairInvariantChainsRetract` applies, with the orders of the
     groups units in `k` (`hΓ`).
4. `PartialComplex/Purity.lean` (about 200 lines), for `[T2Space X]` and
   `[LocallyCompactSpace X]`.
   - `exactAt_partialVirtualSliceComplex_obj_singleton` and its absolute
     form: at `{p}` the support is the finite set $\{0\}\times L_{\{p\}}$,
     which is empty off $W_{IJ}$. Chains along a finite set are exact
     where they are at each of its points, and the local homology of
     $E_{B\setminus I}\times Y_{IJ}$ and of its boundary slice at a point
     vanishes outside degree $d+m_B$, resp. $d+m_B-1$
     (`DeformationSpace/Slice/LocalHomology.lean`). So the relative chains
     and the relative cone on the slice at `{p}` are exact outside cochain
     degree $0$, and so are their retracts, the slice complexes.
   - `isPure_partialVirtualComplex 𝒜 k hΓ hIJ hJB` and
     `isPure_absolutePartialVirtualComplex`: Tau Ceti's
     `isHomotopyKSheaf_partialVirtualComplex`,
     `isHomotopyKSheaf_absolutePartialVirtualComplex`,
     `locallyBoundedBelow_partialVirtualComplex` and
     `locallyBoundedBelow_absolutePartialVirtualComplex`, and the stalk
     condition, by the first point through
     `quasiIso_partialVirtualSliceComplexHom_app`.
     Local orientability is not used.
5. `PartialComplex/HomologyZero.lean` (its issue may split the boundary
   square off). For `𝒜` with `hΓ` on a Hausdorff, locally compact `X`:
   - `partialVirtualComplexHomologyZeroIso 𝒜 k hΓ hIJ hJB :
     𝒜.partialVirtualComplex k d I hJB ⋙ homologyFunctor _ _ 0 ≅
     ((Sheaf.extendByZeroRestrictFunctor
       (virtualOrientationRelBoundary 𝒜 k)).obj W).presheaf.toKPresheaf`,
     for `W = 𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J`, the open set
     $W_{IJ}$; local orientability is not used.
     `absolutePartialVirtualComplexHomologyZeroIso`, again without it, is
     the same with `absolutePartialVirtualComplex` and
     `virtualOrientationSheaf 𝒜 k`. These are isomorphisms of K-presheaves
     on `X` from $\mathcal H^0$ to the germs of $j_!j^*\mathfrak
     o_{X\,\mathrm{rel}\,\partial}$ and $j_!j^*\mathfrak o_X$, for $j$ the
     inclusion of $V_I\cap V_J$. Let $a=d+e_I$ and $n=d+m_B$. If $a<0$,
     $Y_{IJ}$ is empty (`isEmpty_regLocusSlice_of_neg`), hence so is
     $W_{IJ}$, the image of the zeros above it, and both sides vanish.
     This case is taken apart because the slice isomorphisms below take
     $a$ and $n$ as natural numbers. If $a\ge0$, the isomorphisms are built
     on the slice complexes, as the composite of:
     - in the relative case, `partialVirtualSliceComplexHomologyZeroIso`
       (`PartialComplex/SliceHomologyZero.lean`), which identifies
       $\mathcal H^0$ of `partialVirtualSliceComplex` with the K-presheaf
       $K\mapsto(H_a(Y_{IJ},Y_{IJ}\setminus L_K;k)\otimes\mathfrak
       o_{E_I}^\vee)^{\Gamma_J}$ (`regLocusSliceTwistedLocalHomology`). It
       passes from invariant chains to invariant homology, applies the
       slice isomorphism `deformationSliceLocalHomologyIso`
       (`PartialComplex/SliceTwist.lean`) as an isomorphism of
       representations of $\Gamma_B$, and compares the invariants of
       $\Gamma_B$ with those of $\Gamma_J$. The slice isomorphism,
       $H_n(F\times Y_{IJ},F\times Y_{IJ}\setminus\{0\}\times L_K;
       \mathfrak o_{E_B}^\vee)\cong H_a(Y_{IJ},Y_{IJ}\setminus
       L_K;k)\otimes\mathfrak o_{E_I}^\vee$ for $F=E_{B\setminus I}$
       written first, is the cross product with the orientation line of
       $F$ along the closed sets $L_K$ (`orientationLineCrossTensorIso`),
       which neither looks at the boundary of $Y_{IJ}$ nor needs $L_K$ to
       be compact, composed with the splitting $k\otimes\mathfrak
       o(E_B)\cong(k\otimes\mathfrak o(E_{B\setminus
       I}))\otimes(k\otimes\mathfrak o(E_I))$ of
       `Representation.orientationSplittingKoszul`. That splitting is the
       orientation of $E_B\cong E_{B\setminus I}\times E_I$, with no
       further sign, since exchanging the factors gives the Koszul sign
       (`baseChangeOrientationModuleCrossEquiv_symm_comm`); it cancels
       $\mathfrak o_{E_{B\setminus I}}$ and leaves $\mathfrak
       o_{E_I}^\vee$;
     - in the absolute case, `absolutePartialVirtualSliceComplexHomologyZeroIso`
       (`PartialComplex/AbsoluteSliceConeHomologyZero.lean`), which
       identifies $\mathcal H^0$ of `absolutePartialVirtualSliceComplex`
       with the K-presheaf $K\mapsto(H^0(\mathrm{cone}(\partial Y_{IJ}\subseteq
       Y_{IJ})\text{ along }L_K;k)\otimes\mathfrak o_{E_I}^\vee)^{\Gamma_J}$
       (`regLocusSliceTwistedRelativeConeHomology`, taken in degree $a$).
       It is built as the relative one: from invariant chains to invariant
       cohomology of the cones, then the slice isomorphism on relative
       cones as representations of $\Gamma_B$,
       `deformationSliceRelativeConeHomologyActionIso`
       (`PartialComplex/ConeSliceTwist.lean`), then the comparison of the
       invariants of $\Gamma_B$ and $\Gamma_J$. The slice isomorphism
       `deformationSliceRelativeConeHomologyIso` is the cross product with
       the orientation line of $F$ on relative cones along the closed sets
       $L_K$ (`relativeConeOrientationLineCrossTensorIso`), composed with
       the same Koszul-signed splitting. Like the relative case, it uses
       only that each $L_K$ is closed, so $a=0$ needs no case of its own;
     - the local homology of $Y_{IJ}$ along $L_K$ in degree $a$, read only
       at the compacts $K\subseteq W_{IJ}$, since the gluing below compares
       the two sides on $W_{IJ}$. For such `K`, $L_K$ is the image, under
       the inclusion `regZeroSetOverlapSliceMap` in $Y_{IJ}$, of the
       preimage of `K` under the footprint map `regZeroSetOverlapFootprint`
       from the zeros $L$ of $Z_J$ above $W_{IJ}$. That map is closed
       (`isClosedMap_regZeroSetOverlapFootprint`) and has finite fibres,
       the orbits of $\Gamma_J$, so it is proper and $L_K$ is compact. For
       a compact `K` that leaves $W_{IJ}$, $L_K$ is closed but in general
       not compact, and $H_a(Y_{IJ},Y_{IJ}\setminus L_K;k)$ is then the
       compactly supported sections over $L_K$ rather than all of them; the
       route never reads it there. In the relative case, for $a>0$, the local
       homology at a compact $L_K$ is `orientationRelBoundaryKSheaf` of
       $Y_{IJ}$, whose sheaf `orientationRelBoundarySheafIso` identifies
       with $j_!j^*\mathfrak o_{Y_{IJ}}$ for the interior of $Y_{IJ}$; Tau
       Ceti's `localChainKPresheafHomologyIso` gives only this relative
       form. For $a=0$, $Y_{IJ}$ has no boundary and it is Tau Ceti's
       `orientationKSheaf`. In the absolute case it is $\mathcal H^0$ of
       the cone `relativeConeKPresheafOf` along $\partial Y_{IJ}$, whose
       sheaf `orientationSheafRelativeConeIso` identifies with $\mathfrak
       o_{Y_{IJ}}$ (`relativeConeHomologyZeroSheafIso` for its form as an
       extension by zero);
     - the passage from these sections over $L_K$, twisted by $\mathfrak
       o_{E_I}^\vee$ and invariant under $\Gamma_J$, to the sections over
       `K` of the restriction to $W_{IJ}$ of the virtual orientation
       sheaf. In the absolute case it is
       `regZeroSetOverlapSliceVirtualOrientationIso`
       (`PartialComplex/OverlapSliceOrientation.lean`), which composes
       $\mathfrak o_{Y_{IJ}}\cong\psi_{IJ}^*\mathfrak o_{X_I^{\rm reg}}$
       (`orientationSheafPullbackIsoOfIsLocalHomeomorph`), the quotient by
       $\Gamma_{J\setminus I}$ as `chartOrientationSheafOverlapIso` takes
       it, and `virtualOrientationSheafFootprintIso` at `I`. In the
       relative case it is `regZeroSetOverlapSliceRelBoundaryIso`, which
       carries the pullback of $j_!j^*\mathfrak o_{Y_{IJ}}$ to $L$ to the
       extension by zero from the points of $L$ off $\partial X$, followed
       by `regZeroSetOverlapSliceVirtualRelBoundaryIso`, with
       `regZeroSetOverlapSliceVirtualRelBoundaryIso_eq_of_regLocusDim_eq_zero`
       for $a=0$ (`PartialComplex/OverlapSliceRelBoundary.lean`).

     Both sides are K-sheaves with zero stalks off $W_{IJ}$, so the
     isomorphism is `homologyZeroIsoOfSheafIso` applied to the sheaf
     isomorphism on $W_{IJ}$ given by `IsPure.homologyZeroSheaf` and
     `Opens.isoExtendByZeroObj`. That sheaf isomorphism is determined by
     the K-presheaves at the compacts of $W_{IJ}$, where the composite
     above is defined.
   - `partialVirtualComplexHomologyZeroIso_arrow` and
     `absolutePartialVirtualComplexHomologyZeroIso_arrow`: for
     $I\subseteq I'\subseteq J'\subseteq J\subseteq B$, the isomorphisms
     carry $\mathcal H^0$ of `partialVirtualComplexArrow` (resp.
     `absolutePartialVirtualComplexArrow`) to the toKPresheaf of
     `extendByZeroRestrictMap` for $W_{IJ}\le W_{I'J'}$, with no sign. That
     inclusion holds because $V_I\cap V_J\subseteq V_{I'}$ and
     $\subseteq V_{J'}$, by `footprint_inter_footprint_subset_footprint`.
     These are the inputs `e` of `hocolimHomologyZeroIso` for issue 6.
     Both sides are maps of sheaves with zero stalks off $W_{IJ}$, so the
     lemmas are checked on stalks at $p\in W_{IJ}$, where $\mathcal H^0$ is
     read at `{p}`. There $L_p$ is the finite set of points of $Z_J$ over
     $p$, a $\Gamma_J$-orbit, and $\psi_{J'J}$ maps it onto $L'_p$, the same
     set for $(I',J')$. The arrow sends the slice of $(I,J)$ into the face
     $t_{I'\setminus I}=0$ of $D'=D_{(I',J',B)}$. Let $a=d+e_I$. If $a<0$,
     both sides vanish, as for the isomorphisms. Otherwise the proof takes
     the steps below, in this order, each a file of a few hundred lines
     under `Topology/ImplicitAtlas/` except the first, with
     $F=E_{B\setminus I}$.
     1. *The normal chart*, which needs no file. The normal coordinate is
        there: `isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint
        hII' hI'J'` (`NormalCoordinate.lean`) makes $s_{I'\setminus I}\circ
        \psi_{I'J'}$, the component of $s_{J'\setminus I}$ along
        $I'\setminus I$, a normal coordinate of $Y_{IJ'}$ in $Y_{I'J'}$
        (`preimage_regLocusSliceFootprint_regLocusSlice` identifies
        $Y_{IJ'}$ with the preimage that the lemma names). At a point $y_0$
        of $Y_{IJ'}$, a normal slice chart `e` gives Tau Ceti's
        `OpenPartialHomeomorph.zeroSliceProdChart`, $n(v,y)=e^{-1}(v,
        (e\,y)_2)$, from an open set of $E_{I'\setminus I}\times Y_{IJ'}$
        to $Y_{I'J'}$, with $s_{I'\setminus I}(n(v,y))=v$ and $n(0,y)=y$,
        which keeps the boundary (`IsNormalSliceChart.isImage_boundary`,
        `Geometry/Manifold/LocallyFlat/NormalProduct.lean`). This is the
        chart that the review of #29741 asked for. The family
        $\lambda\mapsto n(\lambda v,y)$ is continuous at $\lambda=0$, and
        that is all the homotopy below asks of it. The split-coordinate
        files (`SplitCoordinate.lean`, `SplitSliceTrans.lean`,
        `SplitOverlap.lean`) are not used.
     2. `DeformationSpace/Slice/ArrowHomotopy.lean`. For such a chart `e`:
        the open set `deformationArrowSliceDomain` $N_e$ of the pairs
        $(f,x)\in F\times Y_{IJ}$ with $(\lambda f_{I'\setminus I},\psi_{J'J}x)$
        in the source of $n$ for every $\lambda\in[0,1]$, and `deformationArrowSliceHomotopy :
        C(unitInterval × N_e, 𝒜.deformationSpace I' _)`,

        $$(\lambda,f,x)\mapsto\bigl(f+s_I(y_\lambda),\,1_I+\lambda\,
        1_{I'\setminus I},\,y_\lambda\bigr),\qquad y_\lambda=n(\lambda
        f_{I'\setminus I},\psi_{J'J}x),$$

        with $f$ extended by zero on $I$. It lies in $D'$: at $\alpha\in
        I'\setminus I$ the equation reads $s_\alpha(y_\lambda)=\lambda
        f_\alpha$, and the positive indices are $I$ or $I'$, over whose
        regular loci $y_\lambda$ lies. Its lemmas:
        `deformationArrowSliceHomotopy_zero`, at $\lambda=0$ it is
        `deformationMap` after `deformationSlice hIJ hJB`, restricted to
        $N_e$ (with $s_I\circ\psi_{J'J}=s_I$ on the zeros of
        $s_{J\setminus J'}$); `deformationArrowSliceHomotopy_one`, at
        $\lambda=1$ it is `deformationSlice hI'J' _` after
        `deformationArrowSliceChart`, $(f,x)\mapsto(f|_{B\setminus I'},
        n(f_{I'\setminus I},\psi_{J'J}x))$, read through the splitting of
        $F$ by `LinearEquiv.piFinsetSdiffSdiff ℝ E hII' hI'B`; and
        `mem_deformationSupport_deformationArrowSliceHomotopy_iff`: the
        point lies in $Z_K$ if and only if $f=0$ and $x\in L_K$. So the
        family is a Tau Ceti `TopPair.Homotopy` of maps of pairs
        $(N_e,N_e\setminus\{0\}\times L_K)\to(D',D'\setminus Z_K)$. The
        same holds for `𝒜.boundaryAtlas` and $\partial Y_{IJ}$, since $n$
        and $\psi_{J'J}$ keep the boundary. The homotopy is not
        equivariant, and need not be: it is used on homology before
        invariants are taken.
     3. `PartialComplex/ArrowSlice.lean`: the comparison in local homology
        at `{p}`, before invariants, with coefficients
        $k\otimes\mathfrak o_{E_B}^\vee$. Local homology of $F\times Y_{IJ}$
        along the finite set $\{0\}\times L_p$ is the sum of that at its
        points, and at $(0,x)$ it is read on $N_e$ for a chart `e` at
        $\psi_{J'J}x$, by excision (Tau Ceti's `isIso_localHomologyMap`).
        `localHomologyMap_deformationMap_comp_deformationSlice`: at each
        $x\in L_p$, the map induced by the arrow after the slice of $(I,J)$
        is the map induced by the slice of $(I',J')$ after
        `deformationArrowSliceChart`, by step 2 and the chain homotopy
        `TopPair.Homotopy.singularChainComplexMap`.
        `deformationSliceLocalHomologyIso_arrow`: through the slice
        isomorphisms `deformationSliceLocalHomologyIso` of $(I,J)$ and
        $(I',J')$ (`PartialComplex/SliceTwist.lean`), the map of
        `deformationArrowSliceChart` is the stalk at $x$ of the pullback
        along the local homeomorphism `regLocusSliceFootprintRestrict hIJ'
        hJ'J` (`orientationSheafPullbackIsoOfIsLocalHomeomorph`), followed
        by the cross product with the orientation line of
        $E_{I'\setminus I}$ and the map of $n$, which at an interior point
        is the stalk of the slice isomorphism of $Y_{IJ'}\subseteq
        Y_{I'J'}$ (`IsNormalCoordinate.orientationSheafStalkEquiv`). The
        splittings of $E_B$ along $I\subseteq B$ and $I'\subseteq B$ and
        that of $F$ agree by `orientationSplittingKoszul_assoc` for
        $I\subseteq I'\subseteq B$, so no sign appears. The sign
        $(-1)^{\dim E_{J\setminus I}}$ of the chart orientation sheaves is
        supplied once, in the comparison of #21026, and not again here.
        The absolute form is the same on relative cones, with
        `deformationSliceRelativeConeHomologyIso` and the boundary form of
        step 2. At a point over $\partial X$ the relative stalks vanish on
        both sides. If $a=0$, $Y_{IJ}$ and $Y_{IJ'}$ have no boundary and
        their points are interior points of $Y_{I'J'}$
        (`IsNormalSliceChart.mem_interior_iff`).
     4. `PartialComplex/OverlapSliceOrientationArrow.lean`: the square on
        the orientation side. `regZeroSetOverlapSliceOrientationArrow` is
        the map on $W_{IJ}$ from the $\Gamma_J$-invariant pushforward of the
        orientation sheaf of $Y_{IJ}$, twisted by $\mathfrak o_{E_I}^\vee$,
        to the $\Gamma_{J'}$-invariant pushforward of that of $Y_{I'J'}$,
        twisted by $\mathfrak o_{E_{I'}}^\vee$, restricted to $W_{IJ}$,
        which at each point is the map of step 3 summed over the fibres of
        $\psi_{J'J}$. `regZeroSetOverlapSliceVirtualOrientationIso_arrow`:
        followed by `regZeroSetOverlapSliceVirtualOrientationIso` of
        $(I',J')$, it is $|\Gamma_{J\setminus J'}|$ times that of $(I,J)$.
        The two isomorphisms reach the virtual orientation sheaf through
        the charts $I$ and $I'$, which `chartOrientationSheafRestrictIso`
        for $I\subseteq I'$ compares on $W_{IJ}$, through
        `regZeroSetSliceOrientationIso`, the slice isomorphism of
        $s_{I'\setminus I}$ on the zeros of $Z_{I'}$ over $Z_I$.
        `pullback_regLocusSliceFootprintRestrict_map_sliceOrientationSheafIso_comp`
        (`SliceFootprint.lean`) matches it, along $\psi_{I'J'}$, with the
        slice isomorphism of $Y_{IJ'}\subseteq Y_{I'J'}$ of step 3. The
        factor: $\Gamma_{J\setminus J'}$ acts freely on the zeros over the
        regular locus (Tau Ceti's field `eq_one_of_act_eq`), so each fibre
        of $L_p\to L'_p$ has $|\Gamma_{J\setminus J'}|$ points, and the
        sum over a fibre of an invariant family is $|\Gamma_{J\setminus
        J'}|$ times its value at one point. The relative form is the same
        for `regZeroSetOverlapSliceRelBoundaryIso` followed by
        `regZeroSetOverlapSliceVirtualRelBoundaryIso`, read for $a=0$
        through
        `regZeroSetOverlapSliceVirtualRelBoundaryIso_eq_of_regLocusDim_eq_zero`.
     5. `PartialComplex/HomologyZeroArrow.lean`: the two `_arrow` lemmas.
        The naturality of `TopCat.KPresheaf.IsPure.homologyZeroIsoOfSheafIso`
        and its stalk criterion (#33980) reduce each to stalks at $p\in
        W_{IJ}$, where the stalk lemmas of #33981 give each isomorphism as
        the component at `{p}` of
        `partialVirtualComplexHomologyZeroOverlapIso` (resp.
        `absolutePartialVirtualComplexHomologyZeroOverlapIso`), by their
        `_hom_app` lemmas. At `{p}` the cohomology of the invariant chains
        is the invariant local homology (Tau Ceti's
        `supportPairInvariantChainsRetract`, with `hΓ`), on which the
        arrow is $|\Gamma_{J\setminus J'}|^{-1}$ times the map of step 3.
        Step 4 turns it into the identity of the stalk at $p$ of the
        virtual orientation sheaf, which is the stalk there of
        `extendByZeroRestrictMap`.
   - `absolutePartialVirtualComplexHomologyZeroIso_boundary`, the boundary
     square. Its map $\pi_{IJ}$ is Tau Ceti's
     `absolutePartialVirtualComplexToBoundary 𝒜 k I hJB`
     (`Boundary/Shift.lean`) on $\mathcal H^0$, that is
     `Functor.whiskerRight` of it with `homologyFunctor _ _ 0`: the third
     arrow of Mathlib's triangle of the cone, `mappingCone.triangle`, whose
     first component is $-1$ times the first projection, followed by the
     inverse of `boundaryPartialVirtualComplexShiftIso`. It goes to
     $\mathcal H^0$ of `boundaryPartialVirtualComplex 𝒜 k I hJB`, which is
     the pushforward (`TopCat.KPresheaf.pushforward`, along
     $i\colon\partial X\to X$, proper by `isClosed_baseBoundary`) of
     `𝒜.boundaryAtlas.partialVirtualComplex k (d - 1) I hJB`; $\mathcal
     H^0$ commutes with that pushforward up to `Functor.associator`, since
     it only changes the compact set. Write $\mathcal A^\partial$ for
     `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary`, which has the same
     `toCore` (Tau Ceti's `toCore_toImplicitAtlasWithBoundary`, by `rfl`),
     so the same partial complexes, and empty boundary; its space `bd` is
     Hausdorff and locally compact, as a closed subspace of `X`
     (`IsClosedEmbedding.locallyCompactSpace`). On the boundary side the
     square uses, in this order:
     - the pushforward along $i$ of
       `partialVirtualComplexHomologyZeroIso` of $\mathcal A^\partial$ at
       $(I,J)$, with the same `hΓ`: the *relative* isomorphism, since the
       boundary term is built from the relative complex of the boundary
       atlas. Its target is the K-presheaf of $j^\partial_!j^{\partial*}$ of
       `virtualOrientationRelBoundary` of $\mathcal A^\partial$, for
       $W^\partial_{IJ}$ = `𝒜.boundaryAtlas.footprintOpens I ⊓
       𝒜.boundaryAtlas.footprintOpens J`, which is $i^{-1}W_{IJ}$ (Tau
       Ceti's `footprint_boundaryAtlas`);
     - `Presheaf.toKPresheafFunctorMap` of the counit
       $j^\partial_!j^{\partial*}\mathfrak o^{\rm rel}_{\partial X}\to
       \mathfrak o^{\rm rel}_{\partial X}$
       (`extendByZeroAdjunction`) followed by
       `virtualOrientationRelBoundaryι` of $\mathcal A^\partial$, pushed
       forward along $i$. As $\mathcal A^\partial$ has empty boundary,
       `baseInteriorOpens` is all of `bd` and this `virtualOrientationRelBoundaryι`
       is an isomorphism on every stalk
       (`isIso_stalkFunctor_map_virtualOrientationRelBoundaryι`), hence an
       isomorphism; the statement uses only the map, so this needs no
       declaration of its own;
     - the inverse of `TopCat.Sheaf.toKPresheafPushforwardIso` for
       $\mathfrak o_{\partial X}$ = `virtualOrientationSheaf` of
       $\mathcal A^\partial$, which lands in the K-presheaf of
       $i_*\mathfrak o_{\partial X}$, the target of
       `virtualOrientationSheafBoundaryMap`.

     On the side of `𝒜` it uses `absolutePartialVirtualComplexHomologyZeroIso`
     followed by the K-presheaf map of the counit
     $j_!j^*\mathfrak o_X\to\mathfrak o_X$ for $W_{IJ}$ and of
     `virtualOrientationSheafBoundaryMap`. The square says that the
     two composites from $\mathcal H^0$ of `absolutePartialVirtualComplex`
     to the K-presheaf of $i_*\mathfrak o_{\partial X}$ satisfy

     $$\text{(boundary side)}\circ\pi_{IJ}=(-1)^{m_B+1}\,
     \texttt{virtualOrientationSheafBoundaryMap}\circ\text{(side of }
     \mathcal A),$$

     the sign as `Int.negOnePow (m_B + 1)` acting by `•`. Stated after the
     counits, it needs no comparison of $j_!j^*i_*$ with
     $i_*j^\partial_!j^{\partial*}$: it is the square
     $\pi_{IJ}=(-1)^{m_B+1}\,j_!j^*(\texttt{virtualOrientationSheafBoundaryMap})$
     under the two isomorphisms, read after those counits, which are
     monomorphisms.

     The sign: in degree $0$ a cocycle $(a,b)$ of Tau Ceti's cone, with
     differential $(a,b)\mapsto(-\partial a,i_*a+\partial b)$ (Mathlib's
     `mappingCone.inl_v_d`), has $i_*a=-\partial b$, so the connecting map
     of the pair sends its class to that of $-a$, which is what the first
     component of `mappingCone.triangle`'s third arrow gives: that arrow is
     the connecting map itself, as for the library's
     `relativeConeHomologyZeroδ`, built from the same arrow.
     `boundaryPartialVirtualComplexShiftIso` has
     the sign $(-1)^{q+1}=-1$ at $q=0$
     (`invariantChainsFunctorReindexIso_hom_app_f` with parameter $-1$), and
     so has its inverse. So $\pi_{IJ}$ is $-1$ times the connecting map.
     That connecting map is computed on the slice, through
     `quasiIso_partialVirtualSliceComplexHom_app`, which commutes with the
     two cones. On $E_{B\setminus I}\times Y_{IJ}$ with the Thom class
     first, the connecting map takes $a\times u$ to $(-1)^{m_B-e_I}\,a\times
     \partial u$ (`relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app`,
     with $F=E_{B\setminus I}$). On $Y_{IJ}$, read in $X_I^{\rm reg}$ through
     $\psi_{IJ}$, the connecting map is $\delta_I$. So the connecting map
     is $(-1)^{m_B-e_I}\delta_I=(-1)^{m_B}\delta'_I$, which glues to
     `virtualOrientationSheafBoundaryMap` (`virtualOrientationSheafBoundaryMap_π`),
     and $\pi_{IJ}$ is $(-1)^{m_B+1}$ times it.
     The sign depends on neither `d`, `I` nor `J`, and agrees with the
     diagonal computation of *The boundary map of the virtual orientation
     sheaf*.

Milestone line: none; these are steps of `C5TRZ`, whose line is on the
declarations of `VirtualCohomology.lean`.

### `Topology/ImplicitAtlas/VirtualCohomology.lean`

For compact Hausdorff `X`, a locally orientable `𝒜` and a finite subatlas
`B`:

- `isPure_virtualComplex`, `isPure_absoluteVirtualComplex`: Tau Ceti's
  complexes are pure, by *Homotopy K-sheaves*' gluing
  (`Topology/Sheaves/KSheaf/Pure/GluingIso.lean`) applied to the cover by
  the $V_I$, $I\subset B$, with Tau Ceti's
  `footprint_inter_footprint_subset_footprint` and
  `footprint_inter_footprint_subset_footprint_union`;
- `virtualComplexHomologyZeroIso`, `absoluteVirtualComplexHomologyZeroIso`:
  their $H^0$ is the K-presheaf of germs (`toKPresheaf`) of $\mathfrak o_{X\,\mathrm{rel}\,\partial}$
  and of $\mathfrak o_X$;
- `virtualCohomologyIso 𝒜 k B n`, `absoluteVirtualCohomologyIso 𝒜 k B n`:
  $H^n$ of the complex at `⊤` is $\check H^n(X;\mathfrak o_{X\,\mathrm{rel}
  \,\partial})$, resp. $\check H^n(X;\mathfrak o_X)$, as the one-column case of
  `homologyTotalComplexIsoCompactCoverCechHypercohomology'` (below) followed by
  `compactCoverCechCohomologyIso`, after the $H^0$ isomorphisms above;
- `virtualCohomologyIso_naturality_toAbsolute`: the isomorphisms carry the
  map of Tau Ceti's `virtualComplexToAbsolute` to the map induced by
  $\mathfrak o_{X\,\mathrm{rel}\,\partial}\to\mathfrak o_X$;
  `absoluteVirtualCohomologyIso_naturality_boundary`: the map of the
  mapping cone to the boundary term, Tau Ceti's
  `absolutePartialVirtualDiagramToBoundary` (made of
  `absolutePartialVirtualComplexToBoundary`) on flag totals, goes to
  $(-1)^{\dim E_B+1}$ times the map $\check H^n(X;\mathfrak o_X)\to\check H^n(\partial
  X;\mathfrak o_{\partial X})$ induced by
  `virtualOrientationSheafBoundaryMap`, in every degree `n`. The sign is
  that of `absolutePartialVirtualComplexHomologyZeroIso_boundary`, carried
  through `hocolimHomologyZeroIso`. Tau Ceti's
  `IsPure.homologyIsoCompactCoverCechCohomology` has no naturality lemma,
  and its body is not exposed, so none can be proved for it. The square is
  taken in two steps.
  - *Over `X`.* The boundary term is Tau Ceti's
    `boundaryPartialVirtualComplex`, the pushforward
    (`TopCat.KPresheaf.pushforward`) along the closed inclusion
    $i\colon\partial X\to X$ of the boundary atlas's complex, so the
    projection is a map of pure K-presheaves of complexes on `X`. The
    isomorphisms with compact-cover Čech cohomology are the library's
    `homologyTotalComplexIsoCompactCoverCechHypercohomology'` for a double
    complex with one column, whose total complex is the complex itself
    (Tau Ceti's `HomologicalComplex₂.shiftIsoTotalOfIsZero`) and whose
    hypercohomology is the Čech cohomology of $\mathcal H^0$ (Tau Ceti's
    `cechHypercohomologyIsoOfIsZero`). Its `_naturality`, for maps over
    one space, gives the square on `X`. Issue 6 states that special
    case, with its naturality, next to it in
    `Topology/Sheaves/KSheaf/Pure/Complex.lean`, and builds
    `virtualCohomologyIso` and `absoluteVirtualCohomologyIso` from it in
    place of Tau Ceti's isomorphism.
  - *From `X` to $\partial X$.* $\mathcal H^0$ commutes with
    `TopCat.KPresheaf.pushforward`, which only changes the compact set,
    and the K-presheaf of germs of $i_*\mathfrak o_{\partial X}$ is the
    pushforward of that of $\mathfrak o_{\partial X}$ (Tau Ceti's
    `TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso`). Then
    `compactCoverCechCohomologyIso` on `X` and Tau Ceti's
    `cechCohomologyPushforwardIsoOfSheaf` for $i$, with its
    `_naturality`, carry the Čech cohomology of $i_*\mathfrak o_{\partial
    X}$ on `X` to that of $\mathfrak o_{\partial X}$ on $\partial X$,
    naturally in the sheaf (`compactCoverCechCohomologyNatIso`).

  No sign depending on `n` arises: the sign $(-1)^{q+1}$ of
  `boundaryPartialVirtualComplexShiftIso` is part of the map of complexes, and
  the third arrow of the cone triangle is one too;
  `virtualCohomologyIso_comp_δ`: the connecting maps of the two long
  exact sequences correspond (Pardon, Proposition 4.4.2).

Milestone line, on the first three items and the last: *Calculation of
virtual cohomology* (`C5TRZ`, `NHFBJ@1`). About 600 lines; its issue may put
the boundary sequence in a second issue.

### `Topology/ImplicitAtlas/VirtualComplex/Chains.lean`

- `IndexedChains k A`, `cross` and `cross_comm`, and
  `IndexedChains.singular`, as *Decisions* says.
- For `F : IndexedChains k A`: `𝒜.partialVirtualComplexWith F k d I hJB`,
  the $\Gamma_B$-invariant chains `F.chains B` of Tau Ceti's deformation
  pairs with coefficients `partialVirtualCoefficients`, in the degrees of
  Tau Ceti's `partialVirtualComplex`; its arrows, weighted as
  `partialVirtualComplexArrow`, and interval diagram; the boundary partial
  complexes; the totals `virtualComplexWith F B` and
  `absoluteVirtualComplexWith F B`, by Tau Ceti's
  `TauCeti.IntervalDiagram.total` and mapping cone; the obstruction
  complex with the chains `F.chains B` of $E_B$, and `globalTraceWith F B`,
  weighted as `globalTrace`.
- `virtualComplexWithSingularIso` and its absolute form: for
  `IndexedChains.singular` these are Tau Ceti's complexes, and the
  isomorphisms carry `globalTraceWith` to `globalTrace`.

About 500 lines.

### `Topology/ImplicitAtlas/VirtualComplex/Enlarge.lean`

For `F : IndexedChains k A`, finite `B` and `α ∉ B`:

- `virtualComplexEnlargeAt F 𝒜 k hα`: the chain map
  $C^\bullet_{\rm vir}(-;B)\otimes C_{-\bullet}(E_\alpha)\to
  C^\bullet_{\rm vir}(-;B\cup\{\alpha\})$ of the complexes of `F`, from Tau
  Ceti's `deformationMap` and `F.cross B α`, with its absolute and relative
  forms; `virtualComplexEnlargeAt_comm` for two indices, from
  `cross_comm`;
- `virtualComplexEnlargeAt_comp_globalTraceWith`: it commutes with the
  global traces, with `F.cross B α` on the obstruction side.

For finite `B ⊆ B'`:

- `virtualComplexEnlarge 𝒜 k hBB'`: the chain map
  $C^\bullet_{\rm vir}(-;B)\otimes C_{-\bullet}(E;B'\setminus B)\to
  C^\bullet_{\rm vir}(-;B')$ of Pardon's (4.2.14), from Tau Ceti's
  `deformationMap` and the Eilenberg–Zilber product of singular chains,
  with its absolute and relative forms;
  `virtualComplexEnlarge_insert`: for $B'=B\cup\{\alpha\}$ it is
  `virtualComplexEnlargeAt (IndexedChains.singular k A)`, through
  `virtualComplexWithSingularIso` and $E_{\{\alpha\}}\cong E_\alpha$;
- `virtualComplexEnlarge_comp_globalTrace`: it commutes with the global
  traces, with the cross product on the obstruction side;
- `virtualCohomologyIso_enlarge`: through `virtualCohomologyIso` the product
  with $[E_{B'\setminus B}]$ is the identity of Čech cohomology (Pardon's
  first square in Lemma 5.2.1, checked on stalks).

Milestone line, on `virtualComplexEnlarge`: *Virtual cochain complexes*
(`XZYGS`, `CF3FA@1`), the maps for larger atlases; the rest of `CF3FA` is
Tau Ceti's, as *Decisions* says. About 500 lines.

### `Topology/Sheaves/Cech/Singular/`

For a paracompact Hausdorff, locally contractible `Y` (Tau Ceti's
`Topology/Homotopy/LocallyContractible.lean`) and a local system `L` of
`k`-modules on it:

- `cechSingularIso L hY n`: Čech cohomology of the sheaf of locally constant
  sections of `L` is singular cohomology with coefficients in `L`, natural in
  `Y`;
- `singularToCech L hY K n`, for `K ⊆ Y` (compact in the uses): that isomorphism followed by
  restriction to `K`, with `singularToCech_comp` (naturality in maps of
  pairs $(Y,K)$).

Finite CW complexes and topological manifolds are locally contractible. About
900 lines; its issue may split the comparison from the twisted
coefficients.

### `Topology/ImplicitAtlas/VirtualClass/Basic.lean`

For compact Hausdorff `X`, a locally orientable `𝒜`, `hΓ`, and
`hn : (n : ℤ) = d`:

- `virtualClassOf 𝒜 k B hB hn : Module.Dual k ((TauCeti.Topology.cechCohomology
  (TopCat.of X) (ModuleCat k) n).obj (virtualOrientationRelBoundary 𝒜 k).val)`,
  the composite of the inverse of
  `virtualCohomologyIso`, Tau Ceti's `globalTraceHomology` and
  `obstructionComplexHomologyZeroEquiv`; `virtualClassOf_def`;
- `virtualClass 𝒜 k hn`, `virtualClassOf` of the finite subatlas chosen by
  `exists_finset_iUnion_footprint_eq_univ`, with `virtualClass_def`;
- `virtualClassPushforward 𝒜 k hn f ε : Module.Dual k (H^n(Y; k))`, for a
  field `k`, `bd = ∅`, an isomorphism `ε` of $\mathfrak o_X$ with the
  constant sheaf, and a continuous `f : X → Y` to a finite CW complex: the
  class composed with `singularToCech` on `Y` and $f^*$;
  `virtualClassPushforward_apply`.

Milestone line, on `virtualClassOf`, `virtualClass` and
`virtualClassPushforward`: *Virtual fundamental class* (`2CW15`, `K62P0@1`).
About 300 lines.

### `Topology/ImplicitAtlas/Union.lean`

- `TauCeti.ImplicitAtlasWithBoundary.union 𝒜₁ 𝒜₂`: the atlas on
  `X₁ ⊕ X₂` with boundary `bd₁ ⊕ bd₂`, one index set, thickenings
  `T₁ I ⊕ T₂ I`, the same groups and obstruction spaces;
- its `@[simp]` lemmas for the data. About 400 lines.
  `IsLocallyOrientable.union` is in `LocallyOrientable/Union.lean`, and
  `virtualOrientationSheafUnionInlIso` and `virtualOrientationSheafUnionInrIso`,
  with the sheaf on the sum, are in `VirtualOrientationUnion.lean`.

### `Topology/ImplicitAtlas/Shrinking.lean`

For two atlases `𝒜'` and `𝒜` on the same `X`, with the same `A`, `Γ`, `E`,
`ρ` and `d`, and thickenings `T'` and `T`:

- `TauCeti.ImplicitAtlas.Core.Shrinking 𝒜' 𝒜`, as in *Decisions*: it extends
  `TauCeti.ImplicitAtlas.Core.ThickeningMap (ContinuousMap.id X) 𝒜' 𝒜`, with fields
  `thickeningMap I : T' I → T I`, `thickeningMap_act`, `kuranishi_thickeningMap`,
  `regLocus_subset_preimage_regLocus`, `thickeningMap_footprintMap` and
  `baseHomeomorph_thickeningMap`, and adds `isOpenEmbedding_thickeningMap`;
  for atlases with boundary,
  `TauCeti.ImplicitAtlasWithBoundary.Shrinking` adds
  $\partial X'_I=\iota_I^{-1}(\partial X_I)$;
- `Shrinking.refl`, `Shrinking.trans`, and `Shrinking.restrictRegLocus`
  from Tau Ceti's `restrictRegLocus`, the examples;
- `ThickeningMap.thickeningMap_mem_kuranishiZeroSet_iff` and
  `ThickeningMap.mapsTo_footprint` (the regular footprints of `𝒜'` lie in
  those of `𝒜`), in `ThickeningMap/Defs.lean`, applied to the parent
  `Shrinking.toThickeningMap`;
- `IsLocallyOrientable.of_shrinking`, in
  `Topology/ImplicitAtlas/LocallyOrientable/Shrinking.lean`;
- `Shrinking.deformationEmbedding`, the embedding of deformation spaces
  induced by $\iota_J$ (in `DeformationSpace/Shrinking.lean`), and
  `virtualComplexShrinking hS k hΓ d B`, the map of K-presheaves $C^\bullet_{\rm vir}(-;B)_{\mathcal A'}\to C^\bullet_{\rm
  vir}(-;B)_{\mathcal A}$ with its absolute form, adapted from Tau Ceti's
  `partialVirtualComplexInclusion` and `virtualComplexInclusion` (in
  `VirtualComplex/Shrinking.lean`);
  `virtualComplexShrinking_comp_globalTrace` (in `Trace/Shrinking.lean`),
  adapted from Tau Ceti's
  `virtualComplexInclusionTop_comp_globalTrace`;
- `virtualOrientationSheafShrinkingIso hS k h`, for `h : 𝒜.IsLocallyOrientable`,
  in `Topology/ImplicitAtlas/VirtualOrientationShrinking.lean`: `𝒜'` and `𝒜`
  have the same virtual orientation sheaf, through
  `existsUnique_virtualOrientationSheafIso`.

Sources: Pardon, Section 5.2. About 600 lines; its issue may put the map of
complexes in a second file.

### `Topology/ImplicitAtlas/VirtualClass/Properties.lean`

Pardon, Lemmas 5.2.1–5.2.6:

- `virtualClassOf_eq_of_subset`, `virtualClassOf_eq`: any two finite
  subatlases give the same class (from `virtualCohomologyIso_enlarge` and
  `virtualComplexEnlarge_comp_globalTrace`), and so
  `virtualClass_eq_virtualClassOf` for every finite subatlas; `virtualClass_restrict`: a
  subatlas `𝒜.restrict S h` gives the class of `𝒜`, through
  `virtualOrientationSheafRestrictIso`;
- `virtualClass_shrinking`: for `hS : 𝒜'.Shrinking 𝒜`, the class of `𝒜'` is
  that of `𝒜` through `virtualOrientationSheafShrinkingIso`; on $H^0$ the
  map `virtualComplexShrinking` is that isomorphism, so by purity of both
  complexes it is a quasi-isomorphism, and it commutes with the traces
  (Pardon's proof of Lemma 5.2.3);
- `virtualClass_restrictRegLocus`, from `virtualClass_shrinking`, and
  `virtualClass_restrictThickening`, from Tau Ceti's
  `homologyMap_virtualComplexInclusionTop_comp_globalTraceHomology`: Tau
  Ceti's two shrinkings give the same class;
- `virtualClass_union`: the class of `𝒜₁.union 𝒜₂` is the sum of the two
  classes through Tau Ceti's Čech cohomology of a disjoint union
  (`Topology/Sheaves/Cech/DisjointUnion.lean`);
- `virtualClass_boundaryAtlas`: for `hn : (n + 1 : ℤ) = d`, the class of
  `𝒜.boundaryAtlas` is the class of `𝒜` composed with the connecting map
  $\check H^n(\partial X;\mathfrak o_{\partial X})\to\check H^{n+1}(X;
  \mathfrak o_{X\,\mathrm{rel}\,\partial})$ of
  `virtualOrientationSheaf_shortExact`;
- `virtualClass_boundaryAtlas_comp_restrict`: composed with the restriction
  $\check H^n(X;\mathfrak o_X)\to\check H^n(\partial X;\mathfrak
  o_{\partial X})$ it is zero;
- `isManifold_of_regLocus_empty` and `virtualClass_eq_fundamentalClass`:
  if $X_\varnothing^{\rm reg}=X_\varnothing$, then `X` is locally homeomorphic
  to open sets of $\mathbb R^n$ or of the half-space, and its class is the
  fundamental class: *Homotopy K-sheaves*' duality
  $\check H^n(X;\mathfrak o_{X\,\mathrm{rel}\,\partial})\cong H_0(X;k)$
  followed by the augmentation.

Milestone line, on these theorems, each naming its part of the item:
*Properties of the virtual fundamental class* (`F4776`, `R7AS3@1`). About 700
lines; its issue may split it after the shrinkings.

### `Analysis/Calculus/ImplicitFunction/HalfSpace.lean`

The local model at the boundary: for a $C^1$ map on an open subset of a
half-space whose derivative and whose restriction to the boundary
hyperplane both have surjective derivative, its zero set is locally a
half-space, with the boundary going to the boundary. It is the half-space
form of Tau Ceti's `exists_openPartialHomeomorph_zeroSet`. About 300 lines.

### `Topology/ImplicitAtlas/ZeroSet/Atlas.lean`

For a smooth manifold `B` over a model `IB`, a smooth vector bundle `V → B`
of rank `r` and a smooth section `s` with compact zero set `X`. The
thickenings, footprint maps and boundaries are defined over any model. The
regular loci, and so the atlas, come in two forms: for `B` modelled on the
half-space `𝓡∂ (m + 1)`, where the boundary condition uses Tau Ceti's
`TauCeti.boundaryTangentSpace`, which exists only for that model; and for
`B` over a boundaryless model `IB` (`[IB.Boundaryless]`) of any dimension,
zero included, where `B` has no boundary and the regular loci are the
transverse points alone. The file gives:

- `SectionThickeningIndex IB F V`: triples of an open set, a natural number
  `n` and a smooth bundle map `U × EuclideanSpace ℝ (Fin n) → V|_U`;
- for `B` modelled on `𝓡∂ (m + 1)`, in `ZeroSet/SectionAtlas.lean`,
  `sectionZeroSetAtlas s hs : TauCeti.ImplicitAtlasWithBoundary`, of virtual
  dimension `dim B - r`, with trivial groups, thickenings the zero sets of
  $s+\sum_{\alpha\in I}\lambda_\alpha$, Kuranishi maps the coordinates
  $e_\alpha$, footprint maps forgetting coordinates, regular loci the points at which
  the thickened section is transverse, together with its restriction to
  $\partial B$ at points of $\partial B$, and boundary the part over $\partial B$;
  `@[simp]` lemmas for each datum;
- `SectionThickeningIndex.transverseLocus s I` (`ZeroSet/RegLocus.lean`), over
  any model, the points of `X_I` at which the linearization of the thickened
  section is onto (the first clause of `regLocus`), and
  `sectionZeroSetAtlasOfBoundaryless s hs : TauCeti.ImplicitAtlas`
  (`ZeroSet/SectionAtlas.lean`), for a boundaryless model, with the same
  data, these regular loci and no boundary; it enters the theory through
  `TauCeti.ImplicitAtlas.toImplicitAtlasWithBoundary`;
- `isLocallyOrientable_sectionZeroSetAtlas` and
  `isLocallyOrientable_sectionZeroSetAtlasOfBoundaryless`
  (`ZeroSet/SectionAtlas.lean`), from
  `isLocallyOrientable_of_subsingleton`.

The submersion axiom comes from the proof of Tau Ceti's
`exists_openPartialHomeomorph_zeroSet` in the interior and from
`HalfSpace.lean` at the boundary. Milestone line, on `sectionZeroSetAtlas` and
`sectionZeroSetAtlasOfBoundaryless`:
*The zero set of a section as a space with an implicit atlas* (`Z9RRD`,
`TDZSB@1`), the atlas. About 700 lines; its issue may split the interior
from the boundary.

### `Topology/ImplicitAtlas/ZeroSet/EulerClass.lean`

For `B` over a boundaryless model `IB` on a space of dimension `n`, zero
included, with `d = n - r` and the atlas `sectionZeroSetAtlasOfBoundaryless`:

- `virtualOrientationSheafSectionZeroSetIso`: $\mathfrak o_X\cong(\mathfrak
  o_B\otimes\mathfrak o_V^\vee)|_X$, from the exact sequence of the
  derivative $T_xB\oplus E_I\to V_x$ on the charts and
  `existsUnique_virtualOrientationSheafIso`;
- `compactEulerClass s hX`, $s^*\tau_V$ in the cohomology of
  $(B,B\setminus X)$ with coefficients in the orientation system of `V`, from
  `TauCeti.twistedThomClass`;
- `virtualClass_sectionZeroSetAtlas`: for $c\in H^d(B;\mathfrak
  o_B\otimes\mathfrak o_V^\vee)$, the class applied to `singularToCech` of
  `c` is the pairing of `compactEulerClass s hX ∪ c` with the fundamental
  class of `B` along `X`.

The proof follows the plan's and Pardon's: a homotopy to a transverse
section through `sectionZeroSetAtlas` on $B\times[0,1]$, which gets the
half-space model `𝓡∂ (n + 1)` from `ModelWithCorners.prodIccBandChartedSpace`,
with its boundary the two copies of `B` by `prodIccBandBoundaryDiffeomorph`,
on each of which its boundary atlas is compared with
`sectionZeroSetAtlasOfBoundaryless`,
`virtualClass_restrict`, `virtualClass_union`,
`virtualClass_boundaryAtlas_comp_restrict`, `virtualClass_eq_fundamentalClass`,
and for the transverse section the library's
`TauCeti.SmoothEmbedding.relDualClass_ofTransverseSection`
(`Geometry/Manifold/VectorBundle/ZeroSet/DualClass.lean`), stated there for
an oriented bundle, so this file reduces to it on the orientation double
cover or extends it to the twisted case. Milestone line, on
`virtualClass_sectionZeroSetAtlas`: *The zero set of a section as a space
with an implicit atlas* (`Z9RRD`, `TDZSB@1`), the class. About 700 lines.

## What the part uses

From *Homotopy K-sheaves*: the gluing of pure homotopy K-sheaves with its
$H^0$ (`Pure/GluingIso.lean`), the duality of
`LocalHomology/Duality.lean`, and the $\mathbb Z$-graded
interval-diagram results where a complex is not bounded. From the library:
`Geometry/Manifold/VectorBundle/ZeroSet/DualClass.lean` (merged), and the
chain-level associativity of the shuffle map in
`AlgebraicTopology/Singular/Kunneth/Assoc.lean` (#17530), for
`IndexedChains.singular`. The rest
is Tau Ceti and Mathlib, as listed above, the comparison of compact-cover
Čech cohomology with Čech cohomology of sheaves
(`compactCoverCechCohomologyIso`) included.

## Issues

In an order in which they can be done, each with what it waits for:

- **1. Orientation sheaves of manifolds with boundary.**
   `LocalHomology/OrientationSheaf/Basic.lean`, then the boundary map in the six
   steps of its section, in their order. Waits for nothing, except step 4
   of the boundary map, which waits for #18613 and #18615.
- **2a. The predicate of local orientability with boundary.**
   `LocallyOrientable/Boundary/Basic.lean`: `IsLocallyOrientable` with
   `isLocallyOrientable_iff`,
   `isLocallyOrientable_toImplicitAtlasWithBoundary_iff`,
   `IsLocallyOrientable.boundaryAtlas`,
   `isLocallyOrientable_of_forall_eq_one` and
   `isLocallyOrientable_of_subsingleton`. Waits for nothing: both halves of
   the predicate of *Decisions* are Tau Ceti's condition, and neither uses
   an orientation sheaf.
- **3a. The chart sheaves.** `ImplicitAtlas/OrientationSheaf.lean`:
   `chartOrientationSheaf 𝒜 k I`, with its definition lemma and the
   description of its sections. Waits for nothing: the definition needs
   neither local orientability nor `hΓ`, and uses only `orientationSheaf`
   and `orientationSheafPushforwardIso`, applied to the interior of $X_I$,
   which $\Gamma_I$ preserves. Its issue gives $X_I^{\rm reg}$ the charts
   that `orientationSheaf` takes, from the atlas's charts at `J = I`, the
   dimension `0` and the empty case included.
- **2. Local orientability with boundary.** The rest of
   `LocallyOrientable/Boundary/Basic.lean`, `isLocallyOrientable_iff_stalk` and the
   other declarations of the file that compare stalks at boundary points.
   Waits for 1, 2a and 3a: its statement takes the stalks of
   `orientationSheaf` on $X_I^{\rm reg}$, with the charts that 3a gives.
- **3. The virtual orientation sheaf.** `chartOrientationSheafIso`, in
   `ImplicitAtlas/OverlapOrientation.lean`, and
   `ImplicitAtlas/VirtualOrientationSheaf.lean`, from its cocycle identity
   on. Waits for 2 and 3a.
- **4. Singular and Čech cohomology.** `Cech/Singular/`. Waits for
   nothing.
- **5. Purity of the partial complexes.** The five steps of the section
   `PartialComplex/Purity.lean`, in their order; its issue may give each
   step an issue of its own. Steps 1 to 4 wait for nothing; step 5 waits
   for step 4 and for issue 3.
- **6. Calculation of virtual cohomology.** `VirtualCohomology.lean`. Waits for
   5 and for *Homotopy K-sheaves*' gluing.
- **7. Enlargement maps.** `VirtualComplex/Chains.lean`, then
   `VirtualComplex/Enlarge.lean`; its issue may put `Chains.lean` in an
   issue of its own. The chain maps wait for #17530, for the `cross_comm`
   of `IndexedChains.singular`; `virtualCohomologyIso_enlarge` waits for 6.
- **8. The virtual class.** `VirtualClass/Basic.lean`. Waits for 4 and 6.
- **9a. The union with one index set.** `Union.lean`:
   `TauCeti.ImplicitAtlasWithBoundary.union` and its `@[simp]` lemmas for
   the data. Waits for nothing.
- **9b. Local orientability of the union.** `IsLocallyOrientable.union`.
   Waits for 2a and 9a.
- **9. The orientation sheaf of a union.** `virtualOrientationSheafUnionInlIso`
   and `virtualOrientationSheafUnionInrIso`.
   Waits for 3, 9a and 9b.
- **10a. Shrinkings.** `Shrinking.lean`:
   `TauCeti.ImplicitAtlas.Core.Shrinking` and
   `TauCeti.ImplicitAtlasWithBoundary.Shrinking` with their fields,
   `Shrinking.refl`, `Shrinking.trans`, `Shrinking.restrictRegLocus`
   and, in `ThickeningMap/Defs.lean`,
   `ThickeningMap.thickeningMap_mem_kuranishiZeroSet_iff` and
   `ThickeningMap.mapsTo_footprint`. Waits for nothing.
- **10b. Local orientability under shrinking.**
   `IsLocallyOrientable.of_shrinking`, which needs the shrinking induced
   between the boundary atlases. Waits for 2a and 10a.
- **10c. The map of virtual complexes of a shrinking.**
   `Shrinking.deformationEmbedding`, `virtualComplexShrinking` with its
   absolute form, and `virtualComplexShrinking_comp_globalTrace`, whose
   coefficients are orientation lines of the obstruction spaces only.
   Waits for 10a.
- **10. The orientation sheaf of a shrinking.**
   `virtualOrientationSheafShrinkingIso`. Waits for 3, 10a and 10b.
- **11. Properties of the class.** `VirtualClass/Properties.lean`. Waits for 7,
    8, 9, 10 and 10c.
- **12. The half-space implicit function theorem.** `HalfSpace.lean`. Waits
    for nothing.
- **13. The atlas of a section.** `ZeroSet/Atlas.lean`. Waits for 12 and 2a,
    for `isLocallyOrientable_of_subsingleton`.
- **14. The class of a zero set.** `ZeroSet/EulerClass.lean`. Waits for 11 and
    13.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on
  moduli spaces of pseudo-holomorphic curves*, Geom. Topol. 20 (2016),
  779–1034][Pardon2016], arXiv:1309.2370.
