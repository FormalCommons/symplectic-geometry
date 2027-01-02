# Stratified virtual complexes

This is the detailed design of part 69 of `DESIGN.md`, *Stratified virtual
complexes*. It covers two items of #17329: *Implicit atlas with cell-like
stratification* (`M6EWJ`, statement `6DN98@1`) and *Stratified virtual
cochain complexes* (`AP31C`, statement `QHR06@1`). Both follow Pardon
[Pardon2016], §6: Definitions 6.1.1, 6.1.2 and 6.1.6, Lemma 6.1.5, Example
6.2.1, Definition 6.2.2, Proposition 6.2.3, and Definitions 6.3.1 and 6.3.2.

All names below are in the namespace `SymplecticGeometry` unless they are
written with another one. Paths of new files are under `SymplecticGeometry/`;
Tau Ceti paths are relative to `.lake/packages/TauCeti/TauCeti/`, at
`ee9a02b7a01f`, the version pinned when this file was written. Coefficients, gradings and implicit atlases follow
*Virtual techniques and Floer cohomology* in `DESIGN.md`: a commutative ring
`k` (the plan's $R$) with Tau Ceti's hypothesis `hΓ` that the orders of the
isotropy groups are units, `CochainComplex (ModuleCat k) ℤ`, and Tau Ceti's
atlases, virtual complexes and index sets as they are. A *finite atlas* of the
items is read as a finite set `B : Finset A` of indices of Tau Ceti's atlas,
the index set of all of Tau Ceti's virtual complexes; a finite index type with
`B = Finset.univ` is the plan's case.

## What exists, and what the part adds

Tau Ceti has most of the first item, and the inputs of the second.

- **Stratifications.** `TauCeti.IsStratification` (closed strata
  $X^{\le s}$ closed), `TauCeti.IsStratification.isClosed_preimage` and
  `isStratification_iff_continuous` for a finite poset, pullbacks, products
  and restrictions to lower sets (`Topology/Stratification/CellLike.lean`).
  The boundary faces are a `LowerSet S`.
- **Cell-like stratifications.** `TauCeti.IsManifoldBoundaryPair`,
  `TauCeti.IsCellLikeOn`, `TauCeti.IsCellLike`, with products
  (`IsCellLike.prodMap`), the corner model `TauCeti.isCellLike_support_pi_nnreal`
  (`Topology/Stratification/Orthant.lean`) and the interval
  `TauCeti.isCellLike_unitIntervalStratum`.
- **Pardon's Lemma 6.1.5.** In `Topology/Stratification/Dimension.lean`:
  `TauCeti.IsCellLikeOn.dim_lt_of_lt`, `dim_le_of_isManifoldBoundaryPair`,
  `isOpen_domRestrict_preimage_singleton`, `notMem_of_dim_eq`, and the
  counts of the strata above a face of codimension one,
  `TauCeti.IsCellLikeOn.ncard_Ioi_eq_one` (on the boundary) and
  `ncard_Ioi_eq_two` (in the interior).
- **Conditions 1 and 2 of the atlas.**
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`
  (`Topology/ImplicitAtlas/CellLike/Basic.lean`): invariant stratifications
  of the thickenings with `∂X_I = σ_I⁻¹(∂S)` (`boundary_eq_preimage`), the
  compatibility with the footprint maps (`stratum_footprintMap`), the
  cell-like regular loci (`isCellLikeOn_regLocus`) and the cell-like local
  product models (`exists_openPartialHomeomorph_stratum`). The base
  stratification is `baseStratum`. The restriction to a closed stratum
  $(X^{\le s},X^{<s})$ is `restrictAtlas`, cell-like stratified by
  `restrictCellLikeStratification`. Products are
  `CellLikeStratification.prod` (`CellLike/Prod.lean`).
- **Virtual complexes.** `TauCeti.ImplicitAtlas.Core.virtualComplex` (the
  relative complex $C^\bullet_{\rm vir}(-\,\mathrm{rel}\,\partial;B)$),
  `TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplex` (the absolute
  one, as the flag total of the partial cones) with
  `virtualComplexToAbsolute`, the inclusion along a subthickening
  `TauCeti.ImplicitAtlas.Core.virtualComplexInclusion`
  (`VirtualComplex/Restrict.lean`), the reindexing along the virtual
  dimension `virtualComplexReindexIso`, the boundary chain maps
  `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualDiagramι`
  (`Boundary/PartialComplex.lean`), the global trace `globalTrace`, and
  `isHomotopyKSheaf_virtualComplex`.
- **Products.** The product atlas `TauCeti.ImplicitAtlasWithBoundary.prod`
  (`Boundary/Prod.lean`), its deformation spaces
  `deformationSpaceProdHomeomorph` (`DeformationSpace/Prod.lean`), and the
  shuffle product of the partial complexes
  `TauCeti.ImplicitAtlas.Core.partialVirtualShuffle`
  (`PartialComplex/Prod.lean`).
- **Homotopy K-sheaves.** `TopCat.KPresheaf.isHomotopyKSheaf_totalComplex`
  (Pardon's Lemma A.2.11, `Topology/Sheaves/KSheaf/Total.lean`),
  `TopCat.KPresheaf.IsHomotopyKSheaf.pushforward` (Lemma A.3.3),
  `TopCat.KPresheaf.forall_quasiIso_app_iff_forall_quasiIso_app_singleton`
  (Corollary A.4.19) and `TopCat.KPresheaf.quasiIso_app_of_isPure`
  (`Topology/Sheaves/KSheaf/QuasiIso.lean`).
- **Chains.** Multiplication of singular chains by a locally constant
  function (`AlgebraicTopology/Singular/LocallyConstant.lean`, for values in
  `ℕ`), and the boundary orientation of a manifold with collared boundary
  (`AlgebraicTopology/Singular/LocalHomology/Boundary/Orientation.lean`).

Tau Ceti does not have: the orientation data of the strata and condition 3
of the atlas; the cell-like stratification of the boundary atlas; the
stratified virtual complex; the absolute virtual complex as a mapping cone of
totals; the map to the absolute complex and its quasi-isomorphism; and the
product of virtual complexes, which it has only on partial complexes. The
part adds these.

## Decisions

- **The first item is Tau Ceti's structure with orientation data.** The
  library defines no second cell-like stratified atlas. Conditions 1 and 2
  and the restriction to closed strata are Tau Ceti's. The library adds a
  structure `CellLikeStratification.Orientation` over Tau Ceti's, with the
  lines $\mathfrak o_s$, the coboundary maps and condition 3, and the
  restriction of a stratified atlas to its boundary. The item's milestone
  line goes on `Orientation`, `boundaryStratification`,
  `stratifiedVirtualComplex` and `virtualComplexProd`, each naming the part
  of the item it states.
- **Stratifications agree with the plan's for finite posets.** The plan asks
  for the upper preimages $X^{\ge s}$ to be open; Tau Ceti asks for the
  closed strata $X^{\le s}$ to be closed. For a finite poset these agree,
  and `TauCeti.isStratification_iff_isOpen_preimage_Ici`, in
  `Topology/Stratification/CellLike.lean`, says so. For an
  infinite poset Tau Ceti's condition is the weaker one; the plan's atlases
  have finite posets, and `ERRATA.md` records the difference.
- **The lines are ungraded.** A line $\mathfrak o_s$ is a free `ℤ`-module of
  rank one (`Module.Invertible ℤ`, so `Module.Free ℤ` and `Module.finrank ℤ = 1`), with no parity; the
  coboundaries are linear isomorphisms. The plan, like Pardon, gives the
  lines parities and odd coboundaries; it writes no sign in the differential
  of the stratified complex, but its odd coboundaries give Pardon's.
  Pardon's convention, with odd
  coboundaries and a Koszul sign on the stratum maps, and the total complex
  of Mathlib and Tau Ceti (`CategoryTheory.Functor.totalComplex`, with
  `ComplexShape.ε₂`), which the design uses, differ by a sign that depends
  only on $\dim s$ and the degree $q$ of a cochain of the piece of $s$. Such
  a change of sign is an isomorphism of complexes, so the quasi-isomorphism
  does not depend on the choice. With the columns built as Mathlib's shifts,
  Pardon's stratum terms are $(-1)^{\dim s}$ times the library's stratum
  maps, and the isomorphism multiplies the piece of $s$ by
  $(-1)^{\dim s(\dim s-1)/2}$ (`stratifiedVirtualComplexIsoKoszul`).
  `ERRATA.md` records this convention.
- **Condition 3 is stated on orientation sheaves.** Pardon states condition 3
  with isomorphisms of sheaves, and the library's orientation sheaves of
  manifolds with boundary
  (`AlgebraicTopology/Singular/LocalHomology/OrientationSheaf/Basic.lean`)
  and the virtual orientation sheaf
  (`Topology/ImplicitAtlas/VirtualOrientationSheaf.lean`) are sheaves of
  `k`-modules (`TopCat.Sheaf`), so `normalIso` is an isomorphism of sheaves
  of `k`-modules, not of K-sheaves. `Orientation` takes the commutative ring
  `k` of the virtual complexes as a parameter. Since `sheafCompose` needs a
  functor that preserves limits, the line enters as `ihom`, as the chart
  sheaves twist by $\mathfrak o(E_I)^\vee$ (`regZeroSetSliceNormalOrientationIso`):
  `normalIso I s` is an isomorphism from
  $\mathrm{Hom}(k\otimes\mathfrak o_s,\,j^*\mathfrak o_{X_I^{\rm reg}})$,
  for the inclusion $j$ of $(X_I^{\rm reg})^{\le s}$, to
  $\mathfrak o_{(X_I^{\rm reg})^{\le s}}$. Since $k\otimes\mathfrak o_s$ is
  free of rank one, such isomorphisms correspond to Pardon's
  $\mathfrak o_{(X_I^{\rm reg})^{\le s}}\otimes\mathfrak o_s\cong
  j^*\mathfrak o_{X_I^{\rm reg}}$.
- **The closed strata of the regular loci are charted by choice.** Write
  $Y_I^s=(X_I^{\rm reg})^{\le s}$, the set `σ.regStratumIic I s` of points of
  `𝒜.regLocus I` whose stratum is at most `s`, and $\partial Y_I^s$ for
  `σ.regStratumIio I s`. By `isCellLikeOn_regLocus`, read in the subspace
  $X_I^{\rm reg}$ (`TauCeti.IsManifoldBoundaryPair.preimage_subtypeVal`),
  $(Y_I^s,\partial Y_I^s)$ is a `TauCeti.IsManifoldBoundaryPair` of
  dimension $\dim s+m_I$, $m_I=\sum_{\alpha\in I}\dim E_\alpha$
  (`isManifoldBoundaryPair_regStratumIic`). A manifold with boundary
  `h : IsManifoldBoundaryPair Y B n`, in a space of universe `Type w`, gets
  charts by choice: `TauCeti.IsManifoldBoundaryPair.chartedSpace h`, a
  `ChartedSpace (HalfSpaceOrSelf.{w} n.toNat) Y` to be used as a local
  instance, built from the charts of `h` as `regLocusChartedSpace` is built
  from those of the atlas, so that dimension zero and an empty boundary
  need no case of their own; an empty `Y` gets the empty atlas. Its
  manifold interior is the set of points not in `B`
  (`interior_chartedSpace`), and its manifold boundary the set of points in
  `B` (`boundary_chartedSpace`). The orientation sheaf of `Y` is
  `TauCeti.IsManifoldBoundaryPair.orientationSheaf k h`, the library's
  `orientationSheaf` for these charts and `modelWithCornersHalfSpaceOrSelf`.
  It does not depend on the choice: any charted structure on `Y` on a model
  of dimension `n` whose manifold interior is the complement of `B` gives
  the same sheaf (`TauCeti.IsManifoldBoundaryPair.orientationSheaf_eq_of_finrank_eq_of_interior_eq`, from
  `orientationSheaf_eq_of_finrank_eq_of_interior_eq`). This compares it with
  the sheaves of `regLocusChartedSpace` and of the slice charts below. No
  orientation sheaf without charts is defined.
- **The boundary map of condition 3.** For `h` as above and `n ≥ 1`, the
  charts read `Y` on the half-space of `halfSpaceFunctionalOrZero`
  (`modelWithCornersHalfSpaceOrSelf_succ`), whose manifold boundary is `B`,
  so the library's `orientationSheafBoundaryIso` applies. The manifold
  boundary of `Y` is homeomorphic to `B` (`boundary_chartedSpace`), and the
  transport `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along this
  homeomorphism, from the charts on `ker f` to the charts
  `h.boundary.chartedSpace` of `B`, both of dimension `n - 1`, moves its
  target to `h.boundary.orientationSheaf k`. This is
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso h`, from the
  inverse image of `h.orientationSheaf k` along `Set.inclusion h.subset` to
  the orientation sheaf of `B`; for `n ≤ 0`, `B` is empty and the
  isomorphism is the one between sheaves on the empty space. For $s<t$
  with $\dim t=\dim s+1$, $Y_I^s$ lies in $\partial Y_I^t$, a manifold of
  the same dimension $\dim s+m_I$ with empty boundary, in which the interior
  $Y_I^s\setminus\partial Y_I^s$ is open
  (`TauCeti.IsManifoldBoundaryPair.isOpen_preimage_diff`). A manifold `(Y, B)` of
  dimension `n` inside a manifold `N` of dimension `n` without boundary,
  with `Y ∖ B` open in `N`, has a restriction map
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` from the
  inverse image of the orientation sheaf of `N` to that of `Y`: the unit of
  the adjunction for the inclusion `ι` of the manifold interior `Y ∖ B` into
  `Y`, followed by `ι_*` of the comparison of the inverse image along the
  open embedding `Y ∖ B → N` with the orientation sheaf of `Y ∖ B` (by
  `orientationSheafPullbackIsoOfIsLocalHomeomorph`), which lands in the
  orientation sheaf of `Y` as `orientationSheaf_def` writes it.
  At points of `Y ∖ B` it is an isomorphism on stalks. The boundary map of
  Pardon's square on $Y_I^s$ is `σ.regStratumBoundaryMap I k hst hdim`: read
  through the factorization of $Y_I^s\to Y_I^t$ by $\partial Y_I^t$, the
  inverse image along $Y_I^s\to\partial Y_I^t$ of
  `orientationSheafBoundaryIso` of $Y_I^t$, followed by
  `orientationSheafRestrictMap`. `normalIso_coboundary` says that
  `normalIso I s` is $(-1)^{m_I}$ times the composite of `ihom` of the coboundary
  (identifying the sources over $k\otimes\mathfrak o_s$ and
  $k\otimes\mathfrak o_t$), the inverse image of `normalIso I t` along
  $Y_I^s\to Y_I^t$, and `regStratumBoundaryMap I k hst hdim`; so only the boundary
  map, not its inverse, enters the statement.
- **Condition 3 is `Γ_I`-equivariant.** `Γ_I` maps each $Y_I^s$ to itself,
  as the stratification of $X_I$ is invariant. `normalIso_isHom` asks
  `normalIso I s` to be a morphism of equivariant sheaves
  (`SymplecticGeometry.EquivariantStructure.IsHom`): from the restriction
  to $Y_I^s$ of `regLocusOrientationSheafEquivariantStructure`, twisted
  (`EquivariantStructure.twist`) by $k\otimes\mathfrak o_s$ with the
  trivial action, to `orientationSheafEquivariantStructure` of $Y_I^s$
  for the restricted action. Pardon's Definition 6.1.6 does not say this,
  but his proof of Proposition 6.2.3 passes condition 3 to the quotients
  by $\Gamma_I$, and his Definition 4.1.3 asks the same of the
  isomorphisms of the virtual orientation sheaf. Without it, the signs of
  the top strata below need not be invariant, and `normalIso` need not
  induce a map of virtual orientation sheaves.
- **Compatibility with the footprint maps.** The footprint map $\psi_{IJ}$
  is defined on the zero set of $s_{J\setminus I}$ in $X_J$; on the regular
  part it is the local homeomorphism `regLocusSliceFootprint h` from the
  slice $C_{IJ}$ = `regLocusSlice h` of $X_J^{\rm reg}$ to
  $X_I^{\rm reg}$. By `stratum_footprintMap` it maps $C_{IJ}\cap Y_J^s$
  into $Y_I^s$, and $C_{IJ}\cap Y_J^s$ is the preimage of $Y_I^s$, so it
  restricts to a local homeomorphism
  `regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)`. By
  condition 2 (`exists_openPartialHomeomorph_stratum`, read through Tau
  Ceti's `TauCeti.IsManifoldBoundaryPair.exists_openPartialHomeomorph_prod`),
  $s_{J\setminus I}$ is a normal coordinate of $C_{IJ}\cap Y_J^s$ in
  $Y_J^s$ for the charts of `isManifoldBoundaryPair_regStratumIic`
  (`σ.isNormalCoordinate_regStratumSlice`), whose normal slice charts are
  the cell-like local product charts. As `regLocusSliceNormalOrientationIso`
  does for $X_J^{\rm reg}$, the slice isomorphism
  `IsNormalCoordinate.sliceOrientationSheafIso` and
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` then give
  `σ.regStratumSliceNormalOrientationIso h s`, from
  $\mathrm{Hom}(k\otimes\mathfrak o(E_{J\setminus I}),-)$ of the inverse
  image of $\mathfrak o_{Y_J^s}$ to the inverse image along $\psi_{IJ}$ of
  $\mathfrak o_{Y_I^s}$. `normalIso_footprintMap` says that on
  $C_{IJ}\cap Y_J^s$ the inverse image of `normalIso J s` corresponds to
  the inverse image along $\psi_{IJ}$ of `normalIso I s` under these two
  slice isomorphisms, the one of $X^{\rm reg}$ restricted to
  $C_{IJ}\cap Y_J^s$ and the one of the closed strata, with the twists by
  $k\otimes\mathfrak o_s$ and $k\otimes\mathfrak o(E_{J\setminus I})$ moved
  past each other by the swap of `ihom`s.
- **The stratified complex is a total complex.** For a finite poset `S`, the
  pieces $C^\bullet_{\rm vir}(K\cap X^{\le s}\,\mathrm{rel}\,\partial;B)\otimes
  \mathfrak o_s$ are the pushforwards along the closed embedding
  $X^{\le s}\to X$ (`TopCat.KPresheaf.pushforward`) of the virtual complex of
  `σ.restrictAtlas s`, tensored with `k ⊗[ℤ] o_s`. Their sums over the
  strata of each dimension are the columns of a K-presheaf of double
  complexes indexed by $\dim s$, with the stratum maps as horizontal
  differential, and the stratified complex is its total complex. So it is a
  homotopy K-sheaf by Tau Ceti's Lemma A.2.11, with no filtration argument of
  its own.
- **The stratum maps.** For $\dim t=\dim s+1$ and $s<t$, the closed stratum
  $X^{\le s}$ lies in the boundary $X^{<t}$ of $X^{\le t}$, and the
  thickenings $X_I^{\le s}$ form a subthickening of the boundary atlas of
  `σ.restrictAtlas t`. The map of degree one is
  `virtualComplexBoundaryIicInclusion`, the pushforward form of
  `virtualComplexInclusion` for that subthickening, followed by the boundary
  chain map `boundaryPartialVirtualDiagramι` on totals and the reindexing
  `virtualComplexReindexIso` from virtual dimension $\dim t-1$ to $\dim t$,
  tensored with the coboundary. Its square vanishes by Tau Ceti's
  `ncard_Ioi_eq_two`, applied on the boundary of $X^{\le u}$ when
  $\dim u=\dim s+2$, and by condition 3, as in Pardon.
- **The absolute complex is a mapping cone.** The map of the second item
  takes values in Tau Ceti's `absoluteVirtualComplex`, the flag total of the
  partial cones. The part first identifies it with the mapping cone of the
  boundary chain map on flag totals (`absoluteVirtualComplexIsoMappingCone`);
  the map is then a sum of components into the two summands of the cone. Its
  components are not chain maps one by one; only the sum is, by Pardon's
  Lemma 6.1.5 (`ncard_Ioi_eq_one`, `ncard_Ioi_eq_two`). If *Virtual
  fundamental class* adds this cone identification first, for its boundary
  sequence, the part uses that one instead.
- **Top strata carry locally constant signs.** For $\dim t=d$, and for
  $t\in\partial S$ with $\dim t=d-1$, condition 3 identifies
  $k\otimes\mathfrak o_t$ with $k$ only locally. `normalIso` is an
  isomorphism of sheaves of $k$-modules, and multiplying all of it by a unit
  of $k$ keeps every field of `Orientation`, so these identifications are
  $k$-linear and need not come from isomorphisms $\mathfrak o_t\cong\mathbb Z$:
  for a generator of $\mathfrak o_t$ they give a locally constant function
  with values in the units of $k$, not a sign $\pm1$. The part transports
  this identification to a locally constant `k`-valued function on the
  deformation spaces of `σ.restrictAtlas t`, invariant by
  `normalIso_isHom`, using the compatibility of condition 3 with the
  footprint maps, and the component of the map multiplies each singular
  simplex by its value; a simplex is connected, so this commutes with the
  boundary. Asking `normalIso` to be defined over `ℤ` and extending scalars
  would give signs $\pm1$, but the virtual orientation sheaf and the
  orientation sheaves are sheaves of $k$-modules, and condition 3 enters
  the quasi-isomorphism only through them. This extends Tau Ceti's `ℕ`-valued multiplication of
  `AlgebraicTopology/Singular/LocallyConstant.lean` to `k`-valued functions;
  if Tau Ceti's statement generalizes, the generalization is a public lemma
  in the same namespace, not a copy.
- **The local argument is separate.** Pardon's Example 6.2.1, the stratified
  chains of a manifold with a cell-like stratification, their local homology
  at a point and the cycle built stratum by stratum, is a file of its own
  about manifolds, with no atlas. The quasi-isomorphism then reduces to it
  through the local description of the virtual complexes that *Virtual
  fundamental class* proves in `PartialComplex/Local.lean`, the input that
  Pardon's proof of Proposition 6.2.3 takes from §4.
- **Products live with the virtual complexes.** The product of virtual
  complexes is about Tau Ceti's atlases, with no stratification, so it is in
  `Topology/ImplicitAtlas/VirtualComplex/Prod.lean`, in the namespace
  `TauCeti.ImplicitAtlas.Core`. It is the product of flag totals of
  *Homotopy K-sheaves* (`Algebra/Homology/OrderedCech/IntervalDiagram/Product/Basic.lean`)
  applied to a product of the partial complexes. Its associativity compares
  the product atlases $(A_1\sqcup A_2)\sqcup A_3$ and
  $A_1\sqcup(A_2\sqcup A_3)$. These live on $(X_1\times X_2)\times X_3$
  and $X_1\times(X_2\times X_3)$, while Tau Ceti's relabelling
  (`TauCeti.ImplicitAtlas.relabel`) and `TauCeti.ImplicitAtlas.Core.Iso` keep
  the base space fixed, and Tau Ceti has no transport of an atlas along a
  homeomorphism of its base. So the first atlas is transported to
  $X_1\times(X_2\times X_3)$ along `Homeomorph.prodAssoc`, by composing its
  `baseHomeomorph` with it (`TauCeti.ImplicitAtlas.transportBase`); its
  virtual complexes are the pullback of the original ones along the inverse
  homeomorphism (`TopCat.KPresheaf.pullback`). The transported atlas is then
  compared with the second through `relabel` along `Equiv.sumAssoc` and
  `Core.Iso`. Its compatibility with enlarging the
  atlas uses the comparison $C^\bullet_{\rm vir}(-;B)\to
  C^\bullet_{\rm vir}(-;B')$ for $B\subseteq B'$, which *Virtual fundamental
  class* needs for the independence of the virtual class and builds there.
- **The product is built for indexed chains with a product.** *Flow
  category diagrams* (part 70) takes the product maps of its augmented
  complexes from this product, and its vertex complexes are the
  `virtualComplexWith` of part 68's `IndexedChains` for the chains of a
  `FlowChainModel` of part 71 (its Decisions 8 and 9), not Tau Ceti's
  singular ones. So the product is built once on part 68's abstraction,
  as the enlargement map `virtualComplexEnlargeAt` is, and adds no second
  chain abstraction. For `F₁ : IndexedChains k A₁`,
  `F₂ : IndexedChains k A₂` and `F : IndexedChains k (A₁ ⊕ A₂)`, a
  structure `IndexedChains.Product F₁ F₂ F` gives, for finite `S₁` and
  `S₂`, a chain map from `F₁.chains S₁ L P ⊗ F₂.chains S₂ L' Q` to
  `F.chains (S₁.disjSum S₂) (L ⊗ L') (P × Q)`, natural in `L`, `L'`,
  `P` and `Q`, and its compatibility with `cross` at a new index of
  either factor: up to the associators of the products of pairs and of
  modules at an index of the second, and also the symmetry that moves the
  new singular chain past the chains of the second factor, with its Koszul
  sign, at an index of the first.
  Naturality in `P` and `Q` makes it equivariant for the diagonal actions,
  so it descends to the invariant chains of the partial complexes. Its
  associativity is a predicate `IndexedChains.Product.IsAssoc` on the four
  products of a triple, with `F` on $A_1\sqcup(A_2\sqcup A_3)$ read on
  $(A_1\sqcup A_2)\sqcup A_3$ through `IndexedChains.comap` along
  `Equiv.sumAssoc`. The singular instance `IndexedChains.Product.singular`
  uses `TopCat.shufflePair`; its compatibility with `cross` and its
  associativity are the chain-level associativity of the shuffle map
  (#17530), with `TopCat.tensorBraiding_hom_comp_shufflePair` for the
  symmetry; part 70 builds the instance
  for its chain models, whose products are strictly associative by
  Decision 3 of `design/circle-implicit-atlases.md`. The milestone's
  `virtualComplexProd` keeps Tau Ceti's singular complexes and
  `partialVirtualShuffle`, and `virtualComplexProdWith_singular` says
  that `virtualComplexWithSingularIso` carries the general product of the
  singular instance to it, as `virtualComplexEnlarge_insert` does for the
  enlargement.

## Files

Under `Topology/ImplicitAtlas/`:

- `CellLike/Orientation/Basic.lean`. The structure
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation`
  over a commutative ring `k`,
  with fields `line : S → ModuleCat ℤ`, `invertible_line`,
  `coboundary` (for `s < t` with `dim t = dim s + 1`, an isomorphism
  `line s ≅ line t`), `normalIso` (for each `I` and `s`, the isomorphism of
  sheaves of `k`-modules of condition 3 on `σ.regStratumIic I s`, in the
  `ihom` form of *Decisions*),
  `normalIso_isHom` (its `Γ_I`-equivariance),
  `normalIso_footprintMap` (its compatibility with $\psi_{IJ}$, through
  `regStratumSliceNormalOrientationIso`) and
  `normalIso_coboundary` (the square with `regStratumBoundaryMap`); `@[ext]`.
  Its restriction to a closed stratum, `Orientation.restrict s`, with lines
  `line t ⊗ (line s)^∨` for `σ.restrictCellLikeStratification s`, is in
  `CellLike/Restrict/NormalIsoFootprint.lean`.
- `CellLike/UnitInterval.lean`. The orientation data of Tau Ceti's interval atlas
  `TauCeti.ImplicitAtlasWithBoundary.unitIntervalCellLikeStratification`, as
  the example of the structure.
- `Geometry/Manifold/Instances/ManifoldBoundaryPair.lean`, outside this
  folder. `TauCeti.IsManifoldBoundaryPair.chartedSpace h`, the charts on `Y`
  modelled on `HalfSpaceOrSelf n.toNat` that *Decisions* describes, with
  `interior_chartedSpace` and `boundary_chartedSpace`. No atlas here.
- `AlgebraicTopology/Singular/LocalHomology/OrientationSheaf/ManifoldBoundaryPair/Basic.lean`,
  outside this folder. `TauCeti.IsManifoldBoundaryPair.orientationSheaf k h`
  with `orientationSheaf_def`; `TauCeti.IsManifoldBoundaryPair.orientationSheaf_eq_of_finrank_eq_of_interior_eq`
  (any charts on a model of dimension `n` with interior the complement of
  `B` give the same sheaf); `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso h`,
  from the library's `orientationSheafBoundaryIso`; and
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` for `(Y, B)`
  of dimension `n` inside a manifold of dimension `n` without boundary,
  with `Y ∖ B` open in it, and its stalks at the points of `Y ∖ B`. No
  atlas here.
- `CellLike/ClosedStratum/Basic.lean`. In the namespace
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`: the closed
  strata of the regular loci `σ.regStratumIic I s` and their boundaries
  `σ.regStratumIio I s`, as sets of `𝒜.regLocus I`, with
  `mem_regStratumIic_iff` and `mem_regStratumIio_iff`;
  `isManifoldBoundaryPair_regStratumIic` (dimension
  `dim s + ∑ α ∈ I, finrank ℝ (E α)`); for `s < t` with
  `dim t = dim s + 1`, `regStratumIic_subset_regStratumIio`,
  `isOpen_regStratumIic_diff_regStratumIio` (the interior of the closed
  stratum of `s` is open in the boundary of that of `t`) and
  `regStratumBoundaryMap I k hst hdim`, the boundary map of Pardon's square.
- `CellLike/SliceOrientation/Basic.lean`. For `h : I ⊆ J`:
  `σ.regStratumIic J s ↓∩ regLocusSlice h`, the part of `regLocusSlice h` in
  `σ.regStratumIic J s`, the preimage of `σ.regStratumIic I s` under
  `regLocusSliceFootprint h`; the local homeomorphism
  `regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)`
  (defined in `NormalCoordinate.lean`) onto an open part of
  `σ.regStratumIic I s`; `σ.isNormalCoordinate_regStratumSlice`; and
  `σ.regStratumSliceNormalOrientationIso h s`, the closed-stratum analogue
  of `regLocusSliceNormalOrientationIso`.
- `CellLike/Boundary/Basic.lean`. `CellLikeStratification.boundaryStratification`:
  the cell-like stratification of `𝒜.boundaryAtlas` by the boundary faces
  `∂S`, with empty boundary faces; with `coe_stratum_boundaryStratification`
  and `coe_baseStratum_boundaryStratification`. `Orientation.boundary`, its
  orientation data with lines `line s ⊗ o_ℝ`, here `line s` since the
  lines are ungraded, is in `CellLike/Boundary/Orientation.lean`.
- `CellLike/Complex/`. In `Basic.lean`, `stratumVirtualComplex o hΓ B s` (the
  pushforward to `X` of the virtual complex of `σ.restrictAtlas s`, tensored
  with the line), `stratumVirtualComplexMap` for $s<t$, $\dim t=\dim s+1$,
  and `stratumVirtualComplexMap_comp` (the vanishing of the square); in
  `Double.lean`, the double complex `stratifiedVirtualDoubleComplex`; in
  `Total.lean`, `stratifiedVirtualComplex` (its
  total) with `stratifiedVirtualComplexXIso` (its degree $q$ is the sum
  over `s` of the degree-$q$ pieces), and
  `isHomotopyKSheaf_stratifiedVirtualComplex`.
- `CellLike/Sign.lean`. The locally constant identifications of the top
  lines on the deformation spaces, `deformationTopLineSign`, with its compatibility with
  the comparison maps and the restrictions in `K`; the multiplication of
  invariant chains by a locally constant `k`-valued function, as a chain
  map, at its natural generality in the namespace of Tau Ceti's file.
- `VirtualComplex/Cone.lean`. `TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplexIsoMappingCone`:
  the absolute virtual complex is the mapping cone of the boundary chain map
  of flag totals, with the compatibility of `virtualComplexToAbsolute` with
  the inclusion of the cone.
- `CellLike/Map.lean`. `stratifiedVirtualComplexToAbsolute`, the map of
  K-presheaves of the second item, with `stratifiedVirtualComplexToAbsolute_app_f`
  (its components: the top strata into the relative summand, the boundary
  strata of dimension $d-1$ into the boundary summand, zero elsewhere).
- `AlgebraicTopology/Singular/StratifiedChains/Basic.lean`, outside this folder. For a
  manifold with boundary carrying a cell-like
  stratification by a finite poset: the stratified relative chains at a point
  (Pardon's Example 6.2.1) and their map to the relative chains. That this map
  is a quasi-isomorphism, and the cycle built stratum by stratum
  (`exists_stratifiedCycle`), whose image generates the local homology, are in
  `StratifiedChains/Cycle.lean`. No atlas here.
- `CellLike/QuasiIso.lean`. The main results below.
- `VirtualComplex/Prod.lean`. `IndexedChains.Product F₁ F₂ F`, with its
  `@[ext]`, and `IndexedChains.Product.singular`, as *Decisions* says.
  For a product `P`, compact $K_1\subseteq X_1$, $K_2\subseteq X_2$ and
  finite $B\subseteq A_1\sqcup A_2$, with $B_1$ and $B_2$ its preimages
  under the two inclusions, so that $B$ is `B₁.disjSum B₂`:
  `TauCeti.ImplicitAtlas.Core.virtualComplexProdWith P`, the chain map
  $C^\bullet_{\rm vir}(K_1;B_1)\otimes C^\bullet_{\rm vir}(K_2;B_2)\to
  C^\bullet_{\rm vir}(K_1\times K_2;B)$ of the relative complexes
  `virtualComplexWith` of `F₁`, `F₂` and `F` of the product atlas,
  natural in $K_1$ and $K_2$ (`virtualComplexProdWith_naturality`);
  `virtualComplexProdWith_globalTraceWith` (with the product `P` on the
  obstruction side). The singular case:
  `TauCeti.ImplicitAtlas.Core.virtualComplexProd`, the same map for Tau
  Ceti's complexes, from `partialVirtualShuffle`, with
  `virtualComplexProd_naturality`, `virtualComplexProd_globalTrace` (with
  the product of the global traces) and `virtualComplexProdWith_singular`.
- `VirtualComplex/ProdAssoc.lean`. `TauCeti.ImplicitAtlas.transportBase`,
  the transport of an atlas along a homeomorphism of its base, with its
  virtual complexes as a pullback, for any `IndexedChains`;
  `IndexedChains.comap` along an equivalence of index types, with the
  isomorphism of the virtual complexes of a relabelled atlas with those of
  the comap; `IndexedChains.Product.IsAssoc` and
  `IndexedChains.Product.singular_isAssoc`;
  `virtualComplexProdWith_assoc` for products that satisfy `IsAssoc`;
  `virtualComplexProdWith_enlargeAt`, for $\alpha\notin B_1$ or
  $\alpha\notin B_2$: the product commutes with part 68's
  `virtualComplexEnlargeAt` at `Sum.inl α` or `Sum.inr α`, up to the
  symmetry and sign of the compatibility of `P` with `cross`; and, for Tau
  Ceti's complexes, `virtualComplexProd_assoc` and
  `virtualComplexProd_enlarge`, the latter for part 68's
  `virtualComplexEnlarge` along $B_1\subseteq B_1'$ and $B_2\subseteq B_2'$.

## Main results

In the namespace `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`,
for `σ` with orientation data `o`, `X` compact Hausdorff, `S` finite,
virtual dimension `d`, a finite `B` and units `hΓ`:

- `quasiIso_stratifiedVirtualComplexToAbsolute_app`: for every compact
  `K ⊆ X`, `(σ.stratifiedVirtualComplexToAbsolute o k hΓ B).app K` is a
  quasi-isomorphism, for an atlas that is locally orientable in the sense of
  *Virtual fundamental class* (`2JTFD`, `TRYF2@1`). Milestone: *Stratified
  virtual cochain complexes* (`AP31C`, `QHR06@1`), the quasi-isomorphism.
- `isPure_stratifiedVirtualComplex` and
  `stratifiedVirtualComplexHomologyIso`: the stratified complex is a pure
  homotopy K-sheaf (`TopCat.KPresheaf.IsPure`) and its degree-zero cohomology
  is the virtual orientation sheaf $\mathfrak o_X$ of *Virtual fundamental
  class*, through the map above. Same milestone, the purity.
- `stratifiedVirtualComplexHomologyIso_restrict`: on a closed stratum
  $X^{\le s}$ the isomorphism with $\mathfrak o_X$ is carried, by the
  restriction to the piece of `s`, to the isomorphism
  $\mathfrak o_X|_{X^{\le s}}\cong\mathfrak o_{X^{\le s}}\otimes\mathfrak o_s$
  that `normalIso` induces on the virtual orientation sheaves. Same
  milestone, the closed strata; this is the commuting diagram of Pardon's
  Proposition 6.2.3.
- `Orientation`, `boundaryStratification`, `stratifiedVirtualComplex` and
  `virtualComplexProd` each end their docstring with the line Milestone:
  *Implicit atlas with cell-like stratification* (`M6EWJ`, `6DN98@1`),
  naming the part of the definition they give. Tau Ceti's
  `CellLikeStratification`, `restrictAtlas` and
  `CellLikeStratification.prod` give the rest.

## What the part uses

- *Virtual fundamental class*: from
  `AlgebraicTopology/Singular/LocalHomology/OrientationSheaf/Basic.lean`, the
  orientation sheaves of manifolds with boundary; from
  `Topology/ImplicitAtlas/VirtualOrientationSheaf.lean`, the virtual orientation
  sheaf, with local orientability for atlases with boundary over `k`; from
  `VirtualCohomology.lean`, the purity of the virtual complexes and the
  isomorphism of their degree-zero cohomology with $\mathfrak o_X$; from
  `PartialComplex/Local.lean`, the local description of the partial
  complexes at a point; `IndexedChains`, its virtual complexes and
  `virtualComplexWithSingularIso` (`VirtualComplex/Chains.lean`), for
  `VirtualComplex/Prod.lean` and `VirtualComplex/ProdAssoc.lean`; and the
  enlargement maps `virtualComplexEnlargeAt` and `virtualComplexEnlarge`
  (`VirtualComplex/Enlarge.lean`), for `VirtualComplex/ProdAssoc.lean`
  only.
- Part 68 and *Virtual fundamental class*, for the closed strata: the
  model `HalfSpaceOrSelf` and `regLocusChartedSpace`; `orientationSheafBoundaryIso`
  (`AlgebraicTopology/Singular/LocalHomology/Boundary/OrientationSheaf/Basic.lean`);
  `orientationSheaf_eq_of_finrank_eq_of_interior_eq`;
  `orientationSheafPullbackIsoOfIsLocalHomeomorph`;
  `IsNormalCoordinate.sliceOrientationSheafIso`; and `regLocusSlice`,
  `regLocusSliceFootprint` and `regLocusSliceNormalOrientationIso`
  (`Topology/ImplicitAtlas/NormalCoordinate.lean` and
  `Topology/ImplicitAtlas/SliceNormalOrientation/Basic.lean`). All are on
  `main`.
- *Homotopy K-sheaves*: the product of flag totals
  (`IntervalDiagram/Product/Basic.lean`), for `VirtualComplex/Prod.lean` only.
- The chain-level associativity of the shuffle map (#17530), for
  `IndexedChains.Product.singular` and `singular_isAssoc`.
- Tau Ceti and Mathlib, as listed above.

## Building issues

Each is a few hundred lines; each is blocked by the issues it names.

1. **Orientation data.** `CellLike/Orientation/Basic.lean`. About 400 lines.
   Blocked by the issue of *Virtual fundamental class* that builds
   `chartOrientationSheafIso` in `Topology/ImplicitAtlas/OverlapOrientation.lean`
   and `Topology/ImplicitAtlas/VirtualOrientationSheaf.lean` (its issue 3, after those
   of the manifold orientation sheaves and of local orientability with
   boundary), and by 13 and 14.
2. **The boundary of a stratified atlas.** `CellLike/Boundary/Basic.lean`, without
   `Orientation.boundary`, which `CellLike/Boundary/Orientation.lean` adds
   after 1. About 250 lines. No blockers.
3. **The stratified complex.** `CellLike/Complex/`.
   Blocked by 1.
4. **The absolute complex as a cone.** `VirtualComplex/Cone.lean`. About
   250 lines. No blockers.
5. **Signs of the top strata.** `CellLike/Sign.lean`. About 300 lines.
   Blocked by 1.
6. **The map.** `CellLike/Map.lean`. About 400 lines. Blocked by 3, 4
   and 5.
7. **Stratified chains of a manifold.**
   `AlgebraicTopology/Singular/StratifiedChains/Basic.lean`. About 500
   lines; split it at the cycle construction if it grows. No blockers.
8. **The quasi-isomorphism.** `CellLike/QuasiIso.lean`. About 350 lines.
   Blocked by 6, 7 and the issue of *Virtual fundamental class* that builds
   `VirtualCohomology.lean`.
9. **The product of virtual complexes.** `VirtualComplex/Prod.lean`. About
   350 lines. Blocked by the issue of *Homotopy K-sheaves* that builds
   `IntervalDiagram/Product/Basic.lean` and by the issue of *Virtual fundamental
   class* that builds `VirtualComplex/Chains.lean`, and by #17530.
10. **Associativity and enlargement.** `VirtualComplex/ProdAssoc.lean`.
    Transports one product atlas along `Homeomorph.prodAssoc`
    before comparing it with the other. Blocked by 9, by the issue of
    *Virtual fundamental class* that builds the enlargement maps, and by
    #17530.
11. **Charts on a manifold with boundary.**
    `Geometry/Manifold/Instances/ManifoldBoundaryPair.lean`. About 200
    lines. No blockers.
12. **Orientation sheaves of the manifolds with boundary of Tau Ceti's
    `IsManifoldBoundaryPair`.**
    `AlgebraicTopology/Singular/LocalHomology/OrientationSheaf/ManifoldBoundaryPair/Basic.lean`.
    About 350 lines. Blocked by 11.
13. **The closed strata of the regular loci.** `CellLike/ClosedStratum/Basic.lean`.
    About 250 lines. Blocked by 12.
14. **The closed strata along the footprint maps.**
    `CellLike/SliceOrientation/Basic.lean`. About 350 lines. Blocked by 13.

Issues 2, 4, 7 and 11 can start at once. *Flow category diagrams* waits for 1
(its atlases), 3 (`Orientation.boundary`, for its coherent orientations), 9
and 10 (its augmented complexes) and 8 (the extension of its resolution).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli
  spaces of pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016),
  779–1034: §6.1 (Definitions 6.1.1, 6.1.2 and 6.1.6, Lemma 6.1.5), §6.2
  (Example 6.2.1, Definition 6.2.2, Proposition 6.2.3), §6.3 (Definitions
  6.3.1 and 6.3.2); Appendix A (Lemmas A.2.11 and A.3.3, Corollary A.4.19).
