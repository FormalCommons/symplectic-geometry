# Stable curves

This is the detailed design of part 72 of `DESIGN.md`, *Stable curves*. The
part has no milestone. It builds the spaces $\overline{\mathcal M}_{0,L}$ of
stable genus-zero curves whose marked points are labelled by a finite type
$L$, their universal curves and the maps that forget marked points, as
compact metrizable spaces, and it identifies their points with isomorphism
classes of stable trees of spheres. *Floer trajectories* (part 73) uses
them in the Gromov topology (`96N76`, `4YYDM@2`) and in the Hausdorff
property (`F4NH9`, `T14QM@1`). The last section, *Smooth structure and the charts
`CurveChart 0 2 r`*, makes them smooth charts of genus-zero curves for
*Hamiltonian Floer cohomology* (#22569). The construction by cross ratios follows
McDuff–Salamon [McDuffSalamon2012], Appendix D, which the plan suggests for
a formalization in the sources of *Gromov topology on the space of Floer
trajectories* (`QKXJT`).

Paths of new files are under `SymplecticGeometry/`. Tau Ceti paths are
relative to `.lake/packages/TauCeti/TauCeti/`. Every Tau Ceti declaration
named below was checked against Tau Ceti `ee9a02b7a01f`, the version pinned
when this file was written, and those of the last section against
`9417c6f053b8`. All new
declarations are in the namespace `SymplecticGeometry.StableCurve`, except
where the last section gives another.

## Notation

- $S^2$ is `OnePoint ℂ`, with Tau Ceti's analytic manifold structure
  (`Geometry/Manifold/Instances/OnePoint/Basic.lean`) and the Möbius action
  of `PSL(2, ℂ)`.
- $L$ is a finite type of labels, `[Fintype L] [DecidableEq L]`. The plan's
  $\overline{\mathcal M}_{0,N}$ is $L=$ `Fin N`; the curves of *Floer
  trajectories*, whose marks are the two ends and $r$ further points, use
  $L=$ `Fin 2 ⊕ Fin r`. Labels rather than $\{1,\dots,N\}$ make the maps
  that forget points maps along embeddings `e : L' ↪ L`, with no
  renumbering.
- A *quadruple* is an embedding `q : Fin 4 ↪ L`, four distinct labels in
  order. The ambient space is `(Fin 4 ↪ L) → OnePoint ℂ`, a finite product
  of spheres.
- `cr a b c d` is Tau Ceti's `OnePoint.crossRatio a b c d`, the image of
  `d` under the Möbius map that sends `a`, `b`, `c` to `0`, `1`, `∞`.
  McDuff–Salamon normalize the cross ratio of $(z_1,z_2,z_3,z_4)$ so that
  $z_4\mapsto w$ sends $z_1,z_3,z_2$ to $0,1,\infty$; their $w_{ijkl}$ is
  `cr z_i z_k z_j z_l`. The library uses Tau Ceti's normalization
  throughout and translates the book's formulas by this permutation. No
  milestone depends on the choice.

## What there is, and what is missing

Tau Ceti has the cross ratio on the sphere, the Möbius group, and the
topological and combinatorial theory of nodal curves presented by their
normalizations. Its scheme-theoretic curves (`AlgebraicGeometry/Curves/`
outside `NodalGluing/` and `DualGraph/`: prestable and stable families over
schemes, stable maps, stable reduction) have no moduli space and no
analytic topology, so the part does not use them. Neither Mathlib nor Tau
Ceti has $\overline{\mathcal M}_{0,N}$.

- **Cross ratio.** `OnePoint.crossRatio` with its invariance
  `OnePoint.crossRatio_psl_smul`, the classification of ordered quadruples
  of distinct points up to Möbius maps `OnePoint.crossRatio_eq_crossRatio_iff`,
  the anharmonic relations, and its values at coincident points
  (`Topology/Compactification/OnePoint/CrossRatio/Basic.lean`); its
  continuity on quadruples of distinct points, `OnePoint.continuousOn_crossRatio`
  (`Geometry/Manifold/Instances/OnePoint/Quadruple/Basic.lean`).
- **Möbius maps.** The homeomorphism of `PSL(2, ℂ)` with the triples of
  distinct points, `OnePoint.pslHomeomorphDistinctTriples`
  (`DistinctTriples.lean`); the biholomorphisms of the sphere are the
  Möbius maps, `OnePoint.pslContinuousMulEquivDiffeomorph`
  (`BiholomorphismGroup.lean`); second countability through
  `OnePoint.diffeomorphProjectivization`.
- **Nodal curves** (`AlgebraicGeometry/Curves/NodalGluing/`, in the
  namespace `TauCeti.NodalGluing`). Gluing data `FlagPairData ι Flag X`
  for components `X i` and nodes indexed by `Flag`, the glued space
  `GluedCurve d` with its node set `nodeSet d`, marks `Marking d L` with
  the special points of a component `Marking.specialPoints` and
  `Marking.reindex` (`Basic.lean`); isomorphisms `Iso I n d d'`, given on
  the normalizations, with `Iso.gluedCurveHomeomorph` (`Iso.lean`); curves
  with ordered and unordered (auxiliary) marks, `AuxiliaryIso`,
  `AuxiliaryAut`, its subgroup `AuxiliaryAut.ordered` of automorphisms that
  fix every label, and the bundled `AuxiliaryMarkedCurve`
  (`AuxiliaryMarks.lean`); finiteness of automorphisms read off the
  components, `AuxiliaryAut.finite_ordered_iff` and
  `AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard`
  (`FiniteAutomorphisms.lean`), and `AuxiliaryAut.two_lt_encard_specialPoints`
  (`UnstableComponent.lean`); the Serre graph `serreGraph d` and its
  `IsTree` (`SerreGraph.lean`, `ComponentCount.lean`); connectedness,
  `connectedSpace_gluedCurve_iff` (`Connected.lean`); the contraction of a
  tail or a bridge after a mark is forgotten,
  `FlagPairData.deleteComponent`, `contractTailMap`, `Marking.contractTail`,
  `FlagPairData.contractBridge`, `contractBridgeMap`,
  `Marking.contractBridge` (`Contraction.lean`); holomorphy of a
  node-preserving homeomorphism, `mdifferentiable_liftHomeomorph`
  (`HolomorphicLift.lean`); the dual graph `dualGraph` (`DualGraph.lean`).
- **Dual graphs.** `TauCeti.DualGraph` with `IsStable`,
  `arithmeticGenus` and `reindex`
  (`AlgebraicGeometry/Curves/DualGraph/Basic.lean`).
- **Topology.** Mathlib's `closure`, compactness of closed subsets of a
  compact space, and Urysohn's metrization theorem
  `TopologicalSpace.metrizableSpace_of_t3_secondCountable`.

What is missing is the space $\overline{\mathcal M}_{0,L}$ itself, the
cross ratios of a nodal curve, the two directions of the identification of
the space with isomorphism classes of stable trees, and the universal curve.

## Decisions

1. **The space is a closure.** For a configuration
   `p : L ↪ OnePoint ℂ` of distinct points, let
   `crossRatios p : (Fin 4 ↪ L) → OnePoint ℂ` be the map
   `q ↦ cr (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3))`. The library defines
   `moduliSet L` as the closure of the range of `crossRatios`, intersected
   with the condition `3 ≤ Fintype.card L` (so that it is empty when there
   are no stable curves), and `Moduli L` as its subtype. It is compact,
   Hausdorff and metrizable at once, as a closed subset of a finite product
   of spheres; the plan asks for no more structure on it. McDuff–Salamon
   define $\overline{\mathcal M}_{0,n}$ as the set of isomorphism classes
   of stable trees and prove that the cross ratios embed it as a closed
   subset in which the configurations are dense. The library proves the
   same, as the bijection of decision 3, so the two definitions agree; the
   closure makes the topology and compactness free and leaves the analytic
   work to two theorems.
2. **Forgetting points is a projection.** For `e : L' ↪ L` the map
   `forget e` sends `w` to `fun q ↦ w (q.trans e)`. It is continuous by
   definition, and it maps `moduliSet L` into `moduliSet L'` because it
   maps the range of `crossRatios` into the range (by `p ↦ e.trans p`) and
   closures into closures. Stabilization, the contraction of the
   components that become unstable, needs no definition on the space; it
   appears only on trees (decision 5).
3. **Points are trees of spheres.** A nodal genus-zero curve with marks in
   $L$ is Tau Ceti's gluing data with every component the sphere:
   `TreeCurve L` bundles finite types `V` and `Flag` (in `Type`), gluing
   data `data : FlagPairData V Flag (fun _ ↦ OnePoint ℂ)`, marks
   `marking : Marking data L`, and the condition that `serreGraph data` is
   a tree. Stability, `TreeCurve.IsStable`, is that every component has at
   least three special points (`Marking.specialPoints`), which by
   `AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard` is the finiteness
   of the automorphisms that fix every mark. An isomorphism,
   `TreeCurve.Iso C C'`, is a Tau Ceti `Iso 𝓘(ℂ) ∞ C.data C'.data` that
   carries the mark of each label to the mark of the same label; if Tau
   Ceti's `AuxiliaryIso` with no auxiliary labels serves through
   `Marking.reindex`, the issue uses it instead of the structure. The
   *cross ratios* of a stable tree are defined through projections: for a
   component `v` and a label `i`, `C.pointToward v i` is the mark of `i` if it
   lies on `v`, and otherwise the flag point on `v` of the node that leads
   from `v` towards the component of `i`. For a quadruple `q`,
   `C.crossRatios q` is the cross ratio of the four projections onto a
   component on which at least three of them are distinct; such a
   component exists (the median of the components of `q 0`, `q 1`, `q 2`
   in the tree), and the value does not depend on the choice. Where two
   of the projections coincide, Tau Ceti's `cr` already gives the value
   of the limit when the coincidence involves the fourth point, and
   `crossRatioOfPair` gives it for the other three pairs ($\infty$, $1$
   and $0$ for the positions $\{0,1\}$, $\{0,2\}$ and $\{1,2\}$), which is
   the continuous extension of `cr` to quadruples with exactly one
   coincidence. The theorems that identify the space are
   `TreeCurve.crossRatios_mem_moduliSet` (every stable tree is a limit of
   configurations, by smoothing its nodes) and
   `TreeCurve.exists_crossRatios_eq` (every point of `moduliSet L` is the
   cross-ratio vector of a stable tree), with
   `TreeCurve.nonempty_iso_iff_crossRatios_eq` (two stable trees are
   isomorphic exactly when their cross ratios agree). Together they give
   `TreeCurve.isoClassEquiv L`, a bijection from the isomorphism classes
   of stable trees to `Moduli L`. These are the results of McDuff–Salamon,
   Appendix D, on the description of the compactification by cross
   ratios; the library proves them by their route: the reconstruction of
   the tree from the cross ratios that take the values $0$, $1$,
   $\infty$, and the convergence of configurations to trees by bubbling
   of points.
4. **The universal curve is the space with one more point.** The universal
   curve over `Moduli L` is `Moduli (Option L)` with
   `proj := forget Embedding.some`, as in McDuff–Salamon. The marks are
   the sections `markSection i : Moduli L → Moduli (Option L)`: the new
   point `none` collides with the mark `i`, so `markSection i w` takes on
   a quadruple without `none` the value of `w`, on a quadruple with `none`
   but not `i` the value of `w` at the quadruple with `none` replaced by
   `i`, and on a quadruple with both the value of `crossRatioOfPair` or of
   `cr` at the coincidence of their positions. It is continuous by its
   formula, and lies in `moduliSet` as the limit of configurations in which
   the new point tends to the mark. The fibre of `proj` over the class of a
   stable tree `C` is homeomorphic to the glued curve:
   `TreeCurve.fiberHomeomorph C : GluedCurve C.data ≃ₜ proj ⁻¹' {C.toModuli}`,
   which sends a point that is not special to the tree with that point as
   the mark `none`, and a mark or a node to the tree with a new component
   that carries `none` and the two branches there. It sends the mark of
   `i` to `markSection i C.toModuli`.
5. **Forgetting points on trees.** `TreeCurve.forget e C` is the
   stabilization of `C` after the marks outside the range of `e` are
   forgotten: it contracts tails with at most one remaining mark and
   unmarked bridges, one at a time, with Tau Ceti's `Marking.contractTail`
   and `Marking.contractBridge`, until the curve is stable. The composite
   of Tau Ceti's `contractTailMap` and `contractBridgeMap` is the
   contraction `TreeCurve.contraction e C : GluedCurve C.data →
   GluedCurve (C.forget e).data`. Its cross ratios are those of `C` on the
   remaining labels, `TreeCurve.crossRatios_forget`, so
   `forget e C.toModuli = (C.forget e).toModuli`. On universal curves,
   `forget (Option.map e)` covers `forget e`, and on the fibre of a tree it
   is the contraction: `TreeCurve.forget_fiberHomeomorph`.
6. **What *Floer trajectories* needs besides.** The proof of the
   Hausdorff property (`T7W5B`) uses that points of a fibre that are not
   nodes can be followed into nearby fibres, that contracting nothing is
   an open condition, and the compactness and the contraction maps above.
   The part states the first as `isOpenMap_proj_restrict_nodeLocusCompl`:
   `proj` restricted to the open complement of `nodeLocus L` is an open
   map, where `nodeLocus L` is the set of points of `Moduli (Option L)`
   whose tree carries `none` on a component with no other mark and two
   nodes (the images of nodes under `fiberHomeomorph`). The second is
   `isOpen_setOfPred_injective_contraction`: the set of `w : Moduli L`
   over which the contraction of a representing tree is injective (no
   component is contracted) is open. The metrics, graphs and Hausdorff
   distances of the Gromov topology are *Floer trajectories*' own.
7. **Folder.** The spaces are built without a manifold structure, and the
   smooth structure of the last section is put on them afterwards, by
   cross ratios, so the folder is not `Geometry/Manifold/`. They are built from Tau Ceti's
   `AlgebraicGeometry/Curves/NodalGluing/` and `DualGraph/`, whose analytic
   nodal curves they extend, so the part's folder is
   `AlgebraicGeometry/Curves/StableCurve/`, the place in Tau Ceti where the
   files could move unchanged.
8. **The Deligne–Mumford spaces of higher genus are not built.** The plan
   takes the existence of $\overline{\mathcal M}_{g,n}$ as a complex
   orbifold with its universal curve as given (the sources of *Implicit
   atlas on the space of stable maps*, `6BGWG`), and Pardon quotes it
   [Pardon2016]; building it would need the deformation theory of nodal
   curves and the gluing of their unfoldings, far beyond what the items
   ask. What *Gromov–Witten atlas* uses of it is the data of item 4 of
   its thickening data (`Q40JG`, `KS994@1`): a manifold with a finite
   group action, a family of nodal curves over it, and an orbifold chart
   of $\overline{\mathcal M}_{g,n+r}/S_r$. The nodal curves of type
   $(g,n)$ with $r$ unordered extra marks are already Tau Ceti's: an
   `AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) (Fin r)` with finitely many compact
   connected Riemann surfaces as components and a connected glued curve,
   of arithmetic genus `(dualGraph g m).arithmeticGenus` for the
   component genera `g` (Tau Ceti's `surfaceGenus`), with isomorphisms
   `AuxiliaryIso`, whose permutations of the extra marks give the quotient
   by $S_r$, and stable when its dual graph is (`TauCeti.DualGraph.IsStable`). So this
   part adds no higher-genus definition. The design of *Gromov–Witten
   atlas* (#17340) defines the families and charts with the thickening data
   that use them and takes their existence as a hypothesis of its
   milestones; as the closing paragraph of `DESIGN.md`'s section on the
   items of #17329 says, the pull request that states those milestones
   adds the entry to `ERRATA.md`. In genus zero, *Gromov–Witten atlas* may
   use the trees of decision 3 for its curves.

## Files and their contents

All files are under `SymplecticGeometry/AlgebraicGeometry/Curves/StableCurve/`.

### `Moduli.lean`

- `crossRatios (p : L ↪ OnePoint ℂ) : (Fin 4 ↪ L) → OnePoint ℂ`, with
  `crossRatios_apply` and invariance under Möbius maps,
  `crossRatios_smul` (from `OnePoint.crossRatio_psl_smul`).
- `OnePoint.crossRatioOfPair` (decision 3), outside this folder in
  `SymplecticGeometry/Geometry/Manifold/Instances/OnePoint/Quadruple/Coincidence.lean`;
  `OnePoint.tendsto_crossRatio_crossRatioOfPair`, the lemma that it is
  the limit of `cr` at a quadruple with exactly one coincidence, is in
  `SymplecticGeometry/Geometry/Manifold/Instances/OnePoint/Quadruple/Cluster.lean`,
  a special case of `OnePoint.tendsto_crossRatio_crossRatioOfPair_of_tendsto`.
- `moduliSet L : Set ((Fin 4 ↪ L) → OnePoint ℂ)` and
  `Moduli L := ↥(moduliSet L)`, with `moduliSet_def`, `isClosed_moduliSet`,
  `crossRatios_mem_moduliSet` (for `3 ≤ Fintype.card L`),
  `moduliSet_eq_empty_iff` (exactly when `Fintype.card L < 3`), and the
  instances `CompactSpace`, `T2Space`, `MetrizableSpace` on `Moduli L`.
- `smoothLocus L`, the range of `crossRatios` in `Moduli L`, with
  `dense_smoothLocus`.
- `forget (e : L' ↪ L) (h : 3 ≤ Fintype.card L') : Moduli L → Moduli L'`,
  with `forget_apply`, `continuous_forget`, `forget_refl`, `forget_trans`,
  `forget_crossRatios` and `surjective_forget` (a compact image that
  contains the dense smooth locus).
- `proj : Moduli (Option L) → Moduli L`, `forget Embedding.some`, and
  `markSection i` with `continuous_markSection`, `proj_markSection` and
  `disjoint_range_markSection` (sections of distinct marks are disjoint).

### `Tree/`

- `TreeCurve L` (decision 3), `TreeCurve.IsStable` with
  `isStable_iff_finite_ordered` (through
  `AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard`) in `Tree/Basic.lean`,
  and `TreeCurve.Iso` with `refl`, `symm`, `trans` in `Tree/Iso.lean`.
- `TreeCurve.ofConfig (p : L ↪ OnePoint ℂ)`, the curve with one component,
  stable when `3 ≤ Fintype.card L` (`Tree/Basic.lean`).
- `TreeCurve.pointToward v i` with its characterization by the path in the tree,
  the existence of a component where three of four projections are
  distinct (`Tree/PointToward.lean`), and `TreeCurve.crossRatios` with the
  lemma that its value does not depend on that component
  (`Tree/CrossRatios.lean`).
- `crossRatios_ofConfig` and `crossRatios_eq_of_iso` (`Tree/CrossRatios.lean`).

### `Reconstruction.lean`

- `TreeCurve.nonempty_iso_iff_crossRatios_eq`: the components, nodes and
  marks of a stable tree, up to isomorphism, are determined by which cross
  ratios take the values $0$, $1$, $\infty$, and the positions of the
  special points on each component by the other values
  (on each component, by `OnePoint.existsUnique_psl_smul_eq_of_injective` and
  `OnePoint.crossRatio_psl_smul`).

### `Compactness.lean`

- `TreeCurve.exists_crossRatios_eq`: every point of `moduliSet L` is the
  cross-ratio vector of a stable tree. A sequence of configurations whose
  cross ratios converge has, after renormalizing by Möbius maps on the
  clusters of points that come together, a stable tree as its limit.
- `TreeCurve.isoClassEquiv L`, from the setoid of isomorphism to
  `Moduli L`, with `isoClassEquiv_mk`.

### `Forget/Basic.lean`

- `TreeCurve.forget e C`, `TreeCurve.contraction e C`,
  `TreeCurve.crossRatios_forget`, `toModuli_forget`; the characterization
  of the contracted components is in `Forget/Components.lean`.

### `UniversalCurve.lean`

- `TreeCurve.fiberHomeomorph C`, `fiberHomeomorph_mark` (marks go to
  `markSection`).
- `TreeCurve.forget_fiberHomeomorph` (decision 5).

### `NodeLocus.lean`

- `nodeLocus L` with `isClosed_nodeLocus` and
  `fiberHomeomorph_symm_mem_nodeSet_iff` (the node locus meets the fibre
  in the image of the nodes).

### `ProjOpen.lean`

- `isOpenMap_proj_restrict_nodeLocusCompl` (decision 6).

### `InjectiveContraction.lean`

- `isOpen_setOfPred_injective_contraction` (decision 6).

## What the part uses

Mathlib and Tau Ceti only (decisions 1–5): Tau Ceti's cross ratio, Möbius
maps and `NodalGluing`. It uses no other part, except in the last
section, which uses the merged curve charts of *Gromov–Witten atlas*
(`StableMap/DomainCurve.lean`, `StableMap/DeligneMumford.lean`,
`StableMap/ThreePointedSphere.lean`).

## What other parts take from it

- *Floer trajectories* (`Trajectory/`, `GromovTopology.lean`,
  `Hausdorff.lean`): `Moduli`, `proj`, `forget`, `markSection`,
  `TreeCurve` with `IsStable`, `toModuli`, `isoClassEquiv`,
  `fiberHomeomorph`, `forget_fiberHomeomorph`, `contraction`, compactness
  and metrizability, `isOpenMap_proj_restrict_nodeLocusCompl` and
  `isOpen_setOfPred_injective_contraction`. A marked trajectory's curve, with
  $x^\pm$ and the points $P$, is a `TreeCurve (Fin 2 ⊕ Fin r)`, and its
  graph lies in `Moduli (Option (Fin 2 ⊕ Fin r))` times the target through
  `fiberHomeomorph`.
- *Hamiltonian Floer cohomology* (`Cohomology/Atlas.lean`):
  `genusZeroChart`, `genusZeroChartPermEquiv`,
  `genusZeroChart_fibreIso_perm`, `surjective_classify_genusZeroChart`,
  `isGluingChart_genusZeroChart` and `CurveChart.IsGluingChart`.
- *Gromov–Witten atlas*: nothing of this part; it uses Tau Ceti's nodal
  curves in every genus, as decision 8 says.

## Building issues

In this order. All are sub-issues of #17345, *Build the part Stable
curves*. Sizes are estimates.

| # | Issue | Files | Blocked by | Size |
|---|---|---|---|---|
| 1 | The space $\overline{\mathcal M}_{0,L}$, forgetful maps, the universal curve and its sections | `Moduli.lean` | — | 350 |
| 2 | Stable trees of spheres, their isomorphisms and cross ratios | `Tree/` | 1 | 400 |
| 3 | Smoothing: the cross ratios of a stable tree lie in the space | `Smooth/Plumbing/CrossRatio.lean` | 2 | 350 |
| 4 | Reconstruction of a stable tree from its cross ratios | `Reconstruction.lean` | 2 | 450 |
| 5 | Every point of the space comes from a stable tree | `Compactness.lean` | 3, 4 | 450 |
| 6 | Forgetting marks on trees and the contraction map | `Forget/Basic.lean` | 2, 3 | 300 |
| 7 | The fibres of the universal curve | `UniversalCurve.lean` | 5, 6 | 400 |
| 8 | Openness of the projection off the nodes and of the locus where nothing is contracted | `UniversalCurve.lean` | 7 | 350 |

Issue 1 can start at once; issues 3 and 4 can run side by side once
issue 2 is merged, and issue 6 once issue 3 is.

## Smooth structure and the charts `CurveChart 0 2 r`

This section extends the part for #22569: the Floer milestones of
*Hamiltonian Floer cohomology* take no hypothesis on charts of genus-zero
curves, so the library builds, for every `r ≥ 1`, the chart
`CurveChart 0 2 r` given by the universal curve over
$\overline{\mathcal M}_{0,2+r}$ with its action of $S_r$, and proves of it
the two clauses of `Floer.GenusZeroChartHypothesis` (Decision 11 of
`design/hamiltonian-floer-cohomology.md`). It builds only what those
clauses and the structure `CurveChart` (`StableMap/DomainCurve.lean`) ask
for: a smooth real manifold structure on the base, a smooth real manifold
structure on the smooth locus of the total space adapted to the projection,
the complex structures of the fibres and the node charts. No complex
manifold structure on the base or on the total space is stated as a result,
although the charts below are complex coordinates and their transition maps
are rational in them.

### Decisions

9. **Charts by cross ratios, with independent gluing parameters.** Near
   the class of a stable tree `C`, the coordinates of `Moduli L` are
   cross ratios, as in McDuff–Salamon [McDuffSalamon2012], Appendix D:
   for each component `v` of `C`, three special points normalize the
   sphere of `v` (`normalizedCoords` of `Moduli.lean`, for a triple of
   labels whose projections onto `v` are distinct), and the positions of
   the other special points of `v` in that normalization are the
   coordinates along the stratum; for each node `e`, with labels `a`,
   `b` on one side of `e` and `c`, `d` on the other, its gluing
   parameter `t_e` is the image of `d` under the Möbius map that sends
   `a`, `b`, `c` to `∞`, `1`, `0` (a cross ratio of the four labels),
   which vanishes exactly where the node persists. There are
   `Fintype.card L - 3` of them in all (the stratum has complex dimension
   `card L - 3 - #nodes`). The inverse of a chart is the *plumbing* of
   `C` with independent parameters: the stratum coordinates move the
   special points of each component, and each node `e` with `t_e ≠ 0` is
   smoothed by the identification `z_e w_e = t_e` of discs around its two
   flag points, while a node with `t_e = 0` stays. At `(0, 0)` it
   gives `TreeCurve.crossRatios_mem_moduliSet`. The cross
   ratios of the plumbed curve are rational functions of the parameters
   near `0`, with the values that
   `TreeCurve.crossRatios` gives at `t_e = 0`; this formula gives both
   that a chart is a homeomorphism of a neighbourhood of `C.toModuli` onto
   an open set of `ℂ^(card L - 3)` and that the transition maps of two
   charts are smooth, since each coordinate of one chart is a cross ratio,
   hence a rational function of the coordinates of the other with a
   denominator that does not vanish on the overlap. This is the route of
   McDuff–Salamon, Appendix D, done in coordinates; it needs no
   deformation theory.
10. **The models are Euclidean.** `Moduli L` is a `ChartedSpace` over
    `EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))`, through a fixed real
    linear isometry of `Fin m → ℂ` with `EuclideanSpace ℝ (Fin (2 * m))`.
    For `L = Fin 2 ⊕ Fin r` the dimension is equal, but not by definition,
    to `curveChartDim 0 2 r`, so the base of the chart is charted over
    `CurveChartModel 0 2 r` through the isometry that `finCongr` of that
    equality induces (Mathlib's `LinearIsometryEquiv.piLpCongrLeft`). For
    `card L = 3` the space is a point and the model is `ℝ⁰`.
11. **The total space is only charted off the nodes.** `CurveChart` asks
    for a Hausdorff total space `X` and a manifold `Y`, its smooth locus,
    modelled on `ModelProd (CurveChartModel 0 2 r) ℂ`. The library takes
    `X := Moduli (Option L)` with `proj` and `Y` the open complement of
    `nodeLocus L` (`NodeLocus.lean`), with charts of product form:
    the chart of the base at `proj x` composed with `proj`, and one fibre
    coordinate, the cross ratio of the new label `none` with three labels
    whose projections onto the component of `x` are distinct. In these
    charts `proj` is the first projection, so it is a smooth submersion,
    and the transition maps are Möbius maps in the fibre coordinate with
    coefficients smooth in the base, so the complex structure of the
    fibres is multiplication by `i` on the second factor. No manifold
    structure is put on `Moduli (Option L)` as a whole, though it is the
    space of decision 10 for `Option L`; nothing needs the comparison.
    At a point of `nodeLocus L` over a node `e` of the fibre, with the
    labels `a`, `b`, `c`, `d` of `t_e`, let `z` be the image of
    `none` under the Möbius map that sends `a`, `b`, `c` to `∞`, `1`,
    `0`, and `w` its image under the one that sends `c`, `d`, `a` to
    `∞`, `1`, `0`. In the plumbing these are the coordinates `u` and
    `v = t_e / u` of the two discs, so `z w = t_e` on a neighbourhood: this is the node chart that
    `NodalCurveFamily.exists_nodeChart` asks for, with the `t` of the
    base chart of decision 9. It is the local model of a node that
    Robbin–Salamon [RobbinSalamon2006] use in their construction of
    universal unfoldings (the proof of Theorem 5.6, in their Section 15):
    a base made of the stratum and one disc parameter per node, over
    which the family is `x y = z` near that node.
12. **The group acts by relabelling.** `Equiv.Perm (Fin r)` acts on
    `Moduli (Fin 2 ⊕ Fin r)` by `γ • w := forgetHomeomorph (σ γ⁻¹) _ w`,
    where `σ γ := Equiv.sumCongr (Equiv.refl _) γ`, and on
    `Moduli (Option (Fin 2 ⊕ Fin r))` through `Equiv.optionCongr (σ γ⁻¹)`.
    So the auxiliary marks of `γ • w` are those of `w` permuted, the mark
    `i` going to `γ i`. A relabelling permutes the cross ratios, so in the
    charts of decision 9 it is a rational map, and it is smooth on the
    base and on `Y`. It need not be free: for `r = 2` the base is the
    sphere and the swap is `z ↦ 1/z` in the coordinate of the marks
    `(0, ∞, 1, z)`, with two fixed points; `CurveChart` allows this.
13. **The fibres are the trees.** `CurveChart.fibre b` must be an
    `AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin 2) (Fin r)`. The library
    takes a stable tree that represents `b` (`exists_toModuli_eq`,
    `Compactness.lean`), read as a curve with the ordered marks `Fin 2`
    and the auxiliary marks `Fin r` (`TreeCurve.toAuxiliaryMarkedCurve`, which
    exists in `StableMap/TreeCurve.lean` with
    `TreeCurve.IsStable.isStableDomainCurve`).
    Its glued curve is the fibre by `TreeCurve.fiberHomeomorph`, and its
    marks go to `markSection` (`fiberHomeomorph_mark`). The arrow
    `fibreIso γ b` is the unique isomorphism of stable trees
    (`TreeCurve.Iso.subsingleton_of_isStable`) from the tree of `b` with
    its labels permuted by `σ γ` to the tree of `γ • b`, which exists by
    `nonempty_iso_iff_toModuli_eq`. The two axioms of `CurveChart` on
    orbits and stabilizers follow from that uniqueness: an isomorphism of
    fibres that may permute the auxiliary marks by `γ` is an isomorphism
    of labelled trees after relabelling by `σ γ`, so it exists exactly
    when `γ • b = b'`, and it is unique for its permutation; hence the
    map from the stabilizer of `b` to the automorphisms of the fibre is
    bijective. A permutation that moves an auxiliary mark acts by a
    nontrivial automorphism, as `exists_smul_ne_of_ne_one` of
    `DeligneMumford.lean` needs, also at a fixed point of the base.
14. **`classify` is onto by uniformization in genus zero.** A stable
    curve of genus zero with these marks has arithmetic genus `0`, so its
    dual graph is a tree and every component has `surfaceGenus` zero,
    since Tau Ceti's arithmetic genus is the sum of the genera of the
    components and the first Betti number of the graph
    (`TauCeti.DualGraph.arithmeticGenus_def`); this is
    Robbin–Salamon's Remark 3.9. Each component is then
    biholomorphic to `OnePoint ℂ` by Tau Ceti's
    `TauCeti.RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint`,
    as the library already uses it in
    `Analysis/Complex/RiemannSurface/Genus.lean`, so the curve is
    isomorphic to the curve of a stable tree, whose class is a point of
    the base. No new uniformization is needed. Surjectivity and the axiom
    on orbits give the continuous bijection `classifyQuotient` onto
    `curveModuli 0 2 r`; neither clause asks for a continuous inverse, and
    the library does not prove one.
15. **The gluing clause is a condition on the chart.**
    `CurveChart.IsGluingChart c : Prop`, for `c : CurveChart g n r`, is
    in `Geometry/Symplectic/StableMap/GluingChart.lean`, next to
    `CurveChart.HasUnfoldings`, since it depends only on the chart; it
    replaces the `Floer.IsGluingChart` of the former Decision 11. It
    states what is new over the fields of `CurveChart`, where every chart
    already has node charts `z w = t(b)` (`NodalCurveFamily.exists_nodeChart`):
    - *Remarking.* For every `b₀ : c.B`, a remarking at `b₀`
      (`CurveChart.Remarking c b₀`, a structure): an open set `U` of
      pairs `(b, y)` of a base point and a tuple `y : Fin r → c.Y`,
      containing `b₀` with the auxiliary marks over `b₀`, whose pairs
      with `y` in the fibre over `b`, pairwise distinct and off the
      ordered marks (`CurveChart.newMarkPositions c r` of
      `StableMap/Transition.lean`, a set of pairs, since
      for `r = 0` the tuple does not give the fibre; points of `Y` are off
      the nodes, so the marks are in the smooth locus), carry a base point
      `base (b, y) : c.B` and a map `move (b, y) : c.X → c.X` from the
      fibre over `b` to the fibre over `base (b, y)`. On that set, `base`
      is smooth (`ContMDiffOn` for the product manifold
      `c.B × (Fin r → c.Y)`); `move (b, y)` restricted to the fibre is the
      homeomorphism of an arrow of curves,
      from the curve with its auxiliary marks moved to `y` to
      `c.fibre (base (b, y))`, read through `fibreHomeomorph`;
      `move (b, y) x`, lifted to `Y` (`moveLift`), is smooth in
      `((b, y), x)` off the nodes, and continuous through the nodes; and
      at `b₀` with its marks, `base` is `b₀` and `move` the identity.
    - *Gluing coordinates.* For every `b₀ : c.B`, with the nodes
      `x₁, …, x_k` of its fibre, there are node charts at them, in the
      form of `NodalCurveFamily.exists_nodeChart`, with functions `t_j`,
      and a smooth map `s` from a neighbourhood of `b₀` to
      `EuclideanSpace ℝ (Fin (curveChartDim g n r - 2 * k))` such that the
      map `b ↦ (s b, t₁ b, …, t_k b)` has a bijective `mfderiv` at `b₀`:
      the gluing parameters, with coordinates along the stratum, are a
      smooth chart of the base near `b₀`.
    - *Regluing.* For every `b₀ : c.B` and every choice `ζ` of Möbius
      coordinates at the branches of the nodes of the fibre over `b₀`, a
      regluing (`CurveChart.Regluing c ζ`, a structure). It finds as a
      fibre of the chart the curve made from the fibre over `b₀` by moving
      its nodes along their branches, smoothing them, and moving its
      auxiliary marks, which neither the remarkings nor the node charts
      give, since a `CurveChart` does not ask `classify` to be open. It is
      what the chart points of the glued trajectories of *Hamiltonian
      Floer cohomology* use (`Gluing/ChartPoint.lean`).

    The coordinates are a structure `CurveChart.BranchCoordinates c b₀`:
    for each flag `f : (c.fibre b₀).Flag` and side `s : Bool`, a
    biholomorphism `ζ f s : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ _` onto the component of
    `flagPoint (c.fibre b₀).data (f, s)` that sends `0` to that flag
    point, such that the images of the closed discs of radius `2` about
    `0` are pairwise disjoint and contain no mark and no other flag point.
    They are Möbius coordinates, and not any holomorphic coordinates at
    the branches, because a plumbing of spheres in Möbius coordinates is
    again a sphere with explicit coordinates, whose marks have cross ratios
    rational in the parameters (decision 16); in arbitrary coordinates the
    plumbed curve would need a uniformization theorem that the library
    does not have. The pregluing of *Hamiltonian Floer cohomology* plumbs
    in such coordinates (Möbius coordinates on the spheres, and the affine
    coordinate `e^{2π(s+it)}`, recentred, on the cylinders), rescaled so
    that the discs of radius `2` are as above. Over a point whose fibre
    has a node on a component that is not a sphere there are none, and
    the clause asks nothing there; no chart of genus zero has such a
    fibre.

    The parameters are triples `p = (σ, τ, x)`: `σ f s ∈ ℂ` with
    `‖σ f s‖ < 1` moves the node of `f` on its branch `s` to
    `ζ f s (σ f s)`; `τ f ∈ ℂ` with `‖τ f‖ < 1` is its gluing parameter;
    `x ∈ (c.fibre b₀).marking.auxiliaryPositions` are the auxiliary marks,
    off the images of the closed discs of radius `2`. The *plumbed domain*
    of `p` is the set of points of the normalization
    `Σ i, (c.fibre b₀).X i` that lie in no core
    `ζ f s '' closedBall (σ f s) ‖τ f‖` with `τ f ≠ 0`, and the *plumbing
    relation* identifies `ζ f s (σ f s + u)` with
    `ζ f (!s) (σ f (!s) + u')` when `‖u‖, ‖u'‖ < 1` and `u * u' = τ f`,
    with `u = u' = 0` if `τ f = 0`. Its quotient is the plumbed curve:
    a node of `f` with `τ f = 0` stays, at the moved points, and one with
    `τ f ≠ 0` becomes the neck `‖τ f‖ < ‖u‖ < 1`. The *thick domain*
    (`BranchCoordinates.thickDomain`) is the part of the plumbed domain in
    no open disc `ζ f s '' ball (σ f s) √‖τ f‖` with `τ f ≠ 0`, as in
    decision 16. A regluing gives:
    - an open set `U` of parameters containing `(0, 0, x₀)`, with `x₀` the
      auxiliary marks of the fibre over `b₀`;
    - `base : _ → c.B`, continuous on the parameters of `U`, and smooth in
      `x` for each fixed `(σ, τ)`;
    - `glue p : (Σ i, (c.fibre b₀).X i) → c.X`, which on the plumbed
      domain of `p` takes values in the fibre over `base p`, onto it, and
      identifies two distinct points exactly when the plumbing relation
      relates them; which
      sends the ordered marks and the points `x j` to the marks
      `markSection (.inl a)` and `markSection (.inr j)` at `base p`; which,
      off the moved nodes `ζ f s (σ f s)` with `τ f = 0`, takes values in
      the smooth locus, as `incl ∘ glueLift p`, with `glueLift p` holomorphic
      into the fibre over `base p` (its derivative complex linear for the
      vertical structure, as `isComplexLinear_mfderiv_snd_symm_normalizationLift`
      says of `normalizationLift`); and which is continuous in `(p, z)`
      on the pairs with `z` in the thick domain of `p`, nodes included.
      On the whole plumbed domain no `glue` is continuous when the fibre
      over `b₀` has a node: a point `u = λ τ f` with `‖λ‖ > 1` is
      identified with `u' = 1/λ` on the far side, so as `τ f → 0` its
      image would tend both to the node and to a point of the far
      component other than the node;
    - the smoothness in the marks and the point: for fixed `(σ, τ)`,
      `glueLift` is smooth in `(x, z)` for `z` in the plumbed domain of
      `(σ, τ)` and off the moved nodes `ζ f s (σ f s)` with `τ f = 0`,
      which at `σ = 0`, `τ = 0` are the points off the flag points, as
      `Regluing.toUnfolding` needs;
    - at `(0, 0, x)`, the arrow `iso x` from
      `(c.fibre b₀).withAuxiliary x hx` to `c.fibre (base (0, 0, x))`
      whose map of glued curves is `glue (0, 0, x)`, and at `(0, 0, x₀)`
      the identity: `glue (0, 0, x₀)` is `fibreHomeomorph b₀` on the
      glued points.

    Holomorphic, bijective from the compact plumbed curve, and keeping the
    marks, `glue p` is the map of an isomorphism of the plumbed curve with
    its marks onto `c.fibre (base p)`, the arrow
    `CurveChart.Regluing.plumbedArrow` from `ζ.plumbedCurve p hp`;
    `Gluing/ChartPoint.lean` reads the
    arrow from the glued domain of a trajectory, which is already a curve,
    through `glue`. Pardon [Pardon2016], Appendix C, §C.1, glues the
    domain of a trajectory at circular bubble ends, varies the complex
    structure of its components away from the ends, and takes the map of
    the glued curve onto a fibre of the universal curve, smooth in all
    these parameters; the clause asks continuity in `(σ, τ)` on the thick domain and
    smoothness in the marks and the point, which is what
    `Gluing/ChartPoint.lean` and `Regluing.toUnfolding` use: every point
    of the plumbed curve has a point of the thick domain over it, and at
    `τ = 0` the thick domain is the whole normalization. At `σ = 0` and
    `τ = 0` the regluing is an unfolding at
    `b₀` (`CurveChart.Regluing.toUnfolding`), as a remarking restricted to
    the fibre over `b₀` is (`Remarking.toUnfolding`), and
    `CurveChart.Regluing.base_center` gives `b₀` at `(0, 0, x₀)`. The
    field of `IsGluingChart` is
    `nonempty_regluing : ∀ b₀ (ζ : c.BranchCoordinates b₀), Nonempty (c.Regluing ζ)`.
    For `threePointedSphereChart` the fibre has no flags and no auxiliary
    marks, so the parameters are a point, `base` is constant `b₀` and
    `glue` is `fibreHomeomorph b₀` (`CurveChart.regluingOfIsEmpty`, for a
    fibre without flags in a chart without auxiliary marks).
    No clause asks for the smoothness of `c.normalizationLift b` off
    `flagPointSet (c.fibre b).data`: the fields of `CurveChart` give it
    for every chart (`CurveChart.contMDiffAt_normalizationLift`).
    `CurveChart.IsGluingChart.hasUnfoldings`: a chart with remarkings
    has unfoldings. A remarking at `b`, restricted to tuples
    in the fibre over `b`, is precomposed with `normalizationLift b` on
    positions in the normalization; since the lift is smooth off the flag
    points, this composite is smooth, which gives `contMDiff_base` and
    `contMDiffOn_normalizationLift_iso` of `CurveChart.Unfolding`. So the
    gluing proposition and the covering clause need no separate
    `HasUnfoldings`. The predicate has its example in the same file:
    `threePointedSphereChart` (`StableMap/ThreePointedSphere.lean`)
    satisfies it, with no auxiliary marks and no nodes.
16. **The proofs for the universal curves are in coordinates.** Remarking
    is a formula in cross ratios: for a tuple `y` in the fibre over `b`,
    `base y` is the point of `Moduli (Fin 2 ⊕ Fin r)` whose cross ratio at
    a quadruple of labels is the cross ratio, in the fibre over `b`, of
    the ordered marks and the points `y` in place of the auxiliary marks;
    `move y x` is the same with `x` as the mark `none`. In the charts of
    decision 11 each of these cross ratios is a rational function of the
    base coordinates of `b` and the fibre coordinates of the points, with
    a nonvanishing denominator near `b₀`, so `base` and `move` are smooth
    jointly off the nodes; continuity through the nodes is that of the
    cross ratios in the node charts. The gluing coordinates are the charts
    of decision 9, whose node coordinates are the `t` of the node charts
    of decision 11.

    Regluing is the same formula for a plumbed tree. On the stable tree
    `C` of the fibre over `b₀`, whose components are copies of
    `OnePoint ℂ`, a holomorphic bijection of `OnePoint ℂ` is the action of
    an element of `PGL(2, ℂ)`, so the coordinate `u ↦ ζ e (σ e + u)` of a
    branch `e = (f, s)` has a matrix `Z e` (in the coordinate of its
    component, with the shift by `σ e`), polynomial in `σ e`. The
    plumbing relation `u u' = τ f` is then the Möbius map of the branch
    matrix `Z e * !![0, τ f; 1, 0] * adjugate (Z e.rev)`, which for
    `Z e = !![1, a; 0, 1]` is the `plumbingMatrix` of
    `Smooth/Plumbing/Matrix.lean`, `z ↦ a + t / (z - b)`. Gluing two
    spheres along annuli by the restriction of a Möbius map gives a
    sphere, with the coordinate of one side extended by that map, so the
    plumbed curve with `τ f ≠ 0` at every node is the sphere on which the
    marks sit at the vectors of `TreeCurve.markVector`, computed with
    these branch matrices in place of the plumbing matrices; where some
    `τ f = 0`, the same holds on each of the trees left by the nodes that
    stay. Its cross ratios are therefore rational functions of `(σ, τ)` and
    of the coordinates of the marks `x` and of the point `z`, and at
    `(0, 0, x₀)` they are those of `C`, where the denominators do not vanish,
    as `TreeCurve.eventually_eval_plumbDen_ne_zero` shows for the plumbing
    of decision 9; the rank-one argument of
    `TreeCurve.exists_markVector_zero_eq_smul` holds for these branch
    matrices, since at `τ f = 0` each one sends a vector to a multiple of
    that of the moved flag point. So `reglueBase` (the point of
    `Moduli (K ⊕ M)` with those cross ratios) is continuous in `(σ, τ, x)`,
    and `reglueMove` (the same with `z` as the mark `none`, and at a node
    that stays the tree with a new sphere there carrying `none`) is
    continuous in `(σ, τ, x, z)` for `z` in the *thick domain* of `(σ, τ)`:
    the points of the normalization in no open disc
    `ζ f s '' ball (σ f s) ‖τ f‖^{1/2}` with `τ f ≠ 0`. It lies in the
    plumbed domain, and every point of the plumbed curve has a point of it
    over it: of the two points `u`, `u'` with `u u' = τ f` of a neck, one
    has norm at least `‖τ f‖^{1/2}`. On the whole plumbed domain,
    `reglueMove` is not jointly continuous at a node that stays: with
    marks `a`, `b` beyond the node of `f` and `c` on the near side, at
    `τ f = t` and `z` at `u = λ t` with `‖λ‖ > 1`, the cross ratio of
    `(none, a, c, b)` tends, as `t → 0`, to a value that depends on `λ`
    (the point is `u' = 1/λ` of the far side), not to its value on the
    new sphere. On the thick domain `u / τ f` tends to infinity, and the
    limit is that of the new sphere. Both are real-analytic in `(x, z)`
    for `z` in the plumbed domain off the nodes that stay, in the charts
    of decisions 9 and 11; at `σ = 0`, `τ = 0` they are `remarkBase` and
    `remarkMove` at the position of the marks `x`. The plumbing relation holds for
    `reglueMove` because the two points it identifies have the same
    coordinate on the plumbed sphere, and no other pair does, since the
    coordinates of the plumbed domain are injective off the cores. The
    library therefore does not use
    Robbin–Salamon's theorems on universal unfoldings
    ([RobbinSalamon2006], Theorems 5.4–5.6: an unfolding is universal
    exactly when it is infinitesimally universal, a pseudomorphism into
    such an unfolding is holomorphic, and a marked nodal curve has one
    exactly when it is stable). In the analytic model they would give
    the joint smoothness of the remarking from the universality of the
    family. Their Example 6.7 says that the
    projection from $\overline{\mathcal M}_{0,n+1}$ to
    $\overline{\mathcal M}_{0,n}$, with the complex structure that the
    cross ratios of McDuff–Salamon give, is a universal family, without
    a proof in that paper; here that fact is replaced by the computation
    above. From Robbin–Salamon the design takes Remark 3.9 (decision 14)
    and the form of the base and of the family near a node (decision 11),
    which decision 9 proves for the cross-ratio charts.

### Files

New files under `AlgebraicGeometry/Curves/StableCurve/Smooth/`, unless
another path is given, in the namespace `SymplecticGeometry.StableCurve`,
except `GluingChart.lean`.

- `Smooth/Plumbing/CrossRatio.lean`: `TreeCurve.plumb C hC s t`, the plumbing of
  decision 9 with stratum parameters `s` and gluing parameters
  `t : C.Flag → ℂ` (one per node, `C.Flag` being the type of nodes) of a
  stable tree `C` (`hC : C.IsStable`), and `TreeCurve.crossRatios_plumb`: its
  cross ratios as rational functions of `(s, t)` near `0`, equal to
  `C.crossRatios` at `(0, 0)`. It also has `TreeCurve.toModuli`, from
  `TreeCurve.crossRatios_mem_moduliSet`: the cross ratios of a stable tree
  are a limit of configurations.
- `Smooth/Chart/Basic.lean`: `TreeCurve.chartLabels C hC` (the triples and
  quadruples of labels of decision 9), `crossRatioChart C hC : Moduli L → (Fin
  (card L - 3) → ℂ)`; and, in `Smooth/Chart/Homeomorph.lean`, `crossRatioChart_plumb`,
  `plumb_crossRatioChart`: the chart is a homeomorphism of a neighbourhood
  of `C.toModuli` onto an open set, with the plumbing as inverse.
- `Smooth/Moduli.lean`: the `ChartedSpace` and `IsManifold 𝓘(ℝ, _) ∞`
  instances on `Moduli L` (decision 10), scoped to the namespace `Moduli`, with
  `Moduli.contMDiffOn_affineChart_coe`: every coordinate `w ↦ w q` is smooth where
  it is finite, and `contMDiff_forgetHomeomorph`.
- `Smooth/UniversalCurve/Basic.lean`: `curveSmoothLocus L`, the subtype of the
  complement of `nodeLocus L`, with its product charts (decision 11),
  `isSubmersion_proj_curveSmoothLocus`,
  `contMDiff_markSection_curveSmoothLocus` (the sections land in it); and, in
  `Smooth/UniversalCurve/Fibre.lean`, the vertical complex structure and its
  smoothness.
- `Smooth/NodeChart/`: the node charts at `nodeLocus L` (decision 11), in
  `Smooth/NodeChart/Chart.lean`, and `nodalCurveFamily L : NodalCurveFamily _ (Moduli L)
  (Moduli (Option L)) (curveSmoothLocus L)`.
- `Smooth/Remark/`: `remarkBase`, `remarkMove` (decision 16), their
  smoothness off the nodes and continuity through them.
- `Smooth/Plumbing/Branch.lean`: for the branch matrices of decision 16,
  `Z e * !![0, τ f; 1, 0] * adjugate (Z e.rev)` for matrices `Z e` of
  Möbius coordinates at the branches, the transition matrices and the
  vectors of the marks computed with them, polynomial in the parameters.
  The branch matrices themselves, the rank-one statement at `τ f = 0`,
  and `plumbingMatrix` as the case of affine coordinates centred at the
  flag points are in `Smooth/Plumbing/Matrix.lean`.
- `Smooth/Reglue/Basic.lean`: `reglueBase`, `reglueMove` (decision 16), the
  continuity of `reglueBase` in all parameters and of `reglueMove` in all
  parameters and the point of the thick domain, their smoothness in the
  marks and the point on the plumbed domain off the nodes that stay, the plumbing
  relation, and their values `remarkBase` and `remarkMove` at `σ = 0`, `τ = 0`.
- `Geometry/Symplectic/StableMap/TreeCurve.lean`, which exists: add
  `exists_treeCurve_iso_of_isStableDomainCurve` (decision 14), the
  converse of the conversion that the file has.
- `Geometry/Symplectic/StableMap/GluingChart.lean`:
  `CurveChart.Remarking`, `CurveChart.BranchCoordinates`,
  `CurveChart.Regluing` with `Regluing.base_center` and
  `Regluing.toUnfolding`, `CurveChart.regluingOfIsEmpty`,
  `CurveChart.IsGluingChart` (remarkings, gluing coordinates and
  regluings),
  `CurveChart.IsGluingChart.hasUnfoldings`
  and `isGluingChart_threePointedSphereChart` (decision 15), in the
  namespace `SymplecticGeometry`.
- `Geometry/Symplectic/StableMap/GenusZeroChart/Basic.lean`:
  `genusZeroChart r : CurveChart 0 2 r` for `1 ≤ r` (decisions 12 and
  13), whose group is `Equiv.Perm (Fin r)`; the equivalence that the
  covering clause asks for, `genusZeroChartPermEquiv r :
  (genusZeroChart r).Γ ≃* Equiv.Perm (Fin r)`, with
  `genusZeroChart_fibreIso_perm : ((genusZeroChart r).fibreIso γ b).perm =
  genusZeroChartPermEquiv r γ`; and `surjective_classify_genusZeroChart`
  (decision 14).
- `Geometry/Symplectic/StableMap/GenusZeroChart/Regluing.lean`:
  `genusZeroRegluing`, a regluing of `genusZeroChart r` at every point of
  its base for every choice of Möbius coordinates, read from
  `reglueBase` and `reglueMove` through `genusZeroRemarkPair`, as
  `GenusZeroChart/Remarking.lean` reads the remarking; and, in
  `Geometry/Manifold/Instances/OnePoint/`, unless the library or Tau Ceti
  has it by then, that a holomorphic bijection of `OnePoint ℂ` is the
  action of an element of `PGL(2, ℂ)`, which gives the matrices `Z e`.
- `Geometry/Symplectic/StableMap/GenusZeroChart/Gluing.lean`:
  `isGluingChart_genusZeroChart` (decision 16), and with
  `IsGluingChart.hasUnfoldings`, `hasUnfoldings_genusZeroChart`.

The names may change in review where a statement reads better under
another; the declarations of `GluingChart.lean` and `GenusZeroChart/`
are the ones *Hamiltonian Floer cohomology* uses.

### Building issues of the smooth charts

In this order, as sub-issues of #22569. Sizes are estimates.

| # | Issue | Files | Blocked by | Size |
|---|---|---|---|---|
| 9 | Plumbing of a stable tree with independent gluing parameters | `Smooth/Plumbing/CrossRatio.lean` | — | 450 |
| 10 | Cross-ratio charts and their inverses | `Smooth/Chart/Basic.lean` | 9 | 450 |
| 11 | The smooth structure of `Moduli L` and smooth relabelling | `Smooth/Moduli.lean`, `Smooth/Relabel.lean` | 10 | 350 |
| 12 | The smooth locus of the universal curve, the projection, the sections and the fibre structure | `Smooth/UniversalCurve/` | 11 | 450 |
| 13 | Node charts and the family of nodal curves | `Smooth/NodeChart/` | 12 | 400 |
| 14 | Stable genus-zero curves are trees | `StableMap/TreeCurve.lean` | — | 300 |
| 15 | The gluing condition on charts | `StableMap/GluingChart.lean` | — | 300 |
| 16 | The chart `genusZeroChart r` and its covering clause | `StableMap/GenusZeroChart/Basic.lean` | 13, 14 | 450 |
| 17 | Remarking the universal curve | `Smooth/Remark/` | 12 | 400 |
| 18 | The gluing condition for `genusZeroChart r` | `StableMap/GenusZeroChart/Gluing.lean` | 13, 15, 16, 17 | 350 |
| 19 | #28415: the regluing of a chart, `CurveChart.Regluing` | `StableMap/GluingChart.lean` | — | 400 |
| 20 | #28416: regluing the universal curve in cross ratios (may be split, `Smooth/Plumbing/Branch.lean` first) | `Smooth/Plumbing/Branch.lean`, `Smooth/Reglue/Basic.lean` | 17 | 700 |
| 21 | #28417: the regluing clause of `IsGluingChart` and its proof for `genusZeroChart r` (may be split, the Möbius coordinates first) | `StableMap/GluingChart.lean`, `GenusZeroChart/Regluing.lean`, `GenusZeroChart/Gluing.lean` | 19, 20 | 500 |

Issues 9, 14 and 15 can start at once. Two issues of *Hamiltonian Floer
cohomology* use `CurveChart.IsGluingChart`, so they wait for issue 15:
#17495 (`Gluing/LocalModel.lean`, row 8 of its table) and #17498
(`Cohomology/Atlas.lean`, row 9). Row 23 of that table,
`Floer.genusZeroCharts` and
`Floer.genusZeroChartHypothesis_genusZeroCharts` in
`Cohomology/Atlas.lean` (Decision 11 there), waits for issues 16, 18
and 21 and for #17498. Rows 19 to 21 are the parts of #28410; the
building issue of `Gluing/ChartPoint.lean` of *Hamiltonian Floer
cohomology* uses the regluing clause, so it waits for row 21. The open
issues that state the four Floer milestones in
their final form wait for row 23: #17504 (`Cohomology/Basic.lean`),
#17517 (`SmallHamiltonian.lean`), #17523 (`Calculation.lean`) and
#17527 (`Floer/Arnold.lean`). No other building issue of *Hamiltonian
Floer cohomology* waits for this part.

The split of #22569 along this table also creates the issue of row 23,
as a sub-issue of #22569: #17353 has already been split, and its job
does not come back for that row. The split sets issue 15 as a blocker of
#17495 and #17498, and the issue of row 23 as a blocker of #17504,
#17517, #17523 and #17527.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*,
  2nd ed.][McDuffSalamon2012], Appendix D (stable curves of genus zero and
  their description by cross ratios).
* [J. Pardon, *An algebraic approach to virtual fundamental
  cycles on moduli spaces of pseudo-holomorphic curves*][Pardon2016],
  Section 9.2 (the use of Deligne–Mumford spaces in the atlas on stable
  maps).
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford
  orbifold*][RobbinSalamon2006], arXiv:math/0407090 (the local model of a
  node and the gluing parameters as coordinates of the base).
