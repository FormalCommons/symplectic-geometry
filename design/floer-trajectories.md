# Floer trajectories

The detailed design of part 73 of `DESIGN.md`, *Floer trajectories*. It
covers four items of #17329, the first at the revision that #23446
releases:

- *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`;
  #17329 took `D7YBY@4`), a definition;
- *Gromov topology on the space of Floer trajectories* (`96N76`,
  `4YYDM@2`), a definition;
- *The space of Floer trajectories is Hausdorff* (`F4NH9`, `T14QM@1`);
- *Compactness of the space of Floer trajectories* (`P9E7N`, `C2S2Q@1`).

The items cite Pardon [Pardon2016], Definitions 10.1.1–10.3.2, Pardon
[Pardon2019], Definition 2.23, Lemma 2.26, Theorem 2.27 and §2.10, and
Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder
[BourgeoisEliashbergHoferWysockiZehnder2003], Theorems 10.1 and 10.2. The
milestones below were compared with these results, read in arXiv
1309.2370v6 (Pardon2016, §10.1–10.3), arXiv 1508.03873v4 (Pardon2019,
Definition 2.23 to Theorem 2.27) and arXiv math/0308183, the journal's
typesetting (BEHWZ, §10). None says less than its source. Pardon works on
any closed $M$, as this design does. His trajectories run the other way
in $s$, and he fixes no sign of $X_H$ or of the action; the design follows
the plan's conventions. Lemma 2.26 of Pardon2019 claims Hausdorffness
alone, which `F4NH9` contains. The compactness theorems of BEHWZ and
Pardon2019 give compact moduli spaces and finitely many nonempty types
below an energy bound, which `Compactness.lean` states.

All Tau Ceti declarations named below were checked, when they were added
here, against the versions then pinned: at first Tau Ceti
`ee9a02b7a01f` and its Mathlib. Paths of Tau Ceti files are
relative to `.lake/packages/TauCeti/TauCeti/`; the library's files are under
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/`, and their
declarations are in the namespace `SymplecticGeometry.Floer`.

Throughout, `M` is a closed symplectic manifold: a compact boundaryless
manifold modelled on `I : ModelWithCorners ℝ E E`, `[FiniteDimensional ℝ E]`,
`[T2Space M]`, with `ω : TauCeti.SmoothTwoForm I M` and `hω : ω.IsSymplectic`.
`M` need not be connected: the disc classes of `Orbit.lean` form a torsor
under all spherical classes for every closed `M`, and the action and the
grading are defined there without connectedness. Only the map onto Tau
Ceti's `CappedOrbit` with its translations, whose `VAdd` instance Tau Ceti
gives only on a path-connected space (`Floer/Cap/Orbit.lean`), takes
`[PathConnectedSpace M]`. The dimension of `M` is `2n`, with
`n = finrank ℝ E / 2`.

## Signs: the plan against Tau Ceti

The plan's sign page (`RASC0`) defines $X_H$ by $\iota(X_H)\omega=-dH$.
Tau Ceti's `TauCeti.SmoothTwoForm.IsHamiltonianVectorField` and
`hamiltonianVectorField` use $\iota(X_H)\omega=dH$. So, as the conventions
of `DESIGN.md` say, the plan's $X_{H_t}$ is Tau Ceti's field of $-H_t$, and
every statement of this part is written for the plan's $H$, passing $-H$ to
Tau Ceti. With this one change:

- **The Floer equation.** The plan's equation
  $\partial_su+J(\partial_tu-X_{H_t}(u))=0$ is Tau Ceti's equation of a Floer
  cylinder (`Floer/CylinderAction.lean`, `Floer/Trajectory/Compactness/`) for
  the Hamiltonian $-H$, with the same $J$ and the same $(s,t)$. No
  reflection of the domain is needed.
- **The action.** Tau Ceti's capped action
  `TauCeti.Floer.CappedOrbit.action` is $\int D^*\omega+\int_0^1\mathrm{Ham}(t,x(t))\,dt$
  for a disc $D$ swept from its centre to $x$
  (`CappedOrbit.action_mk_homotopyClass`, `Floer/Cap/Orbit.lean`). With
  $\mathrm{Ham}=-H$ it is minus the plan's action
  $a(x,\bar x)=\int H_t(x)\,dt-\int\bar x^*\omega$, the discs having the
  same orientation. Tau Ceti's action increases along a Floer cylinder
  (`TauCeti.SymplecticForm.hamiltonianAction_le_hamiltonianAction`), so the
  plan's decreases, as `RASC0` says, and Tau Ceti's energy identity
  `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub`
  reads $E=a(q)-a(p)$ for a cylinder from $q$ at $s=-\infty$ to $p$ at
  $s=+\infty$.
- **Recapping.** The plan lets $h\in\pi$ act by $(x,\bar x)\mapsto(x,\bar x-h)$,
  which raises $a$ by $\omega(h)$. Tau Ceti's `SphericalCapClass` glues a
  class at the centre and lowers Tau Ceti's action by its area
  (`SphericalCapClass.action_vadd`), so the plan's $h$ is Tau Ceti's
  `SphericalCapClass` translation by the class of $h$, and
  `OrbitCapClass` translation by its negative
  (`OrbitCapClass.toSphericalCapClass_vadd`).
- **The grading.** Tau Ceti's `CappedOrbit.grading` $\mu$ is $+\mathrm{CZ}$
  and equals $\operatorname{ind}_p(F)-n$ at the constant orbits of
  $\varepsilon F$ for a small multiple of a Morse function $F$
  (`CappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex_sub`,
  `Floer/Cap/ConstantOrbit.lean`). For the plan's $H=\varepsilon f$ Tau Ceti
  sees $-\varepsilon f$, and gives $n-\operatorname{ind}_p(f)$. So the
  plan's grading is $\operatorname{gr}=n-\mu$, the cochain degree of
  Tau Ceti's `Floer/Grading.lean`; it has the plan's recapping law
  $\operatorname{gr}(hp)=\operatorname{gr}(p)+2\langle c_1,h\rangle$ and the
  plan's normalization.
- **The differential.** Trajectories of type $(\sigma,p,q)$ have $p$ at
  $s=+\infty$ and $q$ at $s=-\infty$, as in `D7YBY`; this part has no
  differential, and *Hamiltonian Floer cohomology* uses the direction of the
  plan.

Since every statement keeps the plan's convention, no entry of `ERRATA.md`
is needed for signs.

## What there is, and what is missing

Tau Ceti has the analysis of a single Floer cylinder and of sequences of
them, for one pair $(J,H)$ or for data that depend on $s$ only on a compact
window:

- **Orbits and caps** (`Geometry/Manifold/Flow/Periodic.lean`,
  `Floer/Cap/Loop.lean`, `Floer/Cap/Orbit.lean`, `Floer/SphericalPeriodGroup.lean`):
  `TauCeti.contractiblePeriodicSolutions`, `TauCeti.orbitLoop`, the raw caps
  `TauCeti.Floer.RawCap`, the cap classes `TauCeti.Floer.SphericalCapClass`
  and `OrbitCapClass`, `TauCeti.Floer.CappedOrbit` with `action`,
  `grading`, `action_vadd`, `grading_vadd`, and the spherical classes
  `TauCeti.sphericalClasses` (`AlgebraicTopology/Homotopy/Hurewicz/Spherical.lean`);
  finiteness of the orbits of a nondegenerate Hamiltonian,
  `TauCeti.SmoothTwoForm.IsNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField`
  (`Geometry/Symplectic/Hamiltonian/PeriodicOrbit.lean`).
- **Energy** (`Floer/Manifold.lean`, `Floer/Manifold/Integral.lean`,
  `Floer/CylinderAction.lean`): the energy density
  `TauCeti.SmoothTwoForm.floerEnergyDensity`, its nonnegativity under
  tameness, the energy identity with curvature
  (`IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral`
  for $s$-dependent data) and the curvature of $K=H_{(s,t)}dt$,
  `SmoothTwoForm.hamiltonianCurvature_eq_deriv_mul_of_eventuallyEq`.
- **Compactness off bubbling points and bubbles**
  (`Floer/Trajectory/Compactness/Closed.lean`, `Regularity.lean`,
  `Bubble.lean`, `Floer/Compactness/`): for data of period one in $t$ and
  independent of $s$ outside a compact window, a subsequence converges off
  finitely many points, and each bubbling point carries a holomorphic plane
  of area at least a fixed quantum; Gromov's graph construction
  (`Floer/Graph/Manifold.lean`, `TauCeti.SmoothTwoForm.floerGraphAlmostComplex`)
  and removable singularities (`Floer/RemovableSingularity/`).
- **Bubble trees** (`Floer/Rescaling/Tree.lean`, `Floer/Rescaling/Concentration.lean`,
  `Floer/Compactness/Attachment.lean`, `Neck.lean`, `Sphere.lean`): at a
  point where the energy of Floer solutions concentrates, a subsequence
  carries a finite tree of rescaling levels, each a $J_0$-holomorphic sphere
  for the structure frozen at that point
  (`TauCeti.SmoothTwoForm.IsBubbleLevel`, `IsBubbleTree`,
  `IsNondegenerate.exists_pos_forall_exists_isBubbleTree` and
  `IsNondegenerate.exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball`);
  bubbles for data depending on a parameter, with quanta chosen before the
  sequence (the `_parametric` theorems of `Concentration.lean`); no energy
  in the necks and attachment of a bubble at its bubbling point
  (`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt`,
  `IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus`); and
  finite-area planes closed up to smooth spheres
  (`IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint`).
- **Nodal curves and stability** (`AlgebraicGeometry/Curves/NodalGluing/`,
  `Geometry/Symplectic/Manifold/PrestableMap/Stability.lean`): nodal curves
  glued at flag pairs, `TauCeti.NodalGluing.FlagPairData` with `GluedCurve`
  and marks `Marking` with their special points `Marking.specialPoints`;
  isomorphisms that fix ordered marks and permute auxiliary ones,
  `AuxiliaryIso`, `AuxiliaryAut` and `AuxiliaryAut.auxiliaryPerm`, and the
  colour-preserving ones, `AuxiliaryIso.PreservesColors` and
  `AuxiliaryAut.partitioned` with `blockPerm`
  (`PartitionedAuxiliaryMarks.lean`); the isotropy group of a map from such
  a curve, `AuxiliaryAut.isotropy` (`MapGroupoid.lean`), with
  `AuxiliaryAut.finite_isotropy_of_forall_finite_setOf`,
  `finite_fixingSubgroup_of_finite_isotropy` and
  `two_lt_encard_specialPoints_of_finite_isotropy`; and the stability
  theorem for prestable maps, `TauCeti.IsPrestableMap.finite_isotropy_iff`.
  *Stable curves* bundles the genus-zero case as `StableCurve.TreeCurve`.
- **Breaking** (`Floer/Breaking/Manifold.lean`,
  `Floer/Trajectory/Compactness/Breaking.lean`, `BrokenLimit.lean`,
  `JunctionOrbit.lean`, `Convergence.lean`): translates along a neck
  converge to an orbit, levels are selected at regular action values and
  meet at the neck orbits; and, for weakly exact $\omega$, the full
  convergence of a sequence of cylinders to a broken trajectory
  (`SmoothTwoForm.IsNondegenerate.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`).
- **Implicit atlases** (`Topology/ImplicitAtlas/Basic.lean`): the fields of
  `TauCeti.ImplicitAtlas.Core` (Kuranishi maps, footprint maps, regular
  loci, actions of $\Gamma_I$), whose types the thickened spaces of this
  part are built to fill.
- **Mathlib**: simplicial sets (`SSet`, `SSet.boundary`), the Vietoris
  topology on `TopologicalSpace.NonemptyCompacts`
  (`Mathlib/Topology/Sets/VietorisTopology.lean`) with
  `IsCompact.nhds_hausdorff_eq_nhds_vietoris`
  (`Mathlib/Topology/UniformSpace/Closeds.lean`), `isOpen_iSup_iff` and
  `TopologicalSpace.coinduced`.

Missing, and built here: the families of data over simplices; the plan's
capped orbits with the full group $\pi$ (Tau Ceti's `CappedOrbit` divides
caps by the kernel of area and $c_1$, a quotient of the plan's); the
cylinders of a trajectory's domain with their coordinates, on top of Tau
Ceti's nodal curves; trajectories over a broken flow line on a simplex,
with $s$-dependent data along each level; their thickenings; the Gromov
topology; and the compactness theorem for a general closed $M$. Tau Ceti
has the broken limit only for weakly exact $\omega$, and its bubble tree
does not record ghost levels, the absence of energy in the necks between
levels, or the attachment of each level, nor does it assemble the tree
into a nodal domain or follow data that vary along a broken flow line.

## Classes of loops and of cylinders (`D7YBY@5`)

#23446 releases `D7YBY@5`, which replaces `D7YBY@4`. The earlier revision
took only contractible solutions, capped by disc classes, with the image
$\pi$ of $\pi_2(M)$ acting. The new one defines trajectories between any two
periodic solutions, without cappings, each carrying a class of cylinders
from one loop to the other. It caps the solutions of each free homotopy
class $c$ of loops by classes of cylinders from a chosen reference loop
$z_c$, with a symplectic trivialization along $z_c$, and lets the group
$\Gamma_c\subset H_2(M;\mathbb Z)$ of the classes of tori over $c$ act. The
old setting is the class of constant loops of a connected $M$. This section
gives what that adds to the part and what it changes; the file sections
below still describe the merged files as built for `D7YBY@4`, and the
refactor named at the end brings them to this section.

The cappings by cylinders, the reference loops and their trivializations
follow Ginzburg–Gürel [GinzburgGurel2016], §2.1 and §3.2, read in the TeX
source of arXiv:1503.07145v2. They take two cappings to be equivalent when
$c_1$, and so $\omega$ under their monotonicity assumption, vanishes on the
glued torus; the plan asks that the torus be zero in $H_2(M;\mathbb Z)$, a
finer relation that needs no assumption on $M$, and the design follows the
plan. Pardon [Pardon2016], §10.1, read in the TeX source of
arXiv:1309.2370, works only with null-homotopic loops and disc classes:
the case of the constant class of a connected $M$, which `D7YBY@5`
contains.

### What exists

- Tau Ceti: the free homotopy classes of loops are the path components
  `ZerothHomotopy C(Circle, X)` of the free loop space (the library reads
  them on `AddCircle (1 : ℝ)` through `AddCircle.homeomorphCircle`), with
  `TauCeti.freeLoopComponentBase` (the component of $M$ that a class lies
  over) and `TauCeti.freeLoopComponentsEquivSigma`
  (`AlgebraicTopology/FundamentalGroup/FreeLoop.lean`); the fundamental class
  of the parameter torus, `TauCeti.addCircleProdFundamentalClass`, with the
  signs of its reflections and of the swap of its factors
  (`AlgebraicTopology/Singular/AddCircle.lean`); all periodic solutions,
  `TauCeti.periodicSolutions X 1`, and their finiteness,
  `TauCeti.finite_periodicSolutions` and
  `IsNondegenerate.finite_periodicSolutions_hamiltonianVectorField`; the area
  of a cylinder swept by a smooth map of period one, with the lift of caps
  along a free homotopy of loops (`Floer/Cap/FreeHomotopy.lean`,
  `Floer/Cap/Transport.lean`); and the Conley–Zehnder index of the
  linearized flow read in a symplectic frame along a loop,
  `TauCeti.SmoothTwoForm.frameConleyZehnderIndex`
  (`Geometry/Symplectic/Manifold/ConleyZehnder.lean`,
  `Floer/Cap/TrivializedLoop.lean`).
- Tau Ceti: the torus swept by a loop of free loops. For `γ : C(Circle, X)`,
  `TauCeti.freeLoopTorusClassHom X γ : Additive (HomotopyGroup (Fin 1)
  C(Circle, X) γ) →+ H₂(X; ℤ)` sends a loop of free loops at `γ` to the
  class of the torus it sweeps; its range is the plan's $\Gamma_c$ for the
  class `c` of `γ`. `TauCeti.range_freeLoopTorusClassHom_const` says that at
  a constant loop that range is the range of
  `HomotopyGroup.hurewiczIntHom X x 1`,
  and `TauCeti.freeLoopTorusClassHom_const_mem_sphericalClasses` that it is
  spherical (`AlgebraicTopology/Homotopy/LoopSpace/TorusClass.lean`).
  `TauCeti.freeLoopTorusMap ℓ` is the torus swept by a circle `ℓ` of free
  loops, with the loop coordinate first and the parameter second, and
  `TauCeti.freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap` and
  `TauCeti.exists_freeLoopTorusClassHom_eq_singularHomologyMap` identify the
  torus class with the push-forward
  `ContinuousMap.singularHomologyMap ℤ 2 f (addCircleProdFundamentalClass 1 1)`
  of the parameter torus along that map `f`
  (`AlgebraicTopology/Homotopy/LoopSpace/ParameterTorus.lean`).
- Mathlib and Tau Ceti: Mathlib models cylinders joining `x` and `y` as
  `ContinuousMap.Homotopy x y`, with `Homotopy.refl`, `.trans`, `.symm`,
  `apply_zero` and `apply_one`; `ContinuousMap.homotopic_iff_joined`
  (Tau Ceti, `Topology/Homotopy/Homotopic/With.lean`) says that two maps are
  homotopic iff they are joined in the mapping space. Tau Ceti's ordered
  triangulation of a singular cube, `TauCeti.SingularCube.orderedChain` with
  `TauCeti.SingularCube.orderedChain_two` for a square cut into two
  simplices (`AlgebraicTopology/Singular/Cubical/Triangulation/Chains.lean`,
  `Square.lean`), gives the singular `2`-chain of a cylinder.
- Tau Ceti's cylinder classes of `Floer/Cap/Cylinder.lean` are differences
  of caps of contractible orbits in its period group, not classes of
  cylinders between two arbitrary loops, and its caps
  (`RawCap`, `SphericalCapClass`) need contractible loops. Neither Tau Ceti,
  Mathlib nor the library has classes of cylinders between loops in the
  plan's sense, or reference loops.

### New files

The Tau Ceti declarations of this subsection and the next two were checked
against Tau Ceti `9417c6f053b8`; paths are under `TauCeti/` there.

- `SymplecticGeometry/AlgebraicTopology/Singular/CylinderClass/Basic.lean`, in the
  namespace `SymplecticGeometry`: pure topology, for `X : Type` (Tau Ceti's
  torus API, `freeLoopTorusClassHom` and the lemmas of `ParameterTorus.lean`,
  takes `Q : Type`) and loops `x y : C(AddCircle (1 : ℝ), X)`. Tau Ceti's
  torus API reads loops on `Circle` and parametrizes the torus by
  `UnitAddCircle`, which is `AddCircle (1 : ℝ)`; a loop moves between
  `AddCircle 1` and `Circle` by `AddCircle.freeLoopHomeomorphCircle X`,
  Mathlib's `Homeomorph.arrowCongr` of
  `AddCircle.homeomorphCircle one_ne_zero` and `Homeomorph.refl X`
  (evaluated by `AddCircle.freeLoopHomeomorphCircle_apply` and
  `AddCircle.freeLoopHomeomorphCircle_symm_apply`), its path component by Tau Ceti's
  `Homeomorph.zerothHomotopyCongr`, and a loop of free loops by composing
  with that homeomorphism, whose swept torus
  `TauCeti.freeLoopTorusMap_comp_freeLoopHomeomorphCircle`
  (in this library, `SymplecticGeometry/AlgebraicTopology/Homotopy/LoopSpace/ParameterTorus.lean`)
  evaluates;
  nothing in the part restates them.
  - The chains. The circuit chain of a loop is the push-forward of
    `TauCeti.AddCircle.circuitSimplex`, with boundary zero by
    `TauCeti.AddCircle.singularChains_d_circuitSimplex`. The chain of a
    homotopy `w : ContinuousMap.Homotopy x y` is the ordered triangulation
    `TauCeti.SingularCube.orderedChain` of its square, with the homotopy
    parameter first and the loop coordinate second; by
    `TauCeti.SingularCube.orderedChain_boundary` its boundary is the circuit
    chain of `y` minus that of `x`.
  - `CylinderClass x y`: the quotient of `ContinuousMap.Homotopy x y` by
    `w ~ w'` iff the cycle `chain w - chain w'` is zero in $H_2(X;\mathbb Z)$;
    transitivity is the additivity of homology. Classes live in the object
    `H₂(X; ℤ)` of `singularHomologyFunctor` that Tau Ceti's torus classes
    use, which is by definition
    `((singularChains ℤ).obj (TopCat.of X)).homology 2`, where Tau Ceti's
    kernel classes and `ContinuousMap.singularHomologyMap` land; Tau Ceti's
    `TauCeti.singularHomologyFunctor_obj_obj` states that identification.
    API: `mk`, `mk_eq_mk_iff`,
    `mk_eq_mk_of_homotopic` (homotopies that are homotopic relative to the
    two ends have one class), `CylinderClass.refl`, `CylinderClass.trans`
    (the plan's concatenation, without notation, so that `+ᵥ` below is the
    only operation written as a sum) with associativity and `refl` as unit,
    `CylinderClass.symm` with `trans_symm`, and `CylinderClass.nonempty_iff`,
    from `ContinuousMap.homotopic_iff_joined`: there is a cylinder from `x`
    to `y` iff the two loops lie in the same class of
    `ZerothHomotopy C(AddCircle 1, X)`. So a trajectory between solutions
    in different classes has no class to carry, and there is none, as the
    plan says.
  - `ContinuousMap.Homotopy.cylinderHomologyClass_eq_singularHomologyMap`: the class of
    `chain w - chain w'` is the push-forward of
    `TauCeti.addCircleProdFundamentalClass 1 1` along the torus glued from
    `w` followed by `w'` reversed, read with the homotopy parameter first;
    so the relation is the plan's. This fixes the sign used in the rest of
    the part.
  - `torusClasses c`, for `c : ZerothHomotopy C(AddCircle 1, X)`: the
    plan's $\Gamma_c$, defined without a representative as the supremum
    over the loops `γ` of `c` of the ranges of
    `TauCeti.freeLoopTorusClassHom X γ` (with `γ` read on `Circle`), with
    `mem_torusClasses_iff` and `torusClasses_eq_range`: for every loop of
    `c` the supremum is the range at that loop. Tau Ceti has no lemma that
    moves this range along a path of free loops; the file gets it from
    cylinder classes instead: a class of cylinders from `x` to itself is a
    loop of free loops at `x`, the class of its chain is its Tau Ceti
    torus class up to sign (the glued torus has the homotopy parameter
    first and Tau Ceti's the loop coordinate first, and
    `TauCeti.singularHomologyMap_prodSwap_addCircleProdFundamentalClass`
    gives the sign), and conjugating by a cylinder from `x` to
    `y` changes neither the chain class nor, so, the range.
    API: for loops `x y` in `c`, in the sibling `CylinderClass/Torsor.lean`,
    `CylinderClass.equivTorusClasses x :
    CylinderClass x x ≃ torusClasses ⟦x⟧`, sending `mk w` to the class of
    `chain w - chain (refl x)`, and the `AddTorsor (torusClasses ⟦x⟧)
    (CylinderClass x y)`, an instance under `[Nonempty (CylinderClass x y)]`
    (Mathlib's `AddTorsor` has a point; `CylinderClass.nonempty_iff`), with
    the plan's translation $\beta\mapsto\beta+h$: the class of
    `chain (h +ᵥ β) - chain β` is `h`. The torsor is indexed by
    `torusClasses ⟦x⟧`; `torusClasses_congr` (equal classes give equal
    subgroups) moves it to any `c` with `⟦x⟧ = c`.
    `torusClasses_const`: for the class of the constant loop at `m`, the
    group is the range of `HomotopyGroup.hurewiczIntHom X m 1`, from
    `TauCeti.range_freeLoopTorusClassHom_const`;
    `torusClasses_const_eq_sphericalClasses`: it is `sphericalClasses X 1`
    when `X` is path connected (`TauCeti.sphericalClasses_eq_range`);
    `range_hurewiczIntHom_le_torusClasses`: that range lies in $\Gamma_c$
    for every class `c` over the component of `m`; and the plan's example
    on `AddCircle 1 × AddCircle 1`: $\Gamma_c=0$ for the constant loops
    and $\Gamma_c=H_2$ for the class of $t\mapsto(t,0)$.
  - Tau Ceti's closest analogues are its seamed covers,
    `TauCeti.Floer.TorusClassCover` and `ReferenceCylinderCover`
    (`Geometry/Symplectic/Floer/Seamed/`), `TauCeti.Floer.CapCover`
    (`Geometry/Symplectic/Floer/Cap/Cover.lean`) and the covers of
    `AlgebraicTopology/UniversalCover/Classification/AdditiveKer.lean`. They
    are not reused: their tori are classes in $H_2$ of a mapping torus, and
    their torsors are fibres of covering spaces, which need local path
    connectedness. The module docstring names them, and credits them if a
    proof follows one.
- `Moduli/ReferenceLoop.lean`: `Floer.ReferenceLoops I ω`, a structure extending
  `TauCeti.PathComponentBasepoints C(AddCircle 1, M)` with, for every
  `c : ZerothHomotopy C(AddCircle 1, M)`, its basepoint `point c`
  (`mk_point : ⟦point c⟧ = c`) smooth, and a symplectic frame along it,
  `frame c t : G ≃L[ℝ] TangentSpace I (point c t)` for `t : unitInterval`,
  with `TauCeti.SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm G)`
  and `frame_zero : ∀ v, frame c 0 v = frame c 1 v`, where
  `G = EuclideanSpace ℂ (Fin (finrank ℝ E / 2))`, the model of Tau Ceti's
  `IsSmoothBasedCap.conleyZehnderIndex`; and, when `c` contains a constant
  loop, `point c` and `frame c` are constant. `Floer.ReferenceLoops.nonempty`:
  smooth loops come from Whitney approximation
  (`ContinuousMap.exists_contMDiff_homotopic_of_isCompact_closure_range`,
  `Geometry/Manifold/SmoothApprox/Basic.lean`), and periodic frames from
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticFrame_loop`,
  which takes a periodic unitary frame for a compatible structure. The file needs
  only `ZerothHomotopy` and frames, not `CylinderClass/Basic.lean`.
- `Moduli/LoopCappedOrbit.lean`: for `R : Floer.ReferenceLoops I ω`, a class
  `c`, and `X t = ω.hamiltonianVectorField (-(H t))` as in `Orbit.lean`,
  `Floer.LoopCappedOrbit R H c`, the plan's $\mathcal P^c_H$: pairs of a
  solution `x` in `TauCeti.periodicSolutions X 1` whose loop lies in `c`
  and a capping in `CylinderClass (R.point c) x`. API:
  - smooth representatives: `CylinderClass.exists_isSmoothCylinder`
    (`AlgebraicTopology/Singular/CylinderClass/Smooth.lean`), every
    class between two smooth loops is `mk` of a homotopy that is the
    restriction of a `TauCeti.IsSmoothCylinder`, from Tau Ceti's smoothing
    of paths of seamed paths `TauCeti.exists_contMDiff_seamed_homotopic` and
    `CylinderClass.mk_eq_mk_of_homotopic`;
  - the action of `torusClasses c` (through `torusClasses_congr` and
    `R.mk_point c`) by $h\cdot(x,\bar x)=(x,\bar x-h)$ (`vadd_fst`,
    `vadd_snd`), free, whose orbits are the solutions in `c`, and
    `Floer.LoopCappedOrbit.finite_quotient` for nondegenerate $H$;
  - `action`, $\int_0^1H_t(x(t))\,dt-\int\bar x^*\omega$ on a smooth
    representative, with `action_vadd`, which adds the period of $\omega$
    on $h$; see *Chern numbers and areas of tori* below;
  - `grading`, `n - round CZ` for the Conley–Zehnder index of the
    linearized flow read in the frame of `R` carried over the cylinder; see
    *The frame over a cylinder* below. It has the normalization of
    `DiscCappedOrbit.grading`, `grading_vadd` (adds $2c_1(h)$), and the
    normalization for a $C^2$-small Morse function on the constant classes;
  - `Floer.LoopCappedOrbit.changeReference`: for two choices `R`, `R'`, a
    bijection that commutes with `torusClasses c`, adds a constant to the
    action and an even constant to the grading. `CappedTrajectoryModuli.lean`
    has the lemma that it preserves `Floer.cappedTrajectoryModuli`
    (`Floer.cappedTrajectoryModuli_changeReference`);
  - for the class `c` of the constant loops of a component, the comparison
    `Floer.LoopCappedOrbit.toDiscCappedOrbit` with the merged
    `DiscCappedOrbit` of `Orbit.lean`, taken with `-chernHomologyHom` and
    `-closedFormSingularHomologyPeriod ω'` as its Chern and area homomorphisms:
    injective, equivariant along `h ↦ -h` on
    `torusClasses c ≤ sphericalClasses M 1`, preserving action and grading,
    and bijective when `M` is path connected; see *Chern numbers and areas
    of tori* below for the signs. Tau Ceti's
    `TauCeti.freeLoopTorusClassHom_map` and
    `TauCeti.freeLoopTorusClassHom_eq_hurewiczIntHom` identify the torus
    class of a self-cylinder of a constant loop with the Hurewicz class of
    the sphere it closes up to. `Orbit.lean` stays, and the normalization
    and the old constant-orbit results are read through this comparison.

### The frame over a cylinder

Tau Ceti carries the frame itself
(`Geometry/Symplectic/Manifold/ConleyZehnder/Cylinder.lean`). For a smooth
cylinder `u` from a loop `γ` to a reference loop `γ₀`
(`TauCeti.IsSmoothCylinder I γ γ₀ u`: `u (0, t) = γ t` for all `t`,
`u (1, t) = γ₀ t` and `u (s, 1) = u (s, 0)` on the unit interval) and a
periodic symplectic frame `φ₀` along `γ₀`, a frame of the cylinder extending
`φ₀` (`TauCeti.SmoothTwoForm.IsCylinderFrame`) exists
(`TauCeti.IsSmoothCylinder.exists_isCylinderFrame`), and
`TauCeti.IsSmoothCylinder.conleyZehnderIndex` is the index
`TauCeti.SmoothTwoForm.frameConleyZehnderIndex` of a family `Φ` along `γ`
read in its restriction to `γ`; it does not depend on that frame
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq`). Nothing of this is
redone here.

The part's cappings run from `R.point c` to `x`, and Tau Ceti's cylinders the
other way. So `LoopCappedOrbit.grading` sends `(x, x̄)` to
`n - round (hu.conleyZehnderIndex hω.isNondegenerate (R.isSymplecticFrame c)
(R.frame_zero c) hΦ hΦσ)`, where `u` is a smooth representative of
`CylinderClass.symm x̄` (from `exists_isSmoothCylinder`), `γ₀` the periodic
extension of `R.point c`, and `Φ = TauCeti.linearizedFlowAlong` along `x`,
with `TauCeti.continuous_linearizedFlowAlong` and
`TauCeti.SmoothTwoForm.eval₂_linearizedFlowAlong` for its hypotheses. As in
`DiscCappedOrbit.grading`, the index is rounded before the function is shown
to be well defined, and `n` is `finrank ℝ E / 2`.

Why it depends only on the class: for two smooth cylinders `u`, `u'` from
`x` to `γ₀`, Tau Ceti's cylinder-change law
`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber`
(`Geometry/Symplectic/Manifold/ConleyZehnder/Torus.lean`) says that the two
indices differ by twice the torus clutching number
`TauCeti.torusClutchingNumber` of the tangent bundle, for any tame almost
complex structure, on the torus `rectangleTrans (u ∘ Prod.map (1 - ·) id)
u'`. The next subsection turns that number into the Chern homomorphism of
the class of the glued torus, which is zero when `u` and `u'` represent the
same class, by `cylinderHomologyClass_eq_singularHomologyMap`. For `x̄ - h` in place of `x̄` the
same law gives `grading_vadd`. On spherical classes `chernHomologyHom` is
minus the `chern` that `DiscCappedOrbit` is given, so `toDiscCappedOrbit`
preserves the grading because it sends the action of `h` to that of `-h`.

The other properties also come from Tau Ceti:

- `changeReference` shifts the grading by twice the Maslov index of the loop
  of changes of frame along `R.point c` between the frame of `R` and the
  frame of `R'` carried over a fixed cylinder from `R'.point c` to
  `R.point c`, by `TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_maslovIndex`;
  the shift does not depend on the orbit.
- For a constant class, `R.point c` and `R.frame c` are constant, and a
  smooth based cap (`TauCeti.Floer.IsSmoothBasedCap`, which runs from the
  loop to its centre as Tau Ceti's cylinders do) is a smooth cylinder to the
  constant loop whose frames constant on the three other edges are
  cylinder frames. So the two indices agree after the change of the constant
  reference frame, whose Maslov index is zero; the lemma
  `IsSmoothCylinder.conleyZehnderIndex_eq_isSmoothBasedCap_conleyZehnderIndex`
  says this, and `toDiscCappedOrbit` preserves the grading by it.

### Chern numbers and areas of tori

Both homomorphisms are the real ones, from Tau Ceti; `LoopCappedOrbit.lean`
takes no area or Chern homomorphism as an argument, unlike `Orbit.lean`.

The convention: in the laws $a(hp)=a(p)+\langle\omega,h\rangle$ and
$\operatorname{gr}(hp)=\operatorname{gr}(p)+2\langle c_1,h\rangle$ of
`D7YBY@5`, the pairings on $H_2(M;\mathbb Z)$ are
`closedFormSingularHomologyPeriod ω'` and `chernHomologyHom`, and the torsor is the
one of `CylinderClass/Torsor.lean`, with the plan's orientation of cylinders.
Tau Ceti's numbers of spheres, `firstChernHom` and `sphereIntegralHom`, are
minus these pairings on Hurewicz classes. So the sign change sits only in the
comparison with `DiscCappedOrbit`, which is given the negated
homomorphisms and sends the action of `h` to that of `-h`; the grading
and action laws on both sides force this map on the groups.

- **Chern.** `grading_vadd` adds `2 * hω.isNondegenerate.chernHomologyHom G h`,
  for `TauCeti.SmoothTwoForm.IsNondegenerate.chernHomologyHom :
  H₂(M; ℤ) →+ ℤ`, defined in `Manifold/FirstChernClass.lean` like Tau Ceti's
  `firstChernHom`: the clutching class `TauCeti.clutchingHomologyHom G F`
  (`Topology/VectorBundle/Complex/ChernCocycle.lean`) of the tangent bundle
  made complex by the compatible structure that `firstChernHom` chooses,
  with model `G`. On torus classes it is the first Chern number of the
  pulled back bundle on the torus: by
  `TauCeti.clutchingHomologyHom_freeLoopTorusClassHom` its value on
  `freeLoopTorusClassHom M γ a` is `TauCeti.freeLoopClutchingNumberHom G F γ a`,
  the `torusClutchingNumber` of the swept torus, which
  `TauCeti.torusClutchingNumber_fiber_eq_of_tames` makes independent of the
  tame structure. Tau Ceti determines `clutchingHomologyHom` only on
  Hurewicz and torus classes, and the grading only uses it on
  `torusClasses c`. The lemmas are
  `chernHomologyHom_freeLoopTorusClassHom` (the value above, for any tame
  structure and any model) and `chernHomologyHom_hurewiczIntHom`: on the
  Hurewicz class of `a` it is `-firstChernHom a`, through
  `freeLoopTorusClassHom_eq_hurewiczIntHom`, which writes that class as the
  torus class of the transposed square,
  `TauCeti.torusClutchingNumber_comp_squareSwap`, by which transposing
  negates the clutching number, and
  `TauCeti.torusClutchingNumber_eq_clutchingNumber`. So `-chernHomologyHom`
  satisfies the hypothesis `hc` of `DiscCappedOrbit.grading`, and it is the
  `chern` of the comparison `toDiscCappedOrbit`. The
  bridge from the cylinder-change law is
  `torusClutchingNumber_rectangleTrans_eq_chernHomologyHom`: the clutching
  number of the torus glued from `u` reversed and `u'` is the Chern
  homomorphism of the class of the chain difference of the two cylinders,
  read as a loop of free loops at `γ₀` through
  `freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup`, with
  `TauCeti.torusClutchingNumber_comp_squareSwap` for the order of the
  coordinates.
- **Area.** `action_vadd` adds `TauCeti.closedFormSingularHomologyPeriod ω' h`, the
  period on $H_2(M;\mathbb Z)$ of `ω` as a closed form `ω'`
  (`Geometry/Manifold/SmoothSingular/SingularHomologyPeriod.lean`). On the push-forward of
  the parameter torus along a smooth map it is the integral over the torus,
  `TauCeti.closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass`
  (`Geometry/Manifold/SmoothSingular/Torus.lean`). The action is Tau Ceti's
  `TauCeti.cylinderAction` for `-H` on a smooth representative `u` of `x̄`
  run backwards, whose area term is `rectangleIntegral` over the unit
  square, and is well defined by
  `ContinuousMap.Homotopy.closedFormHomologyPeriod_cylinderHomologyClass`: for smooth cylinders
  `u`, `u'` between the same loops, the period on the class of
  `chain u - chain u'` is the difference of their rectangle integrals. The
  issue proves it either on smooth singular chains, whose simplices the
  ordered triangulation of a smooth square are, with
  `TauCeti.closedFormHomologyPeriod_homologyMap_ι_homologyπ`, or through
  the torus lemma above, and fixes its sign there. For `toDiscCappedOrbit`,
  `closedFormSingularHomologyPeriod_hurewiczIntHom` (on the Hurewicz class of a
  sphere the period is minus Tau Ceti's `sphereIntegralHom`, the same sign
  as for the Chern number, since Tau Ceti identifies both homomorphisms on
  Hurewicz classes through the same square; the issue checks this sign in
  Lean) makes
  `-closedFormSingularHomologyPeriod ω'` satisfy the hypothesis `harea` of
  `DiscCappedOrbit.action`; Tau Ceti
  `9417c6f053b8` has it only for the area form of the sphere, in private
  lemmas of `Geometry/Manifold/SmoothSingular/FundamentalClass.lean`.

Issues, in build order: #23503 (cylinder classes) and #23504 (torus
classes and the torsor) for `CylinderClass/Basic.lean` and `Torsor.lean`; #23506 for
`ReferenceLoop.lean`, which can start at once; and, after both, #23507 for
the smooth representatives, the type, the action of `torusClasses c`,
`action`, `chernHomologyHom` and `grading` with their lemmas, and #23508
for `changeReference`, `toDiscCappedOrbit` with the two Hurewicz lemmas and
the comparison of the indices of caps and cylinders, and the normalization
of the grading, which is read through the comparison.

### What changes

- `Generators.lean`: `Floer.orbitGenerators R c`, one diagram of
  generators for each class, with fibres `LoopCappedOrbit R (z.vertexH 0) c`
  and the free action of `torusClasses c`; `Floer.trajectoryTriple` takes
  its ends there.
- `Trajectory/` and `FloerTrajectory.lean`: `PreTrajectory` and
  `Trajectory` are indexed by $(\sigma,x,y,\beta)$, with periodic solutions
  `x`, `y` of the vertex Hamiltonians, of any class, and
  `β : CylinderClass y x`; the intermediate limits $\gamma_i$ are periodic
  solutions without cappings, and the classes $\beta_i$ of the cylinders,
  with their trees of spheres, add up to $\beta$. For capped `p`, `q` in
  `LoopCappedOrbit R _ c`, `Floer.cappedTrajectoryModuli σ p q` is the space of
  type $(\sigma,x,y,\beta)$ with $\bar y+\beta=\bar x$, and
  `Floer.cappedTrajectoryModuli_vadd` says that it does not change when `h`
  acts on both ends; both are in `CappedTrajectoryModuli.lean`. The
  milestone line of `4CBV7` names `D7YBY@5`.
- `Thickening/`, `GromovTopology.lean`, `Hausdorff.lean`, `Limit/` and
  `Compactness.lean` take the new index: their statements are about the
  spaces of type $(\sigma,x,y,\beta)$, and the capped spaces inherit them.
  Compactness bounds the energy by the action difference, which depends
  only on $(x,y,\beta)$.
- `Orbit.lean` stays: its `DiscCappedOrbit` is the comparison target above.

## Files

### `Simplex/`: the simplicial set $\mathcal{JH}$ and flow lines on a simplex

Imports Mathlib's `SSet` and Tau Ceti's almost complex structures and
periodic orbits; of this library, `Analysis/Convex/OrderedSimplex.lean`,
`Analysis/SpecialFunctions/Trigonometric/Arctan.lean` (for the flow),
`Analysis/Calculus/BumpFunction/Basic.lean` and
`Geometry/Symplectic/Manifold/AlmostComplex/CayleyFamily.lean` (for the
data near the vertices, in `Simplex/Vertex.lean`).

- In `Analysis/Convex/OrderedSimplex.lean`, outside the namespace `Floer`:
  the simplex is Tau Ceti's `TauCeti.orderPolytope (Fin n)`, the set
  $0\le x_1\le\dots\le x_n\le1$ (indexed from `0` in Lean), convex with
  nonempty interior, so `ContDiffOn` on it is the usual notion; and
  `simplexVertex n i`, the vertex `i : Fin (n + 1)` with its first
  `n - i` coordinates `0` and the others `1`, as in `D7YBY`. API:
  `TauCeti.convex_orderPolytope`, `TauCeti.isCompact_orderPolytope`,
  `TauCeti.interior_orderPolytope_nonempty` (in Tau Ceti's
  `Combinatorics/PosetPolytope/Vertices.lean` and `Facets.lean`), `simplexVertex_mem`, and the affine
  map `simplexCoordsMap f` of a map of vertices
  `f : Fin (m + 1) → Fin (n + 1)`, sending vertices to vertices
  (`simplexCoordsMap_vertex`, `simplexCoordsMap_comp`, `simplexCoordsMap_id`).
- `Floer.JHSimplex ω n`, a structure: a family `J` over `orderPolytope (Fin n)` of
  smooth almost complex structures on `M` tamed by `ω`
  (`TauCeti.SmoothAlmostComplexStructure` with `TauCeti.SmoothTwoForm.Tames`),
  and a family `H : orderPolytope (Fin n) → ℝ → M → ℝ`, `1`-periodic in time, both
  smooth on `orderPolytope (Fin n) × M` jointly; both locally constant near each
  vertex; `J` compatible with `ω` at the vertices; and the time-one map of
  the plan's $X_H$ (Tau Ceti's field of $-H$) with only nondegenerate fixed
  points at the vertices. The issue first looks in Tau Ceti for a notion of
  smooth families of almost complex structures (as in
  `Floer/Transversality/Universal.lean`) and uses it if it is there. API:
  `@[ext]`, `JHSimplex.vertexJ`, `vertexH`, and `JHSimplex.pullback f`
  along `simplexCoordsMap f.toOrderHom` with `pullback_id`, `pullback_comp`,
  `vertexH_pullback`.
- `Floer.jh ω : SSet`, with `jh.obj ⦋n⦌ = JHSimplex ω n` and maps
  `pullback`. Main theorem, part of `4CBV7`:
  `Floer.jh_exists_extension [I.Boundaryless] [T2Space M] [CompactSpace M] (hω : ω.IsNondegenerate) (f : (SSet.boundary n : SSet) ⟶ jh ω) : ∃ g : Δ[n] ⟶ jh ω, (SSet.boundary n).ι ≫ g = f`.
  Its proof interpolates on the simplex with a cutoff that keeps the data
  constant near the vertices, fills in `J` in Cayley coordinates relative to
  a compatible structure at a vertex
  (`Floer.JHSimplex.exists_extension_J` in `Simplex/Extension.lean`: the
  coordinates of the faces are extended linearly by
  `simplexBoundaryExtension`, then cut off and turned back into tame
  structures by
  `TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_family_of_isClosed`
  of `CayleyBallOpen.lean`) and keeps the given data on the boundary.
- The flow on a simplex (in `Simplex/Flow.lean`): `Floer.simplexFlowField n : (Fin n → ℝ) → (Fin n → ℝ)`,
  $x\mapsto(-\pi\sin(\pi x_i))_i$, with `simplexFlowField_eq_zero_iff`
  (zero on `orderPolytope (Fin n)` exactly at the vertices) and invariance of
  every face. Each coordinate solves $\dot y=-\pi\sin(\pi y)$, which has the
  explicit solution $y(s)=\tfrac2\pi\arctan(e^{-\pi^2 s}\tan(\pi y_0/2))$, so the
  flow is global and preserves the order of the coordinates; the issue
  proves it from this formula rather than from a general ODE theorem.
- `Floer.SimplexFlowLine n` (in `Simplex/FlowLine.lean`: a flow line, possibly constant at a vertex)
  and `Floer.BrokenSimplexFlowLine n` (in `BrokenFlowLine/Basic.lean`: a finite
  chain of non-constant flow lines from vertex `n` to vertex `0`, each ending
  where the next starts and counted up to translation), with the quotient
  by translations and the topology of convergence of chains. Main theorem, part of `4CBV7`, in `BrokenFlowLine/Cube.lean`:
  `Floer.brokenSimplexFlowLineHomeomorphCube n : BrokenSimplexFlowLine n ≃ₜ (Fin (n - 1) → unitInterval)`.

Issues: one for the coordinates, `JHSimplex` and `jh`; one for the
extension theorem; one for the flow and the cube.

### `Orbit.lean`: capped orbits $\mathcal P_H$

Imports Tau Ceti's `Floer/Cap/Orbit.lean`, `Floer/Cap/ConstantOrbit.lean`
and `Geometry/Symplectic/Hamiltonian/PeriodicOrbit.lean`. It defines no
second action or grading of a cap: the action is read off Tau Ceti's
`RawCap.action`, and the grading off its `CappedOrbit` of a raw cap.

- `Floer.DiscClass x`, for `x : contractiblePeriodicSolutions X 1`: the
  pairs `(D, h)` of a raw cap `D : RawCap (orbitLoop x)` and a spherical
  class `h : sphericalClasses M 1`, modulo the diagonal action of
  `Additive (π_ 2 M (x 0))` by `a • (D, h) = (a +ᵥ D, h - hurewiczIntHom M (x 0) 1 a)`,
  as an `AddAction.orbitRel.Quotient` like Tau Ceti's `SphericalCapClass`.
  The pair stands for the plan's disc class $D-h$: gluing `a` to `D` with
  the orientation of the cap subtracts its class, as
  `RawCap.conleyZehnderIndex_vadd` and `SphericalCapClass.action_vadd`
  show. Here `sphericalClasses M 1` is the plan's $\pi$, the classes
  generated by the Hurewicz images at all base points, so the construction
  is the torsor induced from the raw caps along the Hurewicz map at `x 0`,
  and needs no connectedness. API: `DiscClass.mk D` (the class of `(D, 0)`),
  the `AddTorsor (sphericalClasses M 1)` instance with the plan's
  translation, `h +ᵥ ⟦(D, h')⟧ = ⟦(D, h' + h)⟧`, that is $\bar x-h$
  (`InducedAddTorsor.vadd_mk`), free because Tau Ceti's raw caps are a torsor under
  $\pi_2(M,x(0))$, and nonempty for a contractible `x`;
  `DiscClass.mk_vadd` (`mk (a +ᵥ D) = hurewiczIntHom M (x 0) 1 a +ᵥ mk D`)
  and `DiscClass.exists_vadd_mk` (every class is `h +ᵥ mk D`). On a
  path-connected `M`, `Floer.DiscClass.toOrbitCapClass : DiscClass x → OrbitCapClass ω c x`
  sends `⟦(D, h)⟧` to Tau Ceti's translation of the class of `D` by minus
  the class of `h` in `SphericalPeriodGroup`, with
  `toOrbitCapClass_vadd`; this is the only place where the part assumes
  `[PathConnectedSpace M]`.
- `Floer.DiscCappedOrbit H := Σ x : contractiblePeriodicSolutions X 1, DiscClass x`
  for `X t` the plan's $X_{H_t}$, that is
  `ω.hamiltonianVectorField (-H t)`. The `AddAction (sphericalClasses M 1)` instance acts on the
  second component (`vadd_fst`, `vadd_snd`), and the action is free:
  `Sigma.vadd_eq_self_iff : h +ᵥ p = p ↔ h = 0`. The name `DiscCappedOrbit`
  differs from Tau Ceti's `CappedOrbit` in its last component, so that a
  file that opens both namespaces stays unambiguous.
- `Floer.DiscCappedOrbit.action`: on `⟨x, ⟦(D, h)⟧⟩` it is
  `-(Tau Ceti's RawCap.action (Ham := -H) of D) + ω h`,
  well defined by Tau Ceti's `RawCap.action_vadd`, which holds on any
  `M`; with `action_mk` (on representatives), `action_vadd :
  action ⟨x, h +ᵥ q⟩ = action ⟨x, q⟩ + ω h` and `action_mk_disc` (on the class of a
  smooth cap, the plan's formula).
- `Floer.DiscCappedOrbit.grading`: on `⟨x, ⟦(D, h)⟧⟩` it is
  `n - (Tau Ceti's CappedOrbit.grading of ⟨x, class of D⟩) + 2 * c h`,
  well defined by `RawCap.conleyZehnderIndex_vadd`, with `c` the first
  Chern number on spherical classes; with `grading_mk`,
  `grading_vadd : grading ⟨x, h +ᵥ q⟩ = grading ⟨x, q⟩ + 2 * c h`, and
  the normalization `Floer.DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`:
  for a Morse function $f$ there is $\varepsilon_0>0$ such that for
  $0<\varepsilon\le\varepsilon_0$ every orbit of $\varepsilon f$ is constant
  at a critical point, and with the constant disc its grading is
  $\operatorname{ind}_p(f)$. It comes from Tau Ceti's theorem for $-f$ and
  `manifoldMorseIndex` of $-f$ being $2n-\operatorname{ind}_p(f)$, which is
  Tau Ceti's
  `IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank`.
- `Floer.DiscCappedOrbit.finite_quotient`: for nondegenerate $H$ there are
  finitely many orbits of $\pi$ on `DiscCappedOrbit H`, from Tau Ceti's
  `finite_contractiblePeriodicSolutions_hamiltonianVectorField`.
- On a path-connected `M`, `Floer.DiscCappedOrbit.toCappedOrbit : DiscCappedOrbit H → TauCeti.Floer.CappedOrbit ω c X`
  (through `DiscClass.toOrbitCapClass`), with `toCappedOrbit_vadd` (the
  translation of the plan's `h` is Tau Ceti's translation by minus its
  class), `action_eq_neg_action_toCappedOrbit` and
  `grading_eq_sub_grading_toCappedOrbit`, which tie the two definitions above
  to Tau Ceti's on the capped orbits that Tau Ceti has.

With `Simplex/Basic.lean`, `Generators.lean` gives the *orbits* clause of `4CBV7`:
the generators over the vertex `(J_i, H_i)` of a simplex are `LoopCappedOrbit R H_i c`.
Issues: one for `DiscClass` and `DiscCappedOrbit` with the action of $\pi$; one
for the action, the grading and the normalization.

### `Generators.lean`: the generators over $\mathcal{JH}$ and the triple of a trajectory

Imports `Simplex/Basic.lean`, `Orbit.lean` and `Module.lean` of *Flow
category diagrams*, and waits for nothing of *Hamiltonian Floer cohomology*:
`Trajectory/` names the strata of $(\sigma,p,q)$ through it, before the flow
category diagram of trajectories (`Cohomology/Diagram.lean`) exists.

- `Floer.orbitGenerators hω R c`, the generators
  `Generators (SSet.toSemiSSet.obj (jh ω))` of *Flow category diagrams*
  for reference loops `R` and a class `c` of loops: over a vertex `z`
  they are `LoopCappedOrbit R (z.vertexH 0) c`, with
  `LoopCappedOrbit.grading` and `LoopCappedOrbit.action` for the form
  `ω`. It takes the hypotheses of these two that do not involve `H` (a
  symplectic `ω` on a compact `M`); the smoothness of the vertex Hamiltonians and of
  their vector fields that they ask for comes from the fields of
  `JHSimplex`, through the smoothness lemmas of `Simplex/Basic.lean`. API:
  `P_orbitGenerators`, `gr_orbitGenerators`, `a_orbitGenerators`, and the
  free action of `torusClasses c` on each fibre, with the recapping
  laws `grading_vadd` and `action_vadd` in the form that
  `FlowCategoryDiagram.EquivariantStructure` asks for.
- `Floer.trajectoryTriple σ p q h`, for `σ : JHSimplex ω n`,
  `p : LoopCappedOrbit R (σ.vertexH 0) c`, `q : LoopCappedOrbit R (σ.vertexH n) c`
  and `h : Floer.TrajectoryActionLT σ p q`, which says
  `n = 0 → action p < action q`: the triple of
  `Floer.orbitGenerators` with simplex `σ` and ends `p` and `q`, carried to
  the vertices of `σ` by `JHSimplex.vertexH_pullback`. API:
  `n_trajectoryTriple`, `σ_trajectoryTriple`, and lemmas that read its ends
  back as `p` and `q`.

One issue.

### `Trajectory/`: trajectories

Imports `Simplex/Basic.lean`, `Orbit.lean`, `Generators.lean` and the
genus-zero universal curves of *Stable curves*. The thickenings, which also
need `Stratum/AtlasIndex.lean` of *Flow category diagrams*, are in
`Thickening/`, below.

- `Floer.TrajectoryDomain`: a nodal genus-zero curve with the two marks
  $x^-$, $x^+$, built on Tau Ceti's nodal curves and not from scratch: a
  `StableCurve.TreeCurve (Fin 2)` of *Stable curves* (Tau Ceti's
  `FlagPairData` with every component `OnePoint ℂ`, a `Marking` by
  `Fin 2`, and a tree as dual graph; stability is not asked), together
  with the condition that on each component of the path from $x^-$ to
  $x^+$ the special point toward $x^-$ is `0` and the one toward $x^+$ is
  `∞` (`TreeCurve.pointToward`). These components are the cylinders,
  with $(s,t)$ given by $z=e^{2\pi(s+it)}$; the others form the trees of
  spheres. API: `TrajectoryDomain.cylinders` (the path, in its order), the
  special points (Tau Ceti's `Marking.specialPoints`), the punctured
  domain $C^\circ$ as an open subset of Tau Ceti's `GluedCurve`, and the
  coordinates $(s,t)$ on each cylinder, extended to the trees by their
  value at the root, as in `4YYDM`.
- `Floer.Trajectory σ γx γy β` (in `FloerTrajectory.lean`, which imports these
  files), for `σ : JHSimplex ω n`, periodic solutions `γx` of `σ.vertexH 0` and
  `γy` of `σ.vertexH n`, and `β : CylinderClass` from the loop of `γy` to that
  of `γx`: a domain, a broken flow line `ℓ` on the simplex with one level per
  cylinder, a smooth map `u` on the domain
  without the marked points and the nodes between cylinders, the plan's
  Floer equation on each cylinder for $(J,H)$ at $\ell_i(s)$, holomorphic
  spheres for $J$ at the point of attachment, limits $\gamma_i$ at the ends
  of the cylinders running from `γy` to `γx`, and the classes of the cylinders
  concatenated along the chain (`CylinderClass.chain`), which differ from `β`
  by the classes of the spheres. API: `Floer.PreTrajectory.map w`
  (the map to $X=M\times S^1\times\Delta^n$ of `4YYDM`, defined with
  `PreTrajectory` in `Trajectory/PreTrajectory.lean` since isomorphisms
  use it), `Floer.PreTrajectory.Iso` (a Tau Ceti
  `NodalGluing.AuxiliaryIso` of the domains, with `x^±` as ordered marks and
  no auxiliary ones, such that $w'\circ\iota=w$; on a cylinder it is then a
  translation in $s$, carried along by $\ell_i$), `Floer.Trajectory.IsStable`
  (finiteness of Tau Ceti's isotropy group `AuxiliaryAut.isotropy` of $w$),
  and `Floer.Trajectory.isStable_iff_forall_trivial` (stability holds iff
  each component on which the data are trivial carries three or more
  special points), which the plan proves in `4YYDM`. One direction is Tau
  Ceti's `AuxiliaryAut.finite_isotropy_of_forall_finite_setOf`; the
  necessary direction comes from
  `PreTrajectory.IsTrivialComponent.infinite_isotropy_of_encard_specialPoints_le_two`,
  which on a trivial sphere, where $w$ is constant, is Tau Ceti's
  `Diffeomorph.infinite_fixingSubgroup_of_encard_le_two`, and on a trivial
  cylinder uses the dilations. On a
  sphere where $u$ is not constant the componentwise input is Tau Ceti's
  `finite_setOf_comp_eq_of_isPseudoholomorphic`; on a cylinder it is
  proved here: the only translations commuting with $w$ are the
  identity, unless $u$ is an orbit constant in $s$ and $\ell_i$ is
  constant.
  `IsPrestableMap.finite_isotropy_iff` itself does not apply, since the
  cylinders are not holomorphic for a fixed structure on $M$.
- `Floer.trajectoryModuli σ γx γy β : Type 1` (in `FloerTrajectory.lean`), the
  isomorphism classes of stable trajectories (an abbreviation for
  `CategoryTheory.ObjectProperty.IsoClasses` of `Trajectory.IsStable`, whose
  API it uses). Its topology
  is the Gromov topology of `GromovTopology.lean`; the docstring of
  `trajectoryModuli` carries the milestone line of `4CBV7` for the part
  that it is.
- `Trajectory/Divisor.lean`: the divisors of the thickening data. It
  needs nothing about curves, trajectories or `ω`, and imports only
  Mathlib's manifolds and Tau Ceti's `Combinatorics/PosetPolytope/Basic.lean`,
  `Analysis/Calculus/TangentCone/Basic.lean` and
  `Geometry/Manifold/Instances/AddCircle.lean`. Its statements hold for
  any `M` with `[IsManifold I ∞ M]` over a boundaryless
  `I : ModelWithCorners ℝ E E`, `[FiniteDimensional ℝ E]`. Write
  `X := M × AddCircle (1 : ℝ) × (Fin n → ℝ)`, a manifold without boundary
  over `J := I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))` by Tau Ceti's
  `AddCircle.instChartedSpace` and `AddCircle.instIsManifold` (whose charts
  are local lifts to `ℝ`) and Mathlib's product instances;
  `N := finrank ℝ E + 1 + n`; and `incl` for
  `Prod.map id (Prod.map id Subtype.val)` from
  `M × AddCircle (1 : ℝ) × orderPolytope (Fin n)` to `X`. The simplex
  `orderPolytope (Fin n)` has no manifold-with-corners structure in Mathlib
  or Tau Ceti, so the corners are stated through the models below rather
  than through a model with corners on the product.
  - *Models.* `Floer.DivisorModel N`, a structure with a finset `corners`
    of coordinates, `extra : Option (Fin N)` and two coordinates
    `normal₁ ≠ normal₂`, the three kinds pairwise disjoint. Its sets in
    `Fin N → ℝ` are `ambientSet := {z | ∀ i ∈ corners, 0 ≤ z i}` and
    `divisorSet`, the points of `ambientSet` with `z normal₁ = 0`,
    `z normal₂ = 0` and `0 ≤ z c` for `c ∈ extra`. With `extra = none`
    this is the first model of `D7YBY`, with $a$ = `corners.card`; with
    `extra = some c`, the second. The coordinates are a finset rather than
    the first $a$, so that moving a chart to a nearby point needs no
    permutation.
  - *Charts.* `Floer.DivisorChart I D p`, for
    `D : Set (M × AddCircle (1 : ℝ) × orderPolytope (Fin n))` and a point
    `p`: a model `m : DivisorModel N` and
    `φ : OpenPartialHomeomorph X (Fin N → ℝ)` with
    `ContMDiffOn J 𝓘(ℝ, Fin N → ℝ) ∞ φ φ.source`,
    `ContMDiffOn 𝓘(ℝ, Fin N → ℝ) J ∞ φ.symm φ.target`,
    `incl p ∈ φ.source`, `φ (incl p) = 0`,
    `φ '' (φ.source ∩ range incl) = φ.target ∩ m.ambientSet`
    and
    `φ '' (φ.source ∩ incl '' D) = φ.target ∩ m.divisorSet`.
    So a chart is a smooth diffeomorphism between open sets of `X` and
    `Fin N → ℝ`, centred at `p`; it is defined on both sides of the
    simplex's boundary, which makes every statement about the ambient
    boundary topological. Charts defined only on the simplex's side give
    the same predicate, since smooth maps on a quadrant extend (Seeley's
    extension theorem); nothing here needs that.
    `corners.card` is not required to be the number of the inequalities
    $0\le x_1\le\dots\le x_n\le1$ that are equalities at `p`; every chart
    has that number, but no statement needs it. API:
    `Floer.DivisorChart.recenter`, which turns a chart at `p` into one at
    each `p' ∈ D` with `incl p' ∈ φ.source`: the translate of `φ` by
    `-φ (incl p')` restricted to the open set where the coordinates of
    `corners` and `extra` that are positive at `φ (incl p')` stay positive,
    `corners` cut down to those vanishing at `φ (incl p')`, and `extra`
    kept if it vanishes at `φ (incl p')` and dropped otherwise.
  - `Floer.IsDivisorModel I D := ∀ p ∈ D, Nonempty (DivisorChart I D p)`, with
    `isDivisorModel_iff`; `Floer.essBoundary I D`, the `p ∈ D` with a chart
    whose `extra` is `some`, with `mem_essBoundary_iff`; and
    `Floer.divisorBoundary I D`, the boundary $\partial D$ of $D$ as a
    manifold with corners: the `p ∈ D` with a chart whose `extra` is `some`
    or whose `corners` is nonempty, with `mem_divisorBoundary_iff`. The
    frontier of `D` would not do: `D` has codimension two, so its frontier
    is all of `D`.
  - *Uniqueness.* `Floer.DivisorChart.card_corners_eq` and
    `Floer.DivisorChart.isSome_extra_eq`: two charts at one point have
    as many corners and are of the same kind. The transition
    `φ₂ ∘ φ₁.symm` between open sets of `Fin N → ℝ` is smooth near `0`,
    by composing the `ContMDiffOn` fields, and so is its inverse
    `φ₁ ∘ φ₂.symm`; so its derivative `L` at `0`
    is injective. Near `0` it maps each of the two model sets of the first
    chart into that of the second, so `L` maps their positive tangent
    cones at `0` into each other
    (`HasFDerivWithinAt.mapsTo_posTangentConeAt` of Tau Ceti). The
    largest subspace in the cone of `ambientSet` has dimension
    `N - corners.card`, and in that of `divisorSet` two less, or three less
    when `extra` is `some`; two lemmas on `DivisorModel` say this. Both
    directions together give the two equalities, as in Tau Ceti's
    `ModelWithCorners.finrank_sub_depthAt_le_of_mapsTo`, which the module
    docstring credits.
  - `Floer.essBoundary_eq_closure`, in `Trajectory/EssBoundary.lean`: for
    `D` with `IsDivisorModel I D` and `IsClosed D` (which a compact `D`
    satisfies), `essBoundary I D` is the
    closure of the points `p` of `divisorBoundary I D` with
    `(p.2.2 : Fin n → ℝ) ∈ interior (orderPolytope (Fin n))`. For `n = 0`
    the simplex is a point, its own interior, and the closure is that of
    all of $\partial D$. Proof: at a point over the interior of the
    simplex every chart has no corners, since its ambient image is then a
    neighbourhood of `0`, so the set on the right lies in `essBoundary D`,
    and conversely a chart without corners puts its point over the
    interior; `essBoundary D` is closed, since by `recenter` the points
    with a chart of the first kind form an open subset of `D`, which the
    uniqueness keeps disjoint from `essBoundary D`; and a point of
    `essBoundary D` is
    the limit of the points `φ.symm (t • ∑ i ∈ corners, Pi.single i 1)`,
    `t → 0⁺`, which lie, by `recenter`, in the set on the right.
  - The example: for `M := ℝ × ℝ × ℝ`, with `𝓘(ℝ, ℝ × ℝ × ℝ)`, and
    `n := 0`, the set of `p` with `p.1.2 = (0, 0)` and `0 ≤ p.1.1`, a ray
    times the circle, satisfies `IsDivisorModel`, and its essential
    boundary is the set of `p` with `p.1 = 0`; it has points of both
    kinds. Its charts pair the coordinates of `ℝ × ℝ × ℝ` with a chart of
    `AddCircle (1 : ℝ)` from Tau Ceti's atlas, smooth by
    `contMDiffOn_chart` and `contMDiffOn_chart_symm`. The product
    $D_0\times S^1\times\Delta^n$ for a codimension-two
    submanifold $D_0$ of $M$ is not built: it needs charts of $M$ adapted
    to $D_0$ and charts of the simplex at its faces, which nothing else
    here uses.

Issues: one for `TrajectoryDomain`; one for `Trajectory`, `Iso`,
`IsStable` and `trajectoryModuli`; one for the stability criterion; one for
the divisors of `Trajectory/Divisor.lean`.

### `Thickening/`: thickening data and thickened trajectories

`FloerTrajectory.lean` is past 1000 lines without the thickenings, so they
get a folder of their own, `Moduli/Thickening/`: `Datum.lean` for the
thickening data, `Basic.lean` for the thickened trajectories and
`thickenedModuli`, `Atlas.lean` for the atlas data, and `Regular/` for
the regular locus (*The regular locus*, below). The part of a domain that
a datum sees is cut out in
`Trajectory/Segment.lean`. `Thickening/` imports `Trajectory/`,
`FloerTrajectory.lean`, `Stratum/AtlasIndex.lean` of *Flow category
diagrams* (for the index sets $\mathcal A(\sigma,p,q)^{\ge\mathfrak s}$),
and not its `ImplicitAtlas/`, and the curve charts of *Gromov–Witten
atlas* (`StableMap/DomainCurve.lean`, `StableMap/Thickening/Datum.lean`),
which are merged; apart from `Regular/`, which also uses the unfoldings
of `StableMap/DeligneMumford.lean` and `StableMap.sectionDeriv`, it uses
nothing else of that part.

**Where the perturbations live.** The universal curve of *Stable curves*,
`StableCurve.Moduli (Option (Fin 2 ⊕ Fin r))` (`UniversalCurve.lean`), is a
compact metrizable space with no smooth structure, so smooth sections and
forms along its fibres cannot be stated on it. A Floer datum therefore
carries a chart of curves of *Gromov–Witten atlas*, `CurveChart 0 2 r`: a
smooth family of stable genus-zero curves with `2` ordered and `r`
auxiliary marks, with its relative forms `NodalCurveFamily.RelativeForms`,
the smooth ones vanishing near nodes and marks
(`CurveChart.perturbationForms`), and the action of its group on them
(`CurveChart.instDistribMulActionPerturbationForms`). The datum asks the
chart to be global and to
have the symmetric group: an isomorphism of its group with
`Equiv.Perm (Fin r)` through which `fibreIso γ b` permutes the auxiliary
marks, and a surjective `CurveChart.classify`. Then, by
`nonempty_hom_fibre_iff` and `bijective_fibreIso`, each stable curve with
its `2 + r` marks in order is the fibre over exactly one point of the
base, so the chart is a smooth model of
$\overline{\mathcal C}_{0,2+r}\to\overline{\mathcal M}_{0,2+r}$ with its
action of $S_r$. Against [Pardon2016], Definition 10.3.1, this gives up
two things, which `ERRATA.md` records (*Floer thickening data carry their
own chart of genus-zero curves*): the smooth model is chosen by the datum
and is not the universal curve itself, and the library does not show that
such a chart exists, which the covering axiom in *Hamiltonian Floer
cohomology* needs for every `r ≥ 1`. Not every such chart serves the
regular loci and the gluing, so that part (its Decision 11) indexes its
atlas only by the data whose chart lies in a family `𝒞` and has
unfoldings, and takes a hypothesis on `𝒞`; the definitions here stay
those of every datum. A smooth structure on the universal
curve of *Stable curves* would avoid both, but is a construction of that
part far larger than these definitions. As for stable maps, the
perturbations are all real linear maps on the vertical tangent spaces, and
only their antilinear parts for `J` enter the equation; Pardon projects
them in the same way.

The pullback of a perturbation to a curve is the same for both atlases:
`CurveChart.pullback η φ u z`, for a relative form `η` of a chart, an
isomorphism `φ` of a curve with `n + r` marks onto a fibre and a map `u`,
uses only the chart and the form. It is in
`StableMap/Thickening/Datum.lean`, with its API
(`pullback_eq_pullback_const`, `eventually_pullback_eq_zero`, the
smoothness lemmas, `pullback_trans`, `pullback_trans_fibreIso`); a
stable-map datum `α` pulls back `α.perturbation e` with it.

- `Floer.ThickeningDatum ω n` (`Datum.lean`), a structure for an element
  of $A^{\rm HF}(\Delta^n)$, with fields: `divisor`, a compact set
  $D\subset M\times S^1\times\Delta^n$ satisfying `Floer.IsDivisorModel`
  of `Trajectory/Divisor.lean`; `r` with `1 ≤ r`; `chart : CurveChart 0 2 r` with
  `permEquiv : chart.Γ ≃* Equiv.Perm (Fin r)`,
  `perm_fibreIso : ∀ γ b, (chart.fibreIso γ b).perm = permEquiv γ` and
  `surjective_classify : Function.Surjective chart.classify`; `E`, a
  finite-dimensional real normed space with
  `ρ : Representation ℝ (Equiv.Perm (Fin r)) E`; and `perturbation`, a
  linear map `E →ₗ[ℝ] chart.perturbationForms I M` that intertwines
  `ρ.comp permEquiv.toMonoidHom` with the action of the chart's group
  on its perturbation forms
  (`Representation.IsIntertwiningMap`), as in
  `StableMap.Datum`. With it,
  `ThickeningDatum.essBoundary`, which is `Floer.essBoundary` of the
  divisor, and its closure formula, from `Floer.essBoundary_eq_closure`.
- `Floer.TrajectoryDomain.segment D a b h` (`Trajectory/Segment.lean`), for
  punctures `a < b` in `Fin (D.length + 2)`: the part of `D` between them,
  itself a `TrajectoryDomain`. Its components are the cylinders `i` with
  `a ≤ i < b` and the trees attached to them (`attachedIndex`), its nodes
  are those of `D` among these, its mark $x^-$ is the point `0` of the
  cylinder `a` and its mark $x^+$ the point `∞` of the cylinder `b - 1`.
  API: `segmentIncl`, the map of normalizations into that of `D`, the
  identity on each component; `cylinders_segment` (the cylinder `j` of the
  segment is the cylinder `a + j` of `D`); `length_segment`; and
  `mem_range_segmentIncl_iff`.
- `Floer.ThickenedTrajectory σ p q β h 𝔰 I` (`Basic.lean`), for a stratum
  `𝔰 : Stratum (Floer.trajectoryTriple σ p q h)` and a finite subset `I` of
  the index set $\mathcal A(\sigma,p,q)^{\ge\mathfrak s}$, which is
  `Stratum.atlasIndex Abar 𝔰` for `Abar t := Floer.ThickeningDatum ω t.n`
  (the atlas of *Hamiltonian Floer cohomology* uses the images of finite
  sets of its subtype `Floer.UnfoldableThickeningDatum 𝒞`).
  The place of `α ∈ I` gives its face $\sigma_\alpha$ of `σ` and its two
  ends, capped orbits over vertices of `σ`. The structure extends
  `Floer.PreTrajectory σ p.solution q.solution β`: the fields of `Trajectory`
  other than its two equations `floerOperator_cylinder` and
  `isPseudoholomorphic_sphere`,
  which a refactor takes out of `Trajectory` first, together with `map`,
  `cylinderMap`, `Iso` and the lemmas about them that do not use the
  equations, so that `Trajectory` extends it. Its own fields are:
  - the pre-trajectory is broken at least as `𝔰`
    (`PreTrajectory.IsBrokenAtLeast`, `Stratum.lean`), which asks for a
    capping by classes of cylinders (`PreTrajectory.Capping`): capped
    solutions `Σ v, LoopCappedOrbit R (σ.vertexH v) c` at the punctures
    whose solutions are the orbits there, with `q` at the first and `p` at
    the last, and the capping at the end of each cylinder the one at its
    start followed by `PreTrajectory.cylinderClass` of the cylinder,
    translated by minus the spherical classes of the attached spheres
    (`Capping.val_vsub_trans_cylinderClass`). It is unique, and the cut
    pairs of `𝔰` are among its capped orbits;
  - for each `α`, punctures `start α < stop α` in
    `Fin (domain.length + 2)` at which the capped orbits of the capping take
    the two ends of the place of `α` (read through `trajectoryTriple`). Then
    $C_\alpha$ is `domain.segment (start α) (stop α) _`, and the flow lines
    of its cylinders lie in $\sigma_\alpha$;
  - for each `α`, its own marks: `marking α : Marking` on the data of
    $C_\alpha$ by `Fin 2 ⊕ Fin (r α)`, with `marking_point_inl α`: the
    labels `inl` are the marks $x^\pm$ of the segment. The marks of two
    data are independent and may coincide, as in Pardon's Definition
    10.3.2 and as in `StableMap.ThickenedMap`, whose data each have their
    own `marking α`. One marking by `Fin 2 ⊕ Σ α : I, Fin (r α)` would
    make them distinct, and the footprints of `α` and `β` would then not
    meet in that of `{α, β}`, as `ImplicitAtlas.Core` asks;
  - transversality: $(u,t,\ell)$ on $C_\alpha$, read in
    $M\times S^1\times\Delta^{n_\alpha}$ through the face of the place,
    meets the divisor of `α` transversally exactly at the `r α` points
    `(marking α).point (.inr k)`, carried to the domain by `segmentIncl`,
    and the closure of its image misses `essBoundary`;
  - `e α : α.E`, a point `b α` of the base of the chart of `α`, and
    `φ α : AuxiliaryIso (marking α) (α.chart.fibre (b α)).marking` with
    `perm_φ_eq_one : (φ α).perm = 1`, so that `φ α` keeps the label of
    each mark.
    Then `b α` and `φ α` are determined by the marked segment, by
    `surjective_classify`, `perm_fibreIso`, `nonempty_hom_fibre_iff`,
    `bijective_fibreIso` and the injectivity of `permEquiv`. Without
    `perm_φ_eq_one`, the pairs `(b α, φ α)` and
    `(γ • b α, φ α ≫ fibreIso γ (b α))` would give about `r α!`
    non-isomorphic copies of each of Pardon's thickened trajectories;
  - the perturbed equations. The perturbation of `α` on $C_\alpha$ is
    `α.chart.pullback (α.perturbation (e α)) (φ α) uα`, for `uα` the map
    `u` on the normalization of the segment, given any value at its two
    marks, near which the form vanishes (`pullback_eq_pullback_const`).
    On the cylinder `i`, in the coordinates $(s,t)$ of `cylinderMap`, which
    are `(s, t) ↦ Complex.cylinderExp (s, t)` on the cylinder `i - start α`
    of the segment, the sum of these over the `α` with
    `start α ≤ i < stop α` is a form $\eta_i(s,t)$ on $\mathbb R^2$ with
    values in $T_{u(s,t)}M$. The equation is
    `ω.floerOperator … (cylinderMap i) z + (η_i z (1, 0) + J (η_i z (0, 1))) = 0`,
    with the arguments of `floerOperator_cylinder` and `J` the structure
    $J_{\ell_i(s)}$ at `cylinderMap i z`. The added term is twice
    $\eta_i^{0,1}(\partial_s)$, so the equation says that the antilinear
    part of $du-X_{H}\otimes dt+\eta_i$ vanishes, the form of
    `StableMap.PresentedMap.delbar_add_sum_eq_zero` and of Pardon's
    Definition 10.3.2. On a sphere `v` attached to the cylinder `i`, the
    equation is that of `delbar_add_sum_eq_zero` for the structure that
    `isPseudoholomorphic_sphere` uses, summed over the `α` whose segment
    contains `v`.

  `ThickenedTrajectory.markedSegment α` is
  `(domain.segment (start α) (stop α) _).toTreeCurve.withMarking (marking α)`,
  a `TreeCurve (Fin 2 ⊕ Fin (r α))`, and forgetting its extra marks is
  `TreeCurve.reindex .inl` (through `Marking.reindex`), with
  `reindex_inl_markedSegment`, stated and proved as
  `MarkedPreTrajectory.marking_reindex_inl` and
  `MarkedPreTrajectory.reindex_inl_markedDomain` are; where the lemmas of
  `MarkedPreTrajectory` about its `marking` hold for any marking that keeps
  the marks `inl`, the issue states them once for such markings and uses
  them for both. `ThickenedTrajectory.Iso x y` is an isomorphism `ι` of the
  underlying pre-trajectories that keeps `start`, `stop` and `e`, and whose
  restriction to each segment carries `marking α` to the `marking α` of
  `y`, label by label; with `Iso.markedSegmentIso α`, that restriction as a
  `TreeCurve.Iso` of the marked segments, whose `TreeCurve.Iso.reindex .inl`
  is the restriction of the isomorphism of domains, so that isomorphisms
  are those of *Stable curves*. By `perm_φ_eq_one` and the uniqueness above, such
  an `ι` keeps `b α` and satisfies `φ' α ∘ ι = φ α`, which `Iso` therefore
  does not ask. An isomorphism permutes no labels (Pardon's Definition
  10.3.2); $\Gamma_I$ acts only through `act` below. The marked thickened
  trajectories of `GromovTopology.lean` record the marks of each `α` among
  their extra marks by a map `Σ α : I, Fin (r α) → Fin r'`, which need not
  be injective, since the marks of different data may coincide.
  `Floer.thickenedModuli σ p q β h 𝔰 I` is the quotient of the stable ones by
  isomorphism, an abbreviation for `CategoryTheory.ObjectProperty.IsoClasses`
  of `ThickenedTrajectory.IsStable`.
- The atlas data (`Atlas.lean`), with the types of the fields of
  `TauCeti.ImplicitAtlas.Core`: the action of $\Gamma_I=\prod_{\alpha\in I}S_{r_\alpha}$
  (`Floer.thickenedModuli.act`: `γ` relabels the marks of `marking α` by
  `γ α`, through `Marking.reindex`, moves `b α` by `permEquiv.symm (γ α)`
  and composes `φ α` with its `fibreIso`, whose permutation undoes that
  of the relabelling by `perm_fibreIso`, so that `perm_φ_eq_one` still
  holds, and sends `e α` to `ρ (γ α) (e α)`; by homeomorphisms once the
  topology is there), the Kuranishi maps `Floer.thickenedModuli.kuranishi I α` (the
  vector `e α`), the footprint maps `Floer.thickenedModuli.footprintMap`
  (forgetting the data of `J \ I`) on the zero sets
  `TauCeti.kuranishiZeroSet`. With `trajectoryModuli` and the regular
  locus `Floer.thickenedModuli.regLocus` of `Regular/`, these are `4CBV7`.
  The axioms of `ImplicitAtlas.Core` are not part of `4CBV7`; *Hamiltonian
  Floer cohomology* proves them.

Issues: two refactors first, one taking `CurveChart.pullback` out of
`StableMap.Datum.pullback` and one taking `PreTrajectory` out of
`Trajectory`; one for `TrajectoryDomain.segment`; one for
`ThickeningDatum`; one for `ThickenedTrajectory`, its isomorphisms and
`thickenedModuli`, which waits for the other four; one for the atlas data.
The regular locus has the issues of *The regular locus*, below.

#### The regular locus (`Thickening/Regular/`)

In [Pardon2016] (the paragraph on regular loci after Definition 10.3.2,
and in Appendix C the subsection on the regular locus of the setup for
gluing) a thickened trajectory is regular when it has no automorphism
but the identity and the linearized thickened operator is onto, the
curve $C$ being fixed while $u$, $\ell$ and the $e_\alpha$ vary. His maps
are of class $W^{k,2}$ with an exponential weight $e^{\delta|s|}$ on the
ends of the cylinders, $\delta>0$ below the spectral gaps of the
asymptotic operators at the orbits. The design follows *Regular locus*
and *Moving marks* of `design/gromov-witten-atlas.md`, and differs from
it where the Floer case does: the cylinders are not compact; `ℓ` varies;
and the structure $J_{\ell(s)}$ and the Hamiltonian move with `ℓ`, on the
cylinders and, through the point of attachment, on the spheres.

At Tau Ceti `9417c6f`, the version pinned on 2026-12-22, the Sobolev and
Fredholm theory of the Floer operator (`Floer/Sobolev/`) is for maps into
a symplectic vector space, but the linearization along a map into `M` is
there (`Floer/CovariantLinearization.lean`):
`TauCeti.SmoothTwoForm.floerLinearization` for a torsion-free connection,
which at a zero of `TauCeti.SmoothTwoForm.floerOperator` does not depend
on the connection (`floerLinearization_eq_of_floerOperator_eq_zero`) and
is the derivative of the operator along a family of maps, read in the
trivialization of the tangent bundle at the point
(`floerLinearization_eq_deriv_sectionCoord_of_floerOperator_eq_zero`,
with Tau Ceti's `sectionCoord`). These two lemmas do not apply at a
thickened trajectory as they stand: there the Floer operator is minus the
perturbation, not zero (`cylinderOperatorOfTerms_eq_zero`), and the structure
and the Hamiltonian move with `ℓ` along a family. The regular locus
instead takes the `sectionCoord` derivative of the whole left side of
`cylinderOperatorOfTerms_eq_zero`, which is zero at `x`; the derivative of a
section at a zero needs no connection, so this operator is intrinsic.
How it relates to Tau Ceti's `floerLinearization` (that operator plus
terms of order zero, from the derivative of the perturbation in `u` and
the direction of `ℓ`) is
in *The comparison with weighted Sobolev spaces*, below.

- **Variations.** `Floer.ThickenedTrajectory.Variation x`
  (`Regular/Variation.lean`), a structure for a smooth family through `x`
  with the curve fixed:
  - `u : ℝ → x.domain.punctured → M` with `u 0 = x.u`, jointly smooth
    in `(τ, z)` on each cylinder through `cylinderPoint i` and on each
    sphere through `spherePoint hv`. As `u τ` is a map on the glued
    punctured curve, it agrees at the nodes between spheres and at
    those between a sphere and a cylinder with no further condition. The
    breaking punctures and the marks $x^\pm$ are not in `punctured`;
    nothing is matched there, since the orbits at the ends stay fixed.
  - `e : ℝ → ∀ α : A, α.val.2.E`, smooth, with `e 0 = x.e`.
  - `χ : ℝ → Fin (x.domain.length + 1) → Fin n → ℝ`, smooth, with
    `χ 0 i` the point at time `0` of `x.flowLine i`
    (`SimplexFlowLine.equivOrderPolytope`) and each `χ τ i` a point of
    the simplex with the same start and end vertex; the flow lines of
    the family are `SimplexFlowLine.through (χ τ i) _`. A line is its
    point at time `0`, and the points with given vertices are those
    whose coordinates equal to `0` and to `1` are the same, so the
    breaking and the orbits stay. Since `χ τ i` is monotone, its
    derivative at `τ = 0` also vanishes on the coordinates equal to `0`
    or `1` and takes one value on coordinates where `χ 0 i` is equal:
    the directions are those of the smallest face of the order polytope
    through `χ 0 i`. A constant line, and every line for `n = 0`, does
    not move.
  - Decay: on each cylinder the variation of `u`,
    `ξ i z := curveVelocity (fun τ ↦ u τ (x.domain.cylinderPoint i z)) 0`,
    tends to the zero section at both ends: `⟨_, ξ i z⟩` in
    `TangentBundle I M` tends to the set of zero vectors, a compact set
    since `M` is, along `Filter.comap (fun z ↦ |z.1|) atTop`. No metric is
    chosen.

  The smoothness in `(τ, s)` of `(SimplexFlowLine.through (χ τ i) _).curve s`
  is `contDiffOn_simplexFlow_comp`, and that of `σ.J` and
  `σ.flowLineHamiltonian` along it is
  `JHSimplex.contDiffOn_almostComplexInChartAt_uncurry_cylinderJ` and
  `JHSimplex.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt`.
  The decay of its derivative in `τ` as `s → ±∞` is in
  `Simplex/FlowLineVariation.lean`. That the derivatives of `σ.J` and of
  the Hamiltonian vector field along the flow lines vanish for `|s|`
  large, in every direction of the simplex and with no vertex fixed, is
  `JHSimplex.eventually_flowStructureDeriv_eq_zero_atTop` and
  `JHSimplex.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atTop`,
  with their versions at `-∞`.
- **The linearized operator.** For unfoldings
  `w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)` and a variation `v`
  (`Regular/Linearization.lean`):
  - `x.cylinderLinearization w v i z`, a vector at
    `x.u (x.domain.cylinderPoint i z)`: the derivative at `τ = 0`, read
    through Tau Ceti's `sectionCoord` at that point, of the left side of
    `cylinderOperatorOfTerms_eq_zero` for the map `u τ`, the flow line
    `SimplexFlowLine.through (χ τ i) _` and the vectors `e τ`, with the
    terms `x.regCylinderTerm w α` of *Moving marks* below in place of
    `cylinderPerturbation`;
  - `x.sphereLinearization w v hv z`, the derivative
    (`StableMap.sectionDeriv`, for the sphere components with
    `C := fun _ ↦ OnePoint ℂ`) of the left side of
    `sphereOperatorOfTerms_eq_zero`, whose structure is that of the
    flow line `SimplexFlowLine.through (χ τ (attachedIndex v)) _` at the
    attachment point and so moves with `τ`, with the terms
    `x.regSphereTerm w α` in place of `spherePerturbation`.

  `StableMap.IsRegularAt`, `StableMap.linearization` and
  `StableMap.Perturbation` are not used: they ask nothing of compactness,
  but they keep one structure `J`, while here it moves with `ℓ`, which
  varies, as Pardon asks; and they put no decay on the families or on the
  targets, which the cylinders need. What is shared is
  `StableMap.sectionDeriv` on the spheres and the curve charts below.
- **Regularity.** `Floer.ThickenedTrajectory.IsRegularAt x w : Prop`
  (`Regular/Linearization.lean`): for every family `η i z` of vectors at
  `x.u (x.domain.cylinderPoint i z)`, smooth as a map into
  `TangentBundle I M`, of period one in `t` and zero for `|s|` large, and
  every smooth section on the spheres whose values are antilinear (as in
  `StableMap.IsRegularAt`), there is a variation whose cylinder and
  sphere linearizations are these. On a cylinder the equation is the
  value of a $(0,1)$-form on $\partial_s$, a vector, so no antilinearity
  is asked there. The targets have compact support in `s` and the
  variations only decay: near a nondegenerate orbit the operator is
  close to $\partial_s+A$ with $A$ invertible, whose preimages of
  compactly supported sections decay exponentially but are not
  compactly supported, so variations of compact support would not be
  enough.
- **Moving marks.** The marks `(marking α).point (.inr k)` are where
  `(u, t, ℓ)` meets the divisor of `α`, so they move with `u` and with
  `ℓ`, the divisor lying in $M\times S^1\times\Delta^n$; the coordinate
  `t` of a point of the fixed curve does not move. As for stable maps,
  the regular locus uses a term that depends on `(u, χ)` only through
  finitely many values and has the first-order behaviour of Pardon's
  term (`Regular/MarkTerm.lean`):
  - `Floer.IsTransverseAt.normalEquiv` (`Trajectory/Transverse.lean`):
    at a point of a surface where the map meets the divisor
    transversally, the normal coordinates of a chart after the
    derivative of the map are a linear map from a space of dimension two
    onto `ℝ × ℝ`, so an isomorphism. The correction below does not depend
    on the chart, since all charts have the same kernel of normal
    coordinates (`DivisorChart.ker_normalDeriv_eq`).
  - `x.markCorrection α k`: the displacement at the `k`-th mark of the
    point of `M` (read in the extended chart at `x.u` of the mark and
    cut off by a `SmoothBumpFunction`, as `chartDisplacement`
    does) and of the point of the flow line at the coordinate `s` of the
    mark (a vector of `ℝⁿ`, read in the face by the linear part of
    `simplexFaceRetract`; the flow is not linear in `χ`), sent to the
    tangent space of the curve at the mark by minus the inverse of
    `normalEquiv` after the normal
    coordinates, so that the moved mark stays on the divisor to first
    order.
  - `x.regCylinderTerm w α` and `x.regSphereTerm w α`: the terms
    `cylinderPerturbation` and `spherePerturbation` at the fixed `φ α`
    (the frozen term) plus the derivative of the pullback along the
    unfolding `w α` in the marks, `CurveChart.pullbackIsoDeriv`, in the
    direction of the corrections carried to the fibre by the differential
    of `φ α`; since `(φ α).perm = 1`, the `k`-th correction moves the
    `k`-th auxiliary mark, and no reindexing as in `ThickenedMap.markTerm`
    is needed. They take the map and the simplex coordinate on the
    punctured domain, read at the marks; at `x.u`, the simplex coordinate
    of `x.map` and `x.e` they are the frozen terms, so the thickened
    equation holds for them.
  - `x.movingPullback w α` (`Regular/MovingPullback.lean`), Pardon's
    term: the pullback along `iso y` after `φ α`, `y` the points near the
    marks where `(u τ, t, ℓ τ)` meets the divisor, carried to the fibre;
    and `x.deriv_movingPullback_eq`, two theorems (on the cylinders,
    `Variation.sectionLinearization_movingCylinderOperator`, for the
    operator `movingCylinderOperator`; on the spheres,
    `Variation.sectionDeriv_movingSphereOperator`, for the operator
    `movingSphereOperator`): along every variation its derivative
    at `τ = 0` is that of the regular term, the marks being followed by
    the implicit function theorem, as in
    `ThickenedMap.exists_contMDiffAt_followedMarks_eq_markCorrection`.
    So the regular locus is Pardon's on smooth variations.

  Shared with *Gromov–Witten atlas*: `CurveChart.Unfolding`,
  `CurveChart.HasUnfoldings`, `CurveChart.unfolding_eventuallyEq`,
  `CurveChart.pullback` with its API, and `pullbackIsoDeriv`, which
  uses only the chart and a relative form and is moved from
  `StableMap.Datum` to `CurveChart` by a refactor first. A step of
  `StableMap/Thickening/Regular/MarkTerm/` that is stated on
  `ThickenedMap` but uses only a point of `M`, such as the cut-off
  displacement, is stated once for a point of `M` and used for both, by
  the same refactor.
- **Function spaces.** Smooth variations that decay, onto smooth
  sections of compact support in `s`, rather than Pardon's weighted
  Sobolev spaces. The two conditions agree: a weighted preimage of a
  smooth section of compact support is smooth by elliptic regularity and
  decays; conversely, a variation that tends to zero and whose image
  decays exponentially (the directions `ė` and `χ̇` give such images,
  since the flow lines and `∂ₜu - X_H(u)` converge exponentially) is in
  the weighted space, so the weighted range, which is closed, contains a
  dense subspace. The proof needs Tau Ceti's theory read along `u` in
  frames (`CovariantLinearization/Chart.lean`, `Sobolev/UnitaryFrame.lean`,
  `floerWeightedSobolevOperator`,
  `isFredholm_floerWeightedSobolevOperator_of_cylindrical_of_compatible`,
  `Sobolev/Regularity.lean`, `ExponentialDecay/`), so this comparison,
  `Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevL`, is in
  `Regular/Sobolev/` and gets a design issue of its own, as `Sobolev/`
  did for stable maps. The atlas does not need it, but the covering
  axiom of *Hamiltonian Floer cohomology* does (its obstruction spaces
  cover the cokernel of a Fredholm operator), and so does
  `SmallHamiltonian/Regular.lean` there. `ERRATA.md` records the
  difference (*Regular loci of thickened Floer trajectories ask for
  smooth decaying variations*).
- **The definition** (`Regular/RegLocus.lean`):
  `Floer.thickenedModuli.regLocus σ p q β h 𝔰 A : Set (thickenedModuli σ p q β h 𝔰 A)`,
  of the type of the field `regLocus` of `TauCeti.ImplicitAtlas.Core` at
  `A`: the classes of the `x` with `Subsingleton (Aut x)` and
  `∃ w, x.IsRegularAt w`, through `ObjectProperty.IsoClasses.lift`, as
  `StableMap.regLocus`. Its docstring carries the milestone line of
  `4CBV7` for the part that it is. API:
  - `ThickenedTrajectory.exists_isRegularAt_iff_of_hom`
    (`Regular/Invariance.lean`), which makes it well defined: an
    isomorphism keeps `b α`, so the same unfoldings serve both ends; it
    is a translation on each cylinder, with the flow line translated
    (`PreTrajectory.Iso.cylinderShift_vadd_flowLine`, and
    `simplexFlow` for the point `χ τ i`), and a Möbius map on each
    sphere, so composing with it carries variations to variations, the
    decay included, and the two linearizations to each other;
  - `mk_mem_regLocus_iff`, and `mem_regLocus_iff_forall`: when every
    chart of `A` has unfoldings, a regular point is regular for every
    family of unfoldings. As for `StableMap.mem_regLocus_iff_forall`,
    through `ThickenedMap.isRegularAt_regPerturbation_iff`, the proof
    goes through Pardon's moving term: both linearizations are rewritten
    by `deriv_movingPullback_eq`, and the moving terms of two families
    agree near `x` by `CurveChart.unfolding_eventuallyEq`;
  - `act_mem_regLocus`, the field of `ImplicitAtlas.Core`: `γ • x` has
    `b α` moved by `permEquiv.symm (γ α)` and `φ α` composed with
    `fibreIso`, so its unfoldings are those of `x` composed with
    `fibreIso`, as in `StableMap.act_mem_regLocus`.

  *Hamiltonian Floer cohomology* takes `regLocus` and `act_mem_regLocus`
  for its atlas; `isOpen_regLocus` and `mem_regLocus_of_footprintMap_mem`
  are its gluing clause (Decisions 2 and 11), stated for this
  `regLocus`, and its covering axiom uses the comparison of
  `Regular/Sobolev/`.

Issues of the regular locus, in build order:

1. A refactor of *Gromov–Witten atlas*: `CurveChart.pullbackIsoDeriv`,
   with `pullbackIsoDerivₗ` and their smoothness lemmas, out of
   `StableMap.Datum`, and the cut-off displacement of
   `ThickenedMap.markDisplacement` for a point of `M`; every use
   updated.
2. `Simplex/FlowLineVariation.lean`: families of flow lines with fixed
   vertices and the decay of their derivative. Needs nothing new.
3. `Regular/Variation.lean`: `Variation`, the variation `ξ`, its decay,
   and the constant variation. Waits for 2.
4. `Trajectory/Transverse.lean` and `Regular/MarkTerm.lean`:
   `normalEquiv`, `markCorrection`, `regCylinderTerm`, `regSphereTerm`
   and their values at `x`. Waits for 1 and 3.
5. `Regular/Linearization.lean`: the two linearizations and
   `IsRegularAt`. Waits for 4.
6. `Regular/MovingPullback.lean`: Pardon's term and
   `deriv_movingPullback_eq`. Waits for 5; split again if it is large.
7. `Regular/Invariance.lean`: `exists_isRegularAt_iff_of_hom`. Waits
   for 5.
8. `Regular/RegLocus.lean`: `regLocus`, `mk_mem_regLocus_iff`,
   `mem_regLocus_iff_forall`, `act_mem_regLocus`. Waits for 6 and 7.
9. A design issue for `Regular/Sobolev/`, the comparison with Pardon's
   weighted Sobolev spaces, after a survey of the Tau Ceti files above.
   Waits for 5.

#### The comparison with weighted Sobolev spaces (`Thickening/Regular/Sobolev/`)

This subsection is the design that issue 9 above asked for. It plans
`Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevL`: a class
is in `regLocus` exactly when its automorphism group is trivial and, for
some family of unfoldings `w`, a continuous linear map `x.sobolevL …`
between weighted Sobolev spaces is onto. The form is that of
`StableMap.mk_mem_regLocus_iff_surjective_sobolevL`: a realization of the
linearization as an elliptic part plus a part of finite rank, its
Fredholm property, and regularity in both directions.

**What Tau Ceti has, and what it lacks.** At `9417c6f` the Sobolev
theory of the Floer operator on the cylinder is for maps into a
finite-dimensional space. `TauCeti.CylinderSobolev.W1p V p` and
`TauCeti.jetOperator p stripMeasure a`, for a coefficient field `a` on
jets, give the operators of order one, for $1\le p<\infty$; the weight
$e^{\kappa(s)}$ enters by conjugation, as the shift of `a` by
$-\kappa'(s)$ on values (`TauCeti.SymplecticForm.floerWeightedSobolevOperator`,
with `p = 2`). For a coefficient field whose principal part is that of
two invertible models, and which tends to them at the ends, the cylinder
parametrix gives the Fredholm property
(`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`,
`Analysis/Sobolev/Cylinder/Parametrix.lean`). The models
$\partial_s+i(\partial_t-S_t)$ are invertible on `W1p` for $2\le p<\infty$
when $S$ is a $C^1$ loop, infinitesimally symplectic for `Im ⟪·, ·⟫`,
with `LinearMap.det (1 - dysonSeriesLeft S 1) ≠ 0`
(`TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`,
`Floer/Sobolev/Stationary.lean`), and
`TauCeti.SymplecticForm.isFredholm_floerWeightedSobolevOperator_of_cylindrical_of_compatible`
(`Floer/Sobolev/FrameFredholm.lean`) applies this, in unitary frames
(`TauCeti.SymplecticForm.exists_unitaryFrame`), to the weighted operator,
the weight shifting the loops at the ends by $\mp\delta J$. Weak solutions
of a first-order equation with principal part $\partial_s+i\partial_t$
and smooth lower-order terms are smooth
(`TauCeti.CylinderSobolev.contDiff_add_continuousValue_of_ae_eq_zero`),
and elements of `W1p` for $p>2$ have bounded continuous representatives
(`TauCeti.CylinderSobolev.continuousValue`). For maps into `M` Tau Ceti
has only the pieces: the reading of the covariant linearization in a
frame along the map as $\partial_s+J'\partial_t+S$
(`TauCeti.SmoothTwoForm.floerLinearization_apply_apply`,
`Floer/CovariantLinearization.lean`), its reading in a chart
(`CovariantLinearization/Chart.lean`) and in a unitary frame along an
orbit (`CovariantLinearization/UnitaryFrame.lean`), and exponential
convergence of a Floer half-cylinder at a nondegenerate orbit in a chart
(`ExponentialDecay/Manifold.lean`). There is no Sobolev space of
sections along a map of a cylinder into `M`, and no exponential decay of
solutions of the linear equation.

**Choices.**

- **Cylinders are read in frames.** Along the cylinder `i` of `x` the
  sections are read in a frame `Φ` along
  `z ↦ x.u (x.domain.cylinderPoint i z)` that is complex-linear for the
  structure of the flow line `x.flowLine i`, and unitary for `ω` only
  near the ends: `Floer.JHSimplex` asks the structures to tame `ω`
  everywhere but to be compatible with it only near the vertices, and a
  frame unitary for `ω` at a point forces compatibility there. So a
  section is `Φ ζ` with `ζ` valued in a complex inner product space
  `F`, `Module.finrank ℝ E = 2 * Module.finrank ℂ F`.
  In such a frame the principal part is $\partial_s+i\partial_t$, the
  principal part of Tau Ceti's models, so the parametrix applies with no
  deformation of the structure, as in `FrameFredholm.lean`; unitarity
  near the ends makes the limit loops infinitesimally symplectic. The
  frame is an argument of the theorem, as the bundle atlases of the
  spheres are for stable maps, and its existence is a lemma of its own.
- **Exponent and order.** The spaces are of order one, as Tau Ceti's
  cylinder spaces are, with an exponent $2<r<\infty$: then the sections
  are continuous, so the domain can ask them to agree at the nodes
  between spheres and at the points of attachment of spheres to
  cylinders, which order one and $r=2$ would not allow. The spheres take
  the spaces of the stable-map case for `k = 0`:
  `TauCeti.SobolevSection (𝒜 a) volume r 1` and
  `TauCeti.zeroOneSobolevSections (𝒜 a) volume r 0`, for finite bundle
  atlases `𝒜 a` of the complex bundles
  `(J_a).pullbackComplexStructure (x.u on a)`, `J_a` the structure of the
  flow line at the point of attachment of `a`.
- **The weight.** A smooth `κ : ℝ → ℝ` with `deriv κ s = -δ` for
  `s ≤ -R` and `deriv κ s = δ` for `s ≥ R`, so $e^{\kappa}$ is
  comparable to $e^{\delta|s|}$; a section `Φ η` is in the weighted space
  when $\zeta=e^{\kappa}\eta$ is in `W1p F r`, and on `ζ` the operator is
  the frame coefficient field shifted by `-deriv κ s` on values. Following
  the approving review of #23419, `δ` is taken below the spectral gaps
  of the asymptotic operators at the orbits of the ends
  (`IsAdmissibleWeight`, below). The finite term vanishes for `|s|` large
  (`exists_cylinderFiniteTerm_eq_zero`), so it puts no condition on `δ`.
- **The parameters.** The directions of the flow lines are the vectors
  `χ̇ i : Fin n → ℝ` that vanish on the coordinates of `x.flowLine i 0`
  equal to `0` or `1` and are equal on its equal coordinates (the
  smallest face of the order polytope through it, as for `Variation.χ`),
  and the directions of the vectors are `ė : ∀ α : A, α.val.2.E`; both
  are finite-dimensional.
  The domain is the closed subspace, of finite codimension, of
  $\prod_i$ `W1p F r` $\times\prod_a$ `SobolevSection (𝒜 a) volume r 1`
  $\times$ (directions `χ̇`) $\times$ (directions `ė`) of the elements whose
  sections agree at the nodes, the value on a cylinder at the point of
  attachment `z₀` being `Φ z₀ (exp (-κ z₀.1) • continuousValue ζ z₀)`.
- **The comparison with Tau Ceti's linearization** is one lemma on the
  cylinders, as the same review asks, and one on the spheres: the
  thickened linearization is the covariant one plus a term of order zero
  plus a term of finite rank, which carries the derivative in the
  direction of the flow line, which is not a derivative in `u`.

**Files**, all in `Thickening/Regular/Sobolev/`:

- `Comparison.lean`. For a torsion-free connection `cov` on `M`:
  - the term of order zero is `x.cylinderFrozenDeriv i z cov`
    (`Sobolev/CylinderFrozenDeriv.lean`), the covariant derivative in the
    target point of the frozen perturbation terms, the structure applied to
    the second one included; the mark terms vanish at `x`, and no term in
    `cov.difference` is needed;
  - `x.cylinderFiniteTerm w i z`, a continuous linear map
    `x.FiniteDirections →L[ℝ] E`
    from the vectors at the extra marks, the directions `χ̇` and the directions
    `ė` to the tangent space at `x.u (cylinderPoint i z)`, with the tangent
    spaces read as `E`, so that it has an operator norm: the
    derivative of `x.cylinderOperator w` at fixed `x.u` along
    `(χ, e)`, which is a plain derivative since the base point does not
    move, through the structure and the Hamiltonian of the flow line
    (`σ.J`, `σ.flowLineHamiltonian`), the factor `J` and the simplex
    coordinate read at the marks, plus the derivative through the values
    of the map at the extra marks;
  - `x.cylinderLinearization_eq_floerLinearization_add`: along every
    variation `v`, `x.cylinderLinearization w v i z` is Tau Ceti's
    `ω.floerLinearization cov` for the structure and the Hamiltonian of
    `x.flowLine i`, applied to `v.cylinderVariation i` at `z`, plus
    `x.cylinderFrozenDeriv i z cov (v.cylinderVariation i z)` plus
    `x.cylinderFiniteTerm w i z` of the variation at the extra marks,
    `deriv v.χ 0` and `deriv v.e 0`. The Floer operator plus the frozen
    perturbation terms vanishes at `x`, so its linearization is its
    covariant derivative, which `TauCeti.SmoothTwoForm.alongCurve_floerOperator`
    splits;
  - the operator norm of `x.cylinderFiniteTerm w i z` depends on the
    chart that `ChartedSpace E M` picks at `x.u (cylinderPoint i z)`, and
    rescaling those charts along a sequence of points makes it unbounded,
    so it is read in a frame, in `Weighted/Cylinder.lean`.
- `SphereComparison.lean`: `x.sphereLinearization_eq_add`, on each
  sphere the derivative at the fixed structure `J_a` is a smooth real
  Cauchy–Riemann operator on `(J_a).pullbackComplexStructure (x.u on a)`
  (`TauCeti.IsRealCauchyRiemannOperator`), as in
  `ThickenedMap.linearizationSplitting`, whose steps at a fixed
  structure are used as they stand, plus a term of finite rank: the
  derivative through `J_a` in the direction `χ̇` of the flow line at the
  point of attachment, the directions `ė` and the extra marks. Its values
  are smooth `(0,1)`-forms, as `LinearizationSplitting.isZeroOneForm`
  asks.
- `Frame/Basic.lean`: `Floer.ThickenedTrajectory.CylinderFrame x i F`, a
  structure with `toFun : ℝ × ℝ → F →L[ℝ] E`, invertible values, smooth
  as a map into the tangent bundle on each vector, of period one in `t`,
  carrying `Complex.I` to the structure of `x.flowLine i` at `x.u`
  everywhere, `Φ z (Complex.I • v) = J (Φ z v)`, and `Im ⟪·, ·⟫` to `ω`
  for `R ≤ |z.1|`, some `R`, where the structure of the flow line is that
  of a vertex and compatible with `ω` (`eventually_J_eq`, `compatible`),
  and asymptotic at `±∞` to loops of unitary frames
  along the orbits of the ends, uniformly in `t` with the first
  derivatives (`Floer.TendstoLoopC1` in the charts of the tangent bundle). API, in
  `Frame/Coeff/`: `frameCoeff Φ`, the coefficient field on jets of
  $\Phi^{-1}(D+Z)\Phi$, with `D` the covariant linearization and `Z` the
  term of order zero of `Comparison.lean`, from
  `floerLinearization_apply_apply`; it does not depend on `cov`, at every
  jet: a change of connection by `A` adds `A(ξ, F(u))` to `D`
  (`floerLinearization_sub_floerLinearization`) and `A(ξ, P(u))` to `Z`,
  for `F` the Floer operator and `P` the frozen perturbation terms, and
  `F + P` vanishes at `x`; its principal part is $\partial_s+i\partial_t$,
  it has period one in `t`, and it tends at `±∞` to the stationary fields
  $\partial_s+i(\partial_t-T^\pm_t)$ of loops `Φ.limitLoopAtBot`, `Φ.limitLoopAtTop`,
  infinitesimally symplectic, whose return maps are conjugate to the
  derivatives of the return maps of the orbits, as in
  `CovariantLinearization/UnitaryFrame.lean`.
- `Frame/Exists.lean`: `x.nonempty_cylinderFrame`. A complex-linear frame
  along the loop `t ↦ x.u (x.domain.cylinderPoint i (0, t))`, which
  closes up because `GL(n, ℂ)` is connected; carried along the lines of
  fixed `t` by parallel transport, the linear equation `alongCurve`
  equal to zero solved in charts, for the connection
  $\tilde\nabla=\nabla-\tfrac12 J(\nabla J)$, with $\nabla$ torsion-free
  and $J$ the structure of the flow line, which preserves $J$, so that
  the frame stays complex-linear; then made orthonormal at each point,
  by a smooth complex Gram–Schmidt process, for the Hermitian metric of
  the tame structure, whose real part is the symmetrization of
  $\omega(\cdot,J\cdot)$. Where the structure is compatible, for
  `R ≤ |z.1|`, that metric has imaginary part `ω`, so the frame is
  unitary for `ω` there. The limits at the ends do not come from the
  transport: the limit of a transported frame is a loop whose `k`-th
  derivative in `t` needs every `∂ₜᵏ∂ₛu` to be integrable in `s`, while
  `IsUnitaryLoopFrame` asks for a smooth loop. So, before it is
  normalized, the complex frame `Φ = x.cylinderComplexFrame i hdim` is
  changed near each end into one that is there a smooth function of `t`
  and of the point of `x.u` read in a periodic chart along the orbit;
  its limit is the value of that function on the orbit. This needs no
  decay of `u` beyond `C¹` convergence in the chart. At `+∞` (at `-∞` the
  same, with `s ↦ -s`):
  - *The chart.* From `Floer.exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atTop`
    (`Floer/ExponentialDecay/HalfCylinder.lean`) for the data of the
    vertex: `ρ > 0`, a loop of unitary frames `ψ` along the orbit `γ`,
    `κ : ℝ × F → M` smooth on `univ ×ˢ ball 0 ρ` and periodic in `t`,
    with `κ (t, 0) = γ t`, `d κ_t (0) = ψ t` and `d κ_t` invertible on the
    ball, and `a` and `v` with `x.cylinderMap i (s, t) = κ (t, v (s, t))`
    for `s > a`, `v` smooth there and periodic in `t`, and
    `‖v‖ + ‖D v‖ → 0` uniformly in `t`. Write `J'_t (y)` for the structure
    of the vertex pulled back along `κ t` at `y`
    (`Floer.loopChartAlmostComplexStructure`, `LoopChart/Structure.lean`),
    smooth in `(t, y)` and equal to `Complex.I` at `y = 0`.
  - *The change.* Take `S > a` past the times where the structure of the
    flow line is that of the vertex, and
    `r s = s - (s - S - 1) θ (s - S - 1)` with Mathlib's
    `Real.smoothTransition` for `θ`, so that `r s = s` for `s ≤ S + 1`,
    `r s = S + 1` for `s ≥ S + 2`, and `S + 1 ≤ r s ≤ s` in between. For
    `s > S` put `B (s, t) = (d κ_t (v (r s, t)))⁻¹ ∘ Φ (r s, t)`, a map
    `F →L[ℝ] F`, and `Φ' (s, t) = d κ_t (v (s, t)) ∘ C (s, t)`, with
    `C (s, t)` the complex-linear part of `B (s, t)` from `Complex.I` to
    `J'_t (v (s, t))` (Tau Ceti's
    `TauCeti.complexLinearPartContinuousLinearMap`); for `s ≤ S` put
    `Φ' = Φ`. For `S < s ≤ S + 1` both give `Φ`, since `B` is then
    already complex linear, so `Φ'` is smooth; it is periodic and complex
    linear for the structure of the flow line. As `B` is complex linear
    into `J'_t (v (r s, t))`,
    `C = ½ (1 - J'_t (v (s, t)) J'_t (v (r s, t))) B`, which is
    invertible once `S` is large, both structures being then close to
    `Complex.I`. For `s ≥ S + 2`, `Φ' (s, t) = G (t, v (s, t))` with
    `G (t, y) = d κ_t (y) ∘ C_y (B (S + 2, t))`, `C_y` the complex-linear
    part into `J'_t (y)`; for some `ρ' ∈ (0, ρ]`, `G` is invertible and
    smooth into the tangent bundle on each vector on
    `univ ×ˢ ball 0 ρ'`, and `‖v (s, t)‖ < ρ'` for `s ≥ S + 2`, if `S` is
    large.
  - *The normalization and the limit.* `x.cylinderUnitaryNormalization`
    of `Φ'` (`Sobolev/Frame/Unitary.lean`) has the fields other than the
    limits, by the lemmas of that file. For `s ≥ S + 2` it is
    `Ĝ (t, v (s, t))`, with `Ĝ (t, y)` the unitary normalization
    `Tames.unitaryNormalizationAt` of `G (t, y)` at `κ (t, y)` for the
    structure of the vertex, smooth by
    `SmoothTwoForm.contMDiffOn_unitaryNormalizationAt`. The limit is
    `t ↦ Ĝ (t, 0)`: smooth, periodic, invertible since `G (t, 0)` is,
    complex linear, and unitary for `ω` since the structure of the vertex
    is compatible (`eval₂_unitaryNormalizationAt_of_invariant`), so a loop
    of unitary frames. The points `(x.cylinderMap i z, Φ z w)` are
    `K_w (t, v (s, t))` for `K_w (t, y) = (κ (t, y), Ĝ (t, y) w)`, and
    their `C¹` convergence to `K_w (t, 0)` is the general lemma of
    `LoopC1Comp.lean` below.

  Files of this route, in build order:
  - `Floer/Moduli/Limit/LoopC1Comp.lean`:
    `Floer.tendstoLoopC1_comp_of_forall_eventually_norm_add_norm_fderiv_lt`.
    For a manifold `N` modelled on `I'`, `K : ℝ × F → N` of class `C¹` at
    each point `(t, 0)`, a filter `l` on `ℝ`, and `v : ℝ × ℝ → F` such that
    for every `ε > 0`, eventually along `l`, for all `t`, `v` is
    differentiable at `(s, t)` and `‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ < ε`:
    `TendstoLoopC1 I' (fun z ↦ K (z.2, v z)) (fun t ↦ K (t, 0)) l`. In the
    chart at `K (t₀, 0)` the derivative of `φ ∘ K` is uniformly continuous
    on a compact neighbourhood of `(t₀, 0)`, and the chain rule bounds
    `loopC1Dist` by its oscillation there plus a constant times
    `‖v‖ + ‖D v‖`.
  - `Floer/ExponentialDecay/HalfCylinder.lean`: the theorem of *The chart*
    at `-∞`,
    `Floer.exists_periodic_isSymplecticMapOn_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp_atBot`,
    from the loop-chart theorem at `-∞` in given charts, as at `+∞`, with
    the bound `C exp (κ' s)` for `s < a`.
  - `Sobolev/EndDecay.lean`: `ThickenedTrajectory.exists_loopChart_cylinderMap_atTop`
    and `_atBot`, these two theorems for `x.cylinderMap i` and the data of
    the vertex of each end, from the file's
    `eventually_isComplexLinearMap_perturbedMFDeriv_atTop` and `_atBot`,
    as its `C²` statements are derived.
  - `Frame/End/Basic.lean`:
    `ThickenedTrajectory.exists_complexFrame_eventually_eq_apply_loopChart`.
    There is `Φ'` with four properties of `x.cylinderComplexFrame`
    (invertible, smooth into the tangent
    bundle on each vector, periodic, complex linear for the structure of
    the flow line) and, at each end, chart data as above, `S`, `ρ'` and a
    `G`, invertible, smooth into the tangent bundle on each vector,
    and complex linear for the structure of the vertex at `κ (t, y)`, on
    `univ ×ˢ ball 0 ρ'`, and periodic in `t`, such that
    `‖v (s, t)‖ < ρ'` and `Φ' (s, t) = G (t, v (s, t))` for `s ≥ S` (for
    `s ≤ -S` at `-∞`).
  - `Frame/End/Limit.lean`: for such a `Φ'`, its unitary normalization
    along the cylinder has the limits that `exists_tendsto_atBot'` and
    `exists_tendsto_atTop'` ask for, the loops `t ↦ Ĝ (t, 0)`.

  The decay statements of `Sobolev/EndDecay.lean` are not used, and
  the transport property of `x.cylinderComplexFrame` is not needed.
- `Decay.lean`: linear exponential decay in a frame, the reading for
  `frameCoeff Φ` of a general statement that sits in a general Floer
  file, `Floer/ExponentialDecay/Linear.lean` (a folder of that name if it
  is long). The general statement: let `a` be a continuous field
  `ℝ × ℝ → F × F × F →L[ℝ] F` of period one in `t`, with principal part
  `a z (0, b, c) = b + Complex.I • c`, tending uniformly in `t` as
  `s → ∞` to Tau Ceti's `Floer.stationaryJetCoeff` of an infinitesimally
  symplectic loop `T`; let `0 ≤ μ < λ`, with
  `IsNondegenerateDysonSeriesLeft (T - δ' • Complex.I) 1` for
  every `δ' ∈ Icc 0 μ`, that is, no eigenvalue of the asymptotic operator
  in `[0, μ]`. If `ζ` is smooth, of period one in `t`, tends to zero as
  `s → ∞` uniformly in `t`, and `‖a z (jet ζ z)‖ ≤ C exp (-λ s)` for
  `s ≥ s₀`, then `‖ζ z‖ ≤ C' exp (-μ s)` for `s ≥ s₀`, and for every
  `1 ≤ r < ∞` the `L^r` norm of `jet ζ` on the window
  `[s, s + 1] × [0, 1]` is at most `C_r exp (-μ s)`. The same holds at
  `-∞` with `T + δ' • Complex.I` and `exp (μ s)`, by the reflection
  `s ↦ -s`. For `frameCoeff Φ` the loops are `Φ.limitLoopAtTop` and
  `Φ.limitLoopAtBot`, as in `Weighted/Basic.lean`, and the convergence is
  `CylinderFrame.tendsto_frameCoeff_atTop` and `_atBot`, uniform in `t`
  by compactness and period one. The conclusion bounds no derivative
  pointwise: a sup bound on `a (jet ζ)` does not give one, even for
  $\partial_s+i\partial_t$, since `L^∞` elliptic estimates fail (#26240
  gives a counterexample); a pointwise bound would need bounds on the
  derivatives of `a` and of `a (jet ζ)`, which the users do not have.
  The proof is first order and uses only `L^∞` bounds. First the `L²`
  norms of the slices decay like `exp (-μ s)` (#26241): write
  $\partial_s\zeta=-A\zeta+g$ with $A=i(\partial_t-T)$, so that
  $\|g(s)\|_{L^2}\le\varepsilon(s)\|\zeta(s)\|_{L^2}+Ce^{-\lambda s}$ with
  $\varepsilon(s)\to0$; expand the slices in the eigenbasis of Tau Ceti's
  `TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul`;
  solve by variation of constants, forward from `s₀` for the eigenvalues
  above `μ` and backward from `+∞` for the negative ones, which `ζ → 0`
  allows; and absorb the term in $\varepsilon$. A convexity argument for
  $\int_0^1|\zeta(s,t)|^2\,dt$ is not used: it needs $\partial_sA(s)$ and
  $\partial_s g$, and gives only the two-sided gap around `0`. Then the
  window bounds: Tau Ceti's local estimate on windows
  (`TauCeti.CylinderSobolev.exists_setLIntegral_jet_le`, `private` in
  `Analysis/Sobolev/Cylinder/LpEstimate.lean`, so copied as *Files* in
  `AGENTS.md` says) bounds `jet ζ` in `L^r` on a window by
  $\partial_s\zeta+i\partial_t\zeta$, which is `a (jet ζ)` minus a bounded
  term of order zero, and `ζ`, in `L^r` on a wider one; for `r < 2` that
  is at most `C_r exp (-μ s)` by Hölder, Mathlib's
  `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le` on a cut-off translate
  then puts `ζ` in every `L^q` on windows with the same rate, and the
  local estimate again gives every `r < ∞`; Morrey's estimate on unit balls
  (`TauCeti.CylinderSobolev.exists_enorm_le_mul_eLpNorm_jet_restrict_ball`,
  public in `Analysis/Sobolev/Cylinder/Morrey.lean`) gives the pointwise
  bound. The module docstring calls these results a linear version of the
  decay results of Salamon's lectures (`Salamon1999`), and says that no
  copy of them that is legally free to read was found, so that neither
  the statements nor the proofs were compared with them.
  Tau Ceti's `TauCeti.Geometry.Symplectic.Floer.ExponentialDecay` proves
  decay for the nonlinear equation by an action argument, which does not
  apply here.
- `Weighted/Basic.lean`, `Weighted/Cylinder.lean`, `Weighted/Realization.lean`:
  `Floer.ThickenedTrajectory.IsAdmissibleWeight Φ κ δ`:
  `0 < δ`, `κ` as above; for every `δ' ∈ Icc 0 δ` the loops
  `S = Φ.limitLoopAtBot + δ' • Complex.I` and
  `S = Φ.limitLoopAtTop - δ' • Complex.I` have
  `LinearMap.det (1 - dysonSeriesLeft S 1) ≠ 0`, that is, return maps
  with no eigenvalue one. The finite term needs no condition, since it
  vanishes for `|z.1|` large (`exists_cylinderFiniteTerm_eq_zero`); the
  spheres are compact and need no rate.
  `Φ.contDiff_inverse_comp_cylinderFiniteTerm w`: the finite term read
  in the frame, `z ↦ (Φ z).inverse ∘L x.cylinderFiniteTerm w i z`, is
  smooth, and does not depend on the charts of `M`; with
  `exists_cylinderFiniteTerm_eq_zero` it puts $e^{\kappa}\Phi^{-1}$ of the
  finite term into every `L^r` (`memLp_exp_smul_inverse_comp_cylinderFiniteTerm`).
  `exists_isAdmissibleWeight`: every `δ > 0` small enough is admissible,
  since the return maps depend continuously on `δ'` and are nondegenerate
  at `δ' = 0`. Then `x.sobolevDomain Φ 𝒜 κ r`,
  `isClosed_sobolevDomain`, the codomain
  $\prod_i$ `Lp F r stripMeasure` $\times\prod_a$
  `zeroOneSobolevSections (𝒜 a) volume r 0`, and
  `x.sobolevL w Φ hf 𝒜 κ r : x.sobolevDomain Φ 𝒜 κ r →L[ℝ] …`, on the
  cylinder `i` the operator of `frameCoeff Φ - deriv κ • fst` plus
  $e^{\kappa}\Phi^{-1}$ of the finite term, on the sphere `a` the
  `sobolevSuccL` of the Cauchy–Riemann operator plus the finite term;
  `sobolevL_apply`, and `sobolevL_of_variation`: on a variation whose
  cylinder variations are in the weighted space, `sobolevL` gives the
  weighted readings of the two linearizations. From `Decay.lean`:
  `Variation.cylinderVariation_mem_W1p`, the cylinder variation of a variation
  whose linearizations are of compact support is in the weighted space,
  for an admissible weight: near the ends the finite term and the
  linearization both vanish, so the operator of `frameCoeff Φ` on the
  reading is zero there, and the condition on the shifted loops holds on
  `[0, μ]` for some `μ > δ`, since nondegeneracy is open in `δ'`, so the
  window `L^r` bounds of `Decay.lean` at the rate `μ` sum against the
  weight.
- `Fredholm.lean`: `x.isFredholm_sobolevL` for an admissible weight and
  `2 < r < ∞`: on each cylinder from
  `isFredholm_jetOperator_comp_subtypeL_of_isInvertible`, the models
  being invertible by
  `TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`
  for the shifted loops, which stay infinitesimally symplectic since
  multiplication by `Complex.I` is; on each sphere from Tau Ceti's
  `isFredholm_sobolevSuccL`; then the product, the node subspace of
  finite codimension and the term of finite rank, as
  `StableMap.LinearizationSplitting.isFredholm_sobolevL` does with the
  library's `ContinuousLinearMap.isFredholm_of_apply_eq_piMap_fst_add`.
- `Regularity.lean`: `x.isRegularAt_iff_surjective_sobolevL` for an
  admissible weight and `2 < r < ∞`, and
  `Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevL`, from
  it and `mk_mem_regLocus_iff`. If `sobolevL` is onto, a weighted
  preimage of smooth targets of compact support is smooth
  (`contDiff_add_continuousValue_of_ae_eq_zero` on the cylinders, the
  library's `exists_contMDiffSection_of_sobolevSuccL_eq_ofContMDiffSection`
  on the spheres), its cylinder sections tend to zero since
  $e^{-\kappa}$ does and `continuousValue` is bounded, and it is the
  variation of the family `τ ↦ F (τ, ξ)` of
  `exists_contMDiff_tangentBundle_curves`, with the flow lines through
  `χ + τ χ̇` and the vectors `e + τ ė`, as in
  `StableMap.isRealizedAt_of_contMDiff`. Conversely, if `x` is regular,
  the range of `sobolevL` is closed (`Fredholm.lean`) and contains the
  smooth targets of compact support, by `Variation.cylinderVariation_mem_W1p` and
  `sobolevL_of_variation`, which are dense in the codomain
  (`TauCeti.denseRange_smoothZeroOneSectionsToSobolev` on the spheres and
  smooth functions of compact support in `Lp` on the cylinders).

Of the plan's condition, unweighted $W^{k,p}$ with $k$ large (`KS994@1`,
to which `D7YBY@5` defers), this subsection proves neither the higher
orders, which *The comparison at every order* below plans, nor the case
without weight; `ERRATA.md` records how they relate
(*Regular loci of thickened Floer trajectories ask for smooth decaying
variations*).

Issues of the comparison, in build order:

1. `Sobolev/Comparison.lean`. Needs nothing new.
2. `Sobolev/SphereComparison.lean`. Needs nothing new.
3. `Sobolev/Frame/Basic.lean`. Waits for 1.
4. `Sobolev/Frame/Exists.lean`. Waits for 3 and for issue 5 of the decay at
   the ends (`Sobolev/EndDecay.lean`, which its route extends); split
   along the files of its route, in their order.
5. `Sobolev/Decay.lean`. Waits for 3.
6. `Sobolev/Weighted/`. Waits for 2 and 5.
7. `Sobolev/Fredholm.lean`. Waits for 6.
8. `Sobolev/Regularity.lean`. Waits for 7 and for issue 8 of the regular
   locus (`Regular/RegLocus.lean`).

#### The comparison at every order (`Regular/Sobolev/HigherOrder/`)

This subsection is the design that #33739 asks for before it is built. It
plans the comparison of `regLocus` with the weighted `W^{k,p}`
realizations, for every `k ≥ 1` and `2 ≤ p < ∞` with `k p > 2`. It
follows the recommendation of item 6 of the study of #33730, and the shorter
route of the outside review on #33739, in place of that study's separate
treatment of kernels and cokernels. No file of the subsection above
changes, and nothing in `Floer/Cohomology/Gluing/` waits for these files.
Nor do these files import anything under `Floer/Cohomology/`, since
*Hamiltonian Floer cohomology* builds on this part: the single-trajectory
lemmas that `HigherOrder/H1.lean` uses, once in `Gluing/Linear/Exponent/`,
sit in `Regular/Sobolev/Weighted/` since issue 8 below moved them.

**Conventions.** As in Tau Ceti's `sobolevSuccL`, the index `k` of a
declaration below is the order of the codomain: the realization of index
`k` goes from order `k + 1` to order `k`, and the pairs of #33739 are
`(k + 1, p)` with `2 < (k + 1) p`. The order-one realization is the
existing `x.sobolevL w Φ hf 𝒜 κ r`, `2 < r < ∞`.

**What it answers.**

- *The directions `ė`.* They are already in `sobolevL`: the factor
  `∀ α : A, α.val.2.E` of `SobolevProduct` is a variable of the domain,
  and `sobolevFiniteTermL` carries it. The realization of every order
  has the same finite factors and the same finite term, so "onto modulo
  the directions `ė`" is plain surjectivity, as at order one.
- *The regular locus.* The main theorem is stated through
  `Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevL`: its
  right side keeps `Subsingleton (CategoryTheory.Aut x)` and the
  quantifier over unfoldings `w` as they are, and only the surjectivity
  of `sobolevL` is exchanged for that of the order-`k` realization, by
  a linear statement at fixed `w`. It is phrased on the same footprint
  and the same thickening `A'`; no larger thickening enters.
- *Weights and exponents.* The weight stays `e^κ`, the same admissible
  `κ` at every order, applied by conjugation as at order one. The
  comparison is made with the order-one realization at an exponent
  `r ≥ p`: `r = p` when `p > 2`, and any `2 < r < ∞` when `p = 2`
  (then `k ≥ 1`). On a unit window, `W^{k + 1, p}` lies in `W^{1,r}`
  when `p ≤ r` and `1/p - k/2 ≤ 1/r`, and the window norms sum in
  `ℓ^p ⊂ ℓ^r`, with norm one. So the order-`(k + 1)` space lies in the
  order-one space with the same weight. The remark of the review on the
  rates concerns the anchored norms of bubble necks in the uniform
  gluing, which do not occur here.
- *The kept node.* At a fixed trajectory the spheres are closed surfaces
  and the nodes are point conditions, as in `sobolevDomain`; there is no
  anchored node, so the gap that the review found in item 3 (ii) of the
  study does not arise. It concerns the gluing, where *The function
  spaces of the gluing in `W^{k,p}`* in
  `design/hamiltonian-floer-cohomology.md` compares the anchored space at
  `g = 0` with the flat one.
- *Frames.* The window estimates of order `k` need bounds on `k`
  derivatives of the coefficient field, uniformly on the cylinder.
  `CylinderFrame` asks only for `C¹` convergence at the ends, and its
  uses stay. The order-`k` statements ask that the coefficient field
  lie in Tau Ceti's `TauCeti.smoothBoundedDerivatives`, below, with a
  theorem that every cylinder has a frame for which it does, built as
  in `Frame/Exists.lean`:
  near each end that frame is `Ĝ (t, v (s, t))`, with `Ĝ` smooth, so its
  derivatives are bounded once those of `v` are.

**The route.** Write `X_h`, `Y_h` for the domain and codomain of index
`k` at exponent `p`, `X_l`, `Y_l` for those of `sobolevL` at `r`,
`i : X_h → X_l` and `j : Y_h → Y_l` for the inclusions, and `D_h`, `D_l`
for the realizations, with `D_l ∘ i = j ∘ D_h`. This is the square of
Tau Ceti's `TauCeti/Analysis/Fredholm/Regularity.lean` and
`TauCeti/Algebra/Module/LinearMap/Index.lean`. Then `i` and `j` are
injective, `j` has dense range (smooth sections of compact support lie in
both codomains), the range of `D_l` is closed (`x.isFredholm_sobolevL`),
and elliptic regularity gives: if `D_l ξ ∈ range j`, then
`ξ ∈ range i`. From these alone, `i` maps `ker D_h` onto `ker D_l`, and
`D_h` is onto if and only if `D_l` is: if `D_l` is onto, a preimage of
`j η` is `i ξ'` and `D_h ξ' = η` by injectivity of `j`; if `D_h` is onto,
the range of `D_l` is closed and contains the dense `range j`. Adjoint
solutions are not used, so their decay is not assumed. Tau Ceti has
these steps, so no abstract file is added: the kernels are
`LinearMap.map_ker_eq_ker_of_regularity`, and the surjectivity follows
from `LinearMap.comap_range_eq_range_of_regularity` with
`ContinuousLinearMap.IsFredholm.range_sup_range_eq_top`, applied to the
`IsFredholm` of `x.isFredholm_sobolevL`.

**Files.**

- `Analysis/Sobolev/Cylinder/Wkp/Basic.lean`:
  `SymplecticGeometry.CylinderSobolev.Wkp F p k`, for `1 ≤ p < ∞`, the
  closure in `Lp` of the strip, with values in the iterated jets
  `∀ j : Fin (k + 1), ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ℝ × ℝ) F`,
  of the iterated jets of the test sections, as Tau Ceti's
  `TauCeti.CylinderSobolev.W1p` is for one derivative. API:
  `Wkp.lowerOrderL : Wkp F p (k + 1) →L[ℝ] Wkp F p k`, injective,
  and `Wkp.firstOrderL : Wkp F p (k + 1) →L[ℝ] W1p F p`, injective;
  `Wkp.toLpL : Wkp F p k →L[ℝ] Lp F p stripMeasure`, injective, with
  dense range; `toLp_iteratedJet_mem_Wkp`, the analogue of
  `TauCeti.CylinderSobolev.toLp_jet_mem_W1p`: a smooth section of period
  one whose iterated jet is in `Lp` defines an element, in particular
  one of compact support in `s`.
- `Analysis/Sobolev/Cylinder/Wkp/Embedding.lean`:
  `Wkp.inclusionL F p r k : Wkp F p (k + 1) →L[ℝ] W1p F r` (in `ℝ≥0∞`;
  for `p ≤ r < ∞` and `p⁻¹ - k / 2 ≤ r⁻¹`, hypotheses of its lemmas, it
  is injective and agrees with the value), from Tau Ceti's Sobolev embedding on discs
  (`Analysis/Sobolev/Local/SobolevEmbedding.lean`) on unit windows and
  `ℓ^p ⊂ ℓ^r`; the same for the codomains,
  `Wkp.inclusionLpL F p r k : Wkp F p k →L[ℝ] Lp F r stripMeasure`. For
  `(k + 1) p > 2` and `2 < r`, `continuousValue` of the image is the value of the section at
  each point.
- `Analysis/Sobolev/Cylinder/Wkp/Estimate.lean`: the window estimate of
  order `k`, built on `TauCeti.crInteriorEstimate` (with `J` the
  constant `Complex.I`, and `S` the term of order zero of the field,
  translated to the window) and `TauCeti.IsWeakCRSolution.memWkpLoc_succ`,
  not by differentiating `LocalEstimate.lean`. For a continuous field
  `a` on jets with principal part `b + Complex.I • c`, of period one,
  whose term of order zero satisfies `TauCeti.BddDerivOn ℝ k` on the
  whole cylinder, and
  `1 < p < ∞`: there is `A` with
  `eLpNormWkp p (window c) (k + 1) ζ ≤ A (eLpNormWkp p (window₂ c) k (a (jet ζ)) + eLpNorm ζ p (window₂ c))`
  for every `c` and every `ζ` of `W^{1,p}` on the wider window such that
  `a (jet ζ)` is in `W^{k,p}_loc` across the lines `t ∈ ℤ` there (as it
  is when it lies in the range of `Wkp.toLpL`), all read on `ℂ` through
  `translateChart c` (`exists_eLpNormWkp_succ_window_le`). What is
  left beyond Tau Ceti is the passage from discs of `ℂ` to periodic
  windows, as in `LocalEstimate.lean` and `Embedding.lean`. Then
  `Wkp.mem_range_firstOrderL_of_jetOperator_mem`: if `ζ ∈ W1p F p` and
  `jetOperator p stripMeasure a ζ` lies in the range of `Wkp.toLpL` at
  order `k`, then `ζ` lies in the range of `Wkp.firstOrderL`, by the window
  estimate summed in `ℓ^p`, by induction on `k`.
- `Analysis/Sobolev/Cylinder/Wkp/Operator.lean`: `Wkp.jetOperatorL a p k`,
  for `p ≠ ∞` and a field `a` of period one in `t` with
  `TauCeti.BddDerivOn ℝ k a univ`, from `Wkp F p (k + 1)` to `Wkp W p k`,
  with `toLpL ∘L jetOperatorL = jetOperator p stripMeasure a ∘L firstOrderL`
  (`Wkp.toLpL_comp_jetOperatorL`).
- `Regular/Sobolev/HigherOrder/Frame.lean`, with no new predicate: the
  condition on a frame `Φ` is
  `Φ.frameCoeff ∈ TauCeti.smoothBoundedDerivatives ℝ (ℝ × ℝ) _`, whose
  smoothness half is `contDiff_frameCoeff`.
  `CylinderFrame.weightedCoeff_mem_smoothBoundedDerivatives`: the same
  for `Φ.weightedCoeff κ` when `deriv κ` lies in
  `TauCeti.smoothBoundedDerivatives ℝ ℝ ℝ`, as it does for an admissible
  `κ` since `deriv κ` is constant off a compact interval, by `sub_mem`;
  `x.exists_cylinderFrame_frameCoeff_mem_smoothBoundedDerivatives i hdim`,
  a frame with the condition. Its proof takes the frame of
  `Frame/End/Basic.lean`, normalized as in `Frame/End/Limit.lean`, and needs
  `ThickenedTrajectory.exists_loopChart_cylinderMap_atTop` of
  `EndDecay.lean` with every derivative of `v` bounded for `s > a`:
  `v` solves the Floer equation in the loop chart,
  `∂ₛ v + J'_t(v) ∂ₜ v = J'_t(v) X_t(v)`, so
  `Floer.exists_norm_iteratedFDeriv_le_of_floer_atTop` of
  `Floer/ExponentialDecay/HigherOrder.lean` bounds every derivative of
  `v` once its first derivative is bounded (at `-∞` after the reflection
  `(s, t) ↦ (-s, -t)`). These bounds are the statements
  `exists_loopChart_cylinderMap_bounded_atTop` and `_atBot` of
  `HigherOrder/EndBound.lean`, a file of its own so that `EndDecay.lean`
  stays as it is. Exponential decay of the derivatives is not needed.
- `Regular/Sobolev/HigherOrder/FiniteTerm.lean`: the finite term read in
  the frame is smooth in `z`
  (`CylinderFrame.contDiff_inverse_comp_cylinderFiniteTerm` of
  `Weighted/Cylinder.lean`), from the smoothness of the
  structure, the Hamiltonian and the marks; with
  `exists_cylinderFiniteTerm_eq_zero` its weighted reading lies in every
  `Wkp F p k` (`iteratedJetLp_mem_Wkp` of `Wkp/Basic.lean`).
- `Regular/Sobolev/HigherOrder/Realization.lean`, for
  `hΦ : ∀ i, (Φ i).frameCoeff ∈ TauCeti.smoothBoundedDerivatives ℝ (ℝ × ℝ) _`,
  `1 < p < ∞` and
  `2 < (k + 1) p`: `x.sobolevDomainSucc Φ 𝒜 κ p k`, the closed subspace of
  `(∀ i, Wkp F p (k + 1)) × (∀ a, SobolevSection (𝒜 a) volume p (k + 1))
  × (directions) × (∀ α : A, α.val.2.E)` cut out by the same node and
  direction conditions as `sobolevDomain`, with the values read through
  `inclusionL` at any `r ≥ p` with `2 < r` (`sobolevEvalL` does not
  depend on `r`); the codomain
  `(∀ i, Wkp F p k) × (∀ a, zeroOneSobolevSections (𝒜 a) volume p k)`;
  `x.sobolevSuccL w Φ hf hΦ 𝒜 κ p k`, on the cylinder `i` the
  `Wkp.jetOperatorL` of `(Φ i).weightedCoeff κ` plus the weighted finite
  term, on the sphere `a` `sphereSobolevSuccL (hf a) (𝒜 a) p k` plus
  `sphereSobolevK`; `sobolevSuccL_apply`. The inclusions
  `x.sobolevDomainInclusionL` into `sobolevDomain Φ 𝒜 κ r` and
  `x.sobolevCodomainInclusionL` into the codomain of `sobolevL … r`, for
  `p ≤ r`, `2 < r < ∞` and `p⁻¹ - k / 2 ≤ r⁻¹`, injective, the second with
  dense range; `sobolevL_comp_sobolevDomainInclusionL`, the square
  `D_l ∘ i = j ∘ D_h` of *The route*, on the cylinders from the square
  of `Wkp/Operator.lean` and `Wkp.inclusionL`.
- `Regular/Sobolev/HigherOrder/Regularity.lean`:
  `x.mem_range_sobolevDomainInclusionL_of_sobolevL_mem`, the regularity
  hypothesis of *The route*, for `κ` admissible. On the cylinders, for
  `p = r` by `Wkp.mem_range_firstOrderL_of_jetOperator_mem`; for `p = 2 < r`
  first `IsAdmissibleWeight.exists_mem_H1_of_weightedOperatorL_mem`, an
  element of `W1p F r` whose image lies also in `L²` is in `H¹`, the
  inhomogeneous form of `exists_mem_H1_of_weightedOperatorL_eq_zero`
  (`Regular/Sobolev/Weighted/KernelRegularity.lean`): the image is in
  the closed range of the `H¹` operator, since by
  `weightedAnnihilatorEquiv` (`Weighted/Cokernel.lean`)
  it is killed by every `L²` annihilator, and the difference of the two preimages is a
  solution of the homogeneous equation in `W^{1,2}_loc` whose window
  norms tend to zero, so it decays exponentially
  (`WeightedDecay.lean`) and lies in both spaces; this lemma sits in
  `HigherOrder/H1.lean`. On the spheres, Tau Ceti's
  `exists_chartValuesL_eq_of_chartValuesL_sobolevL_eq`
  (`CauchyRiemann/HigherOrder/Regularity.lean`). The finite term is of
  the regularity of every order by `FiniteTerm.lean`.
- `Regular/Sobolev/HigherOrder/Comparison.lean`, the main theorems, for
  `κ` admissible, `hΦ`, `2 ≤ p < ∞`, `2 < (k + 1) p`:
  - `x.surjective_sobolevSuccL_iff`: for `r` as in *Weights and
    exponents*,
    `Function.Surjective (x.sobolevSuccL w Φ hf hΦ 𝒜 κ p k) ↔
    Function.Surjective (x.sobolevL w Φ hf 𝒜 κ r)`, from
    `LinearMap.comap_range_eq_range_of_regularity` and
    `IsFredholm.range_sup_range_eq_top`;
  - `x.map_ker_sobolevSuccL_eq`: `(ker (x.sobolevSuccL …)).map
    x.sobolevDomainInclusionL = ker (x.sobolevL … r)` for every such
    `r`, from `LinearMap.map_ker_eq_ker_of_regularity`. Two realizations
    of indices `k ≥ 1` at `p` and `p'` map onto the kernel of `sobolevL` at any
    common `r ≥ max p p'` with `2 < r`, and one of index `0` at `p > 2`
    maps onto that at `r = p`, as does the one of index `1` at `p`; so,
    read as sections, all the kernels are one space, whose sections are
    smooth by `Regularity.lean` of the order-one design;
  - `Floer.thickenedModuli.mk_mem_regLocus_iff_surjective_sobolevSuccL`
    (`hx : x.IsStable`):
    `mk x hx ∈ regLocus σ p q β h 𝔰 A ↔ Subsingleton (CategoryTheory.Aut x) ∧
    ∃ w, Function.Surjective (x.sobolevSuccL w Φ hf hΦ 𝒜 κ p k)`, by
    `mk_mem_regLocus_iff_surjective_sobolevL` at `r` and
    `surjective_sobolevSuccL_iff`. This is the theorem that #33739 asks
    for.

When it lands, the `ERRATA.md` entry *Regular loci of thickened Floer
trajectories ask for smooth decaying variations* changes: the library
then compares its condition with weighted `W^{k,p}` to weighted
`W^{k-1,p}` for every `k ≥ 1`, `2 ≤ p < ∞`, `k p > 2`, for frames with
bounded derivatives of the coefficients, which covers the source's
weighted `W^{k,2}` for `k ≥ 2`; the independence of `(k, p)` in that
range is proved; what stays unstated is the unweighted condition and
`1 < p < 2`.

Issues of the comparison at every order, in build order:

1. `Analysis/Sobolev/Cylinder/Wkp/Basic.lean`. Needs nothing new.
2. `Wkp/Embedding.lean`. Waits for 1.
3. `Wkp/Estimate.lean`: the window estimate, then the lifting. Waits
   for 1.
4. `Wkp/Operator.lean`. Waits for 1.
5. `HigherOrder/EndBound.lean`. Needs nothing new.
6. `HigherOrder/Frame.lean`. Waits for 5.
7. `HigherOrder/FiniteTerm.lean`. Waits for 1.
8. A refactor that moves `Exponent/AdjointDecay.lean`,
   `Exponent/Cokernel.lean` and `Exponent/Kernel/Regularity.lean` of
   `Floer/Cohomology/Gluing/Linear/` under `Regular/Sobolev/`, keeping
   their namespace `Floer.ThickenedTrajectory.IsAdmissibleWeight`, with
   the uses and `design/hamiltonian-floer-cohomology.md`. They import
   nothing under `Floer/Cohomology/`. Needs nothing new.
9. `HigherOrder/H1.lean`. Waits for 8.
10. `HigherOrder/Realization.lean`. Waits for 2, 4, 6 and 7.
11. `HigherOrder/Regularity.lean`. Waits for 3, 9 and 10.
12. `HigherOrder/Comparison.lean`, with the change of the `ERRATA.md`
    entry. Waits for 11.

The sizes are a few hundred lines each; 3 and 10 are the largest, and
3 may be split into the estimate and the lifting.

#### Decay of the cylinder maps at the ends (`Sobolev/EndDecay.lean`)

The convergence of the cylinder frames at the ends (`Frame/Exists.lean`,
above) reads each end in the periodic charts of `HalfCylinder.lean`,
below, and uses only the `C¹` convergence of `u` in them. This
subsection plans the exponential decay of `∂ₛu` and its first
derivatives at the ends of each cylinder of a thickened trajectory `x`,
uniformly in `t`, to first and to second order, in the extended charts
`extChartAt I (γ t₀)` at the points of the orbit `γ` of the end, the
charts of `Floer.TendstoLoopC1` (`Limit/LoopC1Dist.lean`).

**What exists, and what is missing.**

- Tau Ceti's exponential `C¹` convergence on a manifold,
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`
  (`Floer/ExponentialDecay/Manifold.lean`), takes one partial
  diffeomorphism `φ` into `V`, symplectic on a compact set `B` that holds
  every loop of the end. Such a `φ` exists around an embedded orbit, but
  an orbit of a time-dependent Hamiltonian may cross itself, and then no
  single chart need contain a neighbourhood of it: on a surface, a
  neighbourhood of a loop with several crossings can have genus. The other
  users of that theorem in Tau Ceti (`Plane/ExponentialDecay/Manifold.lean`,
  `PairOfPants/End/ExponentialDecay/Manifold.lean`,
  `Cap/Asymptotic/Area.lean`) take the chart as a hypothesis too. The
  vector-space form,
  `TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`
  (`Floer/ExponentialDecay.lean`), allows a structure `J'` and a Hamiltonian
  `H'` that depend on `t`, for a constant form on `V`; this design reaches it
  through a `1`-periodic family of Darboux charts centred on the orbit, so
  that every nondegenerate orbit is covered, embedded or not.
- Tau Ceti bounds the map and its first derivative only. For the second
  derivatives it has the differentiated equation
  (`TauCeti.fderiv_fderiv_apply_add_eq_of_forall_fderiv_add_eq`), the
  interior `W^{2,p}` bound `TauCeti.exists_eLpNorm_fderiv_fderiv_apply_le`,
  whose constant depends on bounds of the solution and is not linear in it,
  the interior `Lᵖ` estimate
  `TauCeti.exists_eLpNorm_fderiv_le_of_norm_sub_I_smul_le`, which is linear
  (`‖Du‖_{Lᵖ(K)} ≤ C (‖(∂ₛu + J ∂ₜu)/2 + B u‖_{Lᵖ(U)} + ‖u‖_{Lᵖ(U)})` for
  `J` within `δ` of `i` and `‖B‖ ≤ M`), and Morrey's inequality on balls
  (`TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt`). The linear estimate is
  applied to `ξ = ∂ₛv` and to its derivatives, as below.
- The hypotheses on the ends hold for thickened trajectories with the
  lemmas of the library: the structure and the Hamiltonian of the flow line
  are those of the vertex near the ends
  (`PreTrajectory.eventually_J_curve_eq_atTop`,
  `PreTrajectory.eventually_flowLineHamiltonian_eq_atTop`, from
  `JHSimplex.eventually_J_eq_vertexJ_of_tendsto`); the perturbation terms
  vanish there (`ThickeningDatum.eventually_cylinderPerturbation_eq_zero_atTop`
  and `_atBot`, `Thickening/Perturbation.lean`), so that the thickened
  operator is the Floer operator
  (`TrajectoryDomain.cylinderOperatorOfTerms_of_forall_eq_zero`); the map is
  smooth and of period one (`PreTrajectory.contMDiff_cylinder`,
  `PreTrajectory.cylinderMap_add_one`) and converges to the orbit
  (`PreTrajectory.tendsto_cylinderMap_atTop`); the structure of the vertex
  is compatible with `ω` (`JHSimplex.compatible_vertexJ`), its Hamiltonian
  smooth and periodic (`JHSimplex.contMDiff_uncurry_vertexH`,
  `JHSimplex.periodic_vertexH`), and its orbits nondegenerate
  (`JHSimplex.nondegenerate`). Only Floer's equation for the data of the
  vertex near the ends is missing: `Limit/TrajectoryEnds.lean` proves it for
  a `Trajectory`, which a thickened trajectory with `A ≠ ∅` is not. Finite
  energy needs no lemma of its own:
  `Floer.integrableOn_floerEnergyDensity_Ici_prod_Icc` and its version at
  `-∞` (`Limit/EndEnergy.lean`) take only a map that solves Floer's
  equation near the end and converges to an orbit, so they apply to these
  ends as they stand.
- The linear decay of `Floer/ExponentialDecay/Linear.lean` is not used:
  `ξ = ∂ₛv` decays pointwise already by Tau Ceti's theorem, and only its
  derivatives are new.

**Choices.**

- **Periodic Darboux charts.** Along a `1`-periodic loop `γ` with a
  `1`-periodic loop `Φ` of symplectic frames `F → T_{γ t}M`, for the form
  `Im ⟪·, ·⟫` of a complex inner product space `F`, there is a smooth map
  `κ : ℝ × F → M`, of period one in `t`, with `κ (t, 0) = γ t`, derivative
  `Φ t` at `0` in `y`, and each `κ t` a symplectic embedding of a ball
  `ball 0 ρ`, with `ρ` independent of `t`. The loop need not be embedded.
- **The end read in these charts.** Taking `Φ` unitary for the structure
  `J` of the vertex, `v (s, t) = (κ t)⁻¹ (u (s, t))` solves, for `s` large,
  Floer's equation in `F` for `Im ⟪·, ·⟫`, the structures
  `J'_t = (κ t)^* J`, with `J'_t 0 = i`, and the Hamiltonian
  `H'_t = H_t ∘ κ t - K_t`. Here `K_t` is the primitive vanishing at `0`
  of the closed one-form `ι_{Y_t} ω₀` on the ball, for the field
  `Y_t = (d κ t)⁻¹ ∂ₜκ`, which is symplectic since every `κ t` pulls `ω` back
  to `ω₀`; `K_t (y) = ∫₀¹ ω₀ (Y_t (r y), y) dr`. The orbit becomes the
  stationary point `0`, nondegenerate since its return map is conjugate by
  `Φ 0` to that of `γ`.
- **Second order by the linear estimate.** Bounds on `D²v` come from the
  equation that `ξ = ∂ₛv` solves, of the form
  `∂ₛξ + J'(t, v) ∂ₜξ + B ξ = 0` with `B` bounded, through the linear
  interior estimate on unit boxes, applied to `ξ` and then to its first
  derivatives, and Morrey's inequality for `p = 4`. The right-hand sides
  are linear in `ξ` and `Dξ`, so the rate of the first-order decay is
  kept.
- **Pointwise decay.** A transport of the frames along the lines of fixed
  `t` would need only that `sup_t |∂ₛu|` and `sup_t |∂ₜ∂ₛu|` be
  integrable in `s`, but the pointwise bound costs one more application
  of the same estimate and is what #26237 asks, so it is the statement.
- **General theorems first.** The chart family is symplectic geometry,
  and the decay of a Floer half-cylinder at a nondegenerate orbit,
  to second order, is a theorem about Floer's equation on a closed
  manifold; only the last file mentions thickened trajectories.

**Files.**

- `SymplecticGeometry/Geometry/Symplectic/Darboux/Loop.lean`:
  `TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq`.
  For `ω` closed on a boundaryless, Hausdorff, σ-compact `M`,
  `ω₀ : TauCeti.SymplecticForm F` on a finite-dimensional real normed space
  `F`, a smooth
  `1`-periodic `γ : ℝ → M` and `Φ : ℝ → F →L[ℝ] E`, smooth into the tangent
  bundle on each vector, `1`-periodic, invertible and carrying
  `ω₀` to `ω` at `γ t`: there are `ρ > 0` and `κ : ℝ × F → M`, smooth
  on `univ ×ˢ ball 0 ρ`, with `κ (t + 1, y) = κ (t, y)`, `κ (t, 0) = γ t`,
  `mfderiv` of `κ t` at `0` equal to `Φ t`, `κ t` injective on `ball 0 ρ`
  with open image, and `κ t` a symplectic map from `ω₀.constSmooth` to `ω`
  on the ball (`IsSymplecticMapOn`). Route: a periodic family `κ⁰ t` with the
  right value and derivative at `0`, built from the exponential map of a
  smooth Riemannian metric as in `exists_contMDiff_tangentBundle_curves`
  (`Geometry/Manifold/VectorBundle/Tangent/CurveFamily.lean`), injective on
  a common ball by the inverse function theorem and compactness of a
  period; the forms `σ_t = (κ⁰ t)^* ω` equal `ω₀` at `0`, and the
  radial primitive `β_t` of `σ_t - ω₀` vanishes to second order there; then
  Moser's argument with the parameter `t` for the segments
  `ω₀ + s (σ_t - ω₀)`, as in the library's
  `TauCeti.SmoothTwoForm.exists_diffeotopy_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub`
  (`Moser/Family.lean`), but with periodic data on all of `ℝ` and a
  cutoff that does not depend on `t`, so that the time-one maps `χ_t` are
  periodic in `t`; they fix `0` with derivative the identity, and
  `κ t = κ⁰ t ∘ χ_t`. The module docstring credits the declaration it
  adapts. Split it again if the periodic Moser step is a pull request of
  its own.
- `SymplecticGeometry/Geometry/Symplectic/Floer/ExponentialDecay/LoopChart/Basic.lean`:
  Floer's equation read in such a family. For `κ` as above, `K_t` as in
  *Choices* (`Floer.loopChartHamiltonian I ω₀ κ`, with `loopChartHamiltonian_def`
  and the identity `ι_{Y_t} ω₀ = d K_t` on the ball), and a map `u` with
  `u (s, t) = κ (t, v (s, t))` and `v (s, t) ∈ ball 0 ρ`:
  `Floer.isComplexLinearMap_perturbedFDeriv_loopChart_iff`, `u` solves
  Floer's equation for `(J, H)` at `(s, t)` exactly when `v` solves it in
  `F` for `((κ t)^* J, H_t ∘ κ t - K_t)`; the Floer energy densities agree;
  and a `1`-periodic orbit `y` of `H' = H ∘ κ - K` in the ball is carried to
  the orbit `t ↦ κ (t, y t)` of `H`, with conjugate linearized return maps.
  Proof: the chain rule `∂ₜu = dκ_t (∂ₜv + Y_t (v))`, and
  `(κ t)^* X_{H_t} = X_{H_t ∘ κ t}` since `κ t` is symplectic, with Tau Ceti's
  sign `ι_X ω = dH`.
- `SymplecticGeometry/Geometry/Symplectic/Floer/ExponentialDecay/SecondOrder.lean`:
  `Floer.exists_norm_fderiv_fderiv_le_exp_of_floer`. Let `F` be a
  finite-dimensional complex inner product space, `J' : ℝ → F →
  AlmostComplexStructure F` and `X' : ℝ × F → F` of class `C³` on
  `univ ×ˢ ball 0 r` and `1`-periodic in `t`, with `J' t 0 = i`. Let `v` be
  smooth on `Ioi a ×ˢ univ`, `1`-periodic in `t`, solving `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0`, and with
  `‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (-(κ * s))`. Then there is
  `C'` with `‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤ C' * Real.exp (-(κ * s))`
  for `s ≥ a + 1` and all `t`. Route, on the boxes
  `(s - 1, s + 1) × (t - 1, t + 1)` read in `ℂ` by
  `Complex.equivRealProdCLM`: by the differentiated equation, `ξ = ∂ₛv`
  solves `∂ₛξ + J'(t, v) ∂ₜξ + B ξ = 0`, with `B` built from `DJ'`, `DX'`
  and `dv`, bounded; for `s` large `J'(t, v)` is within the `δ` of the
  linear estimate of `i`, since `v → 0`, so
  `‖Dξ‖_{Lᵖ}` on the inner box is at most `C ‖ξ‖_{Lᵖ}` on the outer one,
  hence at most `C e^{-κ s}`. Each first derivative `ζ = ∂ₑξ` solves the
  same equation plus terms `(∂ₑJ') ∂ₜξ` and `(∂ₑB) ξ`; the first is bounded
  by `‖dv‖ ‖Dξ‖`, the second by `‖ξ‖_∞` times `D²v`, whose `L⁴` norm on the
  boxes is bounded by `TauCeti.exists_eLpNorm_fderiv_fderiv_apply_le`. So
  `‖D²ξ‖_{L⁴} ≤ C e^{-κ s}`, and Morrey's inequality on balls bounds the
  oscillation of `Dξ`, which with its `L⁴` bound gives
  `|Dξ| ≤ C e^{-κ s}`: these are `∂ₛ∂ₛv` and `∂ₜ∂ₛv`. The remaining
  `∂ₜ∂ₜv` is the derivative in `t` of `∂ₜv = X'(t, v) + J'(t, v) ξ`, and
  `X'(t, 0) = 0` follows from the hypotheses by letting `s → ∞`. Credit
  [McDuffSalamon2012], Appendix B.4, for the bootstrapping.
- `SymplecticGeometry/Geometry/Symplectic/Floer/ExponentialDecay/HalfCylinder.lean`:
  `Floer.exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atTop`
  and `_atBot`. Under the hypotheses of
  `Floer.tendstoLoopC1_of_floer_of_tendsto_orbit_atTop`
  (`Limit/EndConvergence.lean`), with `J₀` compatible with `ω` and the orbit
  `γ` a nondegenerate fixed point of the return map: for every `t₀` there
  are `ρ > 0`, `κ > 0` and `C` such that, with `φ = extChartAt I (γ t₀)`,
  for `s` large and `t ∈ Icc (t₀ - ρ) (t₀ + ρ)`, `u (s, t)` lies in the
  source of `φ` and
  `loopC1Dist φ u γ s t + ‖fderiv ℝ (fderiv ℝ (φ ∘ u)) (s, t) -
  fderiv ℝ (fderiv ℝ (fun z ↦ φ (γ z.2))) (s, t)‖ ≤ C * Real.exp (-(κ * s))`,
  and the same at `-∞` with `Real.exp (κ * s)`. Proof at `+∞`: a periodic
  symplectic frame along `γ` (Tau Ceti's
  `TauCeti.SmoothTwoForm.exists_frame_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt`,
  `Floer/CovariantLinearization/UnitaryFrame.lean`), made unitary for `J₀`
  pointwise by `TauCeti.SymplecticForm.exists_unitaryFrame`
  (`Floer/Sobolev/UnitaryFrame.lean`),
  which keeps it symplectic; `Darboux/Loop.lean` for it; `LoopChart/Basic.lean`
  to read `u` as `v` in `F`, for `s` large by the convergence of the loops;
  Tau Ceti's vector-space theorem for `v` on a small closed ball `K`, where
  the only orbit of `H'` is `0` because `γ` is isolated, being
  nondegenerate, and the energy is finite by
  `Floer.integrableOn_floerEnergyDensity_Ici_prod_Icc`; then
  `SecondOrder.lean`. The bounds pass to `φ` through the smooth map
  `T (t, y) = φ (κ (t, y))`, since `φ ∘ u = T (t, v)` and `φ ∘ γ = T (t, 0)`:
  the chain rule bounds each difference by `C (‖v‖ + ‖dv‖ + ‖D²v‖)`. At
  `-∞`, the reflection `(s, t) ↦ (-s, -t)` carries Floer cylinders for
  `(J₀, H_t)` to Floer cylinders for `(J₀, -H_{-t})` and `γ` to
  `t ↦ γ (-t)`, again a nondegenerate orbit. Cite [Salamon1999],
  Lecture 2, for the exponential decay, and say that the citation was not
  checked, since no copy of the lectures that is legally free to read was
  found.
- `SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Thickening/Regular/Sobolev/EndDecay.lean`:
  `ThickenedTrajectory.eventually_isComplexLinearMap_perturbedMFDeriv_atTop`
  and `_atBot`, Floer's equation for the data of the vertex of each end
  near that end, from `cylinderOperatorOfTerms_eq_zero` and the lemmas
  listed above, as `Limit/TrajectoryEnds.lean` does for trajectories; and
  `ThickenedTrajectory.exists_pos_eventually_loopC1Dist_add_norm_fderiv_fderiv_sub_le_exp_atTop`
  and `_atBot`, the statements of `HalfCylinder.lean` for
  `x.cylinderMap i` and the orbit `(x.orbit i.succ).2.val` at `+∞`,
  `(x.orbit i.castSucc).2.val` at `-∞`. In particular `∂ₛ`, `∂ₛ∂ₛ` and
  `∂ₜ∂ₛ` of `φ ∘ x.cylinderMap i` are at most `C exp (-κ |s|)` near each
  end.

Issues of the decay at the ends, in build order:

1. `Darboux/Loop.lean`. Needs nothing new; split again if the periodic
   Moser step is large.
2. `Floer/ExponentialDecay/SecondOrder.lean`. Needs nothing new.
3. `Floer/ExponentialDecay/LoopChart/Basic.lean`. Waits for 1.
4. `Floer/ExponentialDecay/HalfCylinder.lean`. Waits for 1, 2 and 3.
5. `Sobolev/EndDecay.lean`. Waits for 4.

### `GromovTopology.lean`: the Gromov topology

Imports `Trajectory/` and the genus-zero spaces of *Stable curves*, and for
the thickened version `Thickening/`. It
uses nothing of holomorphic curves.

- `Floer.MarkedTrajectory σ γx γy β r`: a stable trajectory with `r ≥ 1` extra
  points on $C^\circ$, distinct and off the nodes, making the domain with
  $x^\pm$ a stable curve. It extends `Floer.MarkedPreTrajectory`, which is
  in `Trajectory/Marked.lean` with `Floer.MarkedPreTrajectory.toCurve`, the
  fibre of $\overline{\mathcal C}_{0,2+r}\to\overline{\mathcal M}_{0,2+r}$
  that the domain is, unique since stable genus-zero curves have no
  automorphisms (from *Stable curves*).
- `Floer.MarkedPreTrajectory.graph : TopologicalSpace.NonemptyCompacts (𝒵 × X)`,
  with `𝒵` the universal curve $\overline{\mathcal C}_{0,2+r}$: the closure
  of $\{(z,w(z))\}$, which is the graph of `4YYDM` together with the loops
  $L_i$ over the points $y_i$; with `mem_graph_iff` and
  `isCompact_graph`, all in `Trajectory/Marked.lean`.
- `Floer.markedModuli σ γx γy β r`, the classes of marked trajectories (an
  abbreviation for `CategoryTheory.Groupoid.IsoClasses`), and
  `Floer.markedModuli.graph_injective` (a class is determined by its
  graph). Its topology is induced by `graph` from the Vietoris topology of
  `NonemptyCompacts`, so it needs no metric;
  `Floer.markedModuli.nhds_eq_hausdorff` shows that for any metrics on
  `𝒵` and `X` it is the topology of the Hausdorff distance of graphs, by
  `IsCompact.nhds_hausdorff_eq_nhds_vietoris`. This is the statement of
  `4YYDM` that the topology does not depend on the metrics.
- `Floer.forgetMarks r : markedModuli σ γx γy β r → trajectoryModuli σ γx γy β`
  (the plan's $f_r$) and the instance
  `TopologicalSpace (trajectoryModuli σ γx γy β) := ⨆ r, coinduced (forgetMarks r) _`,
  with `Floer.isOpen_trajectoryModuli_iff` (open exactly when every
  preimage is, from `isOpen_iSup_iff`) and `continuous_forgetMarks`. Its
  docstring carries the milestone line of `96N76`.
- The same for thickened trajectories, in `Thickening/GromovTopology.lean`.
  A marked thickened trajectory `x` (`Floer.MarkedThickenedTrajectory`)
  is a stable thickened trajectory with marks `marks` of its whole domain
  by `Fin 2 ⊕ Fin r'`, making it a marked pre-trajectory, and a map
  `pos : (Σ α : A, Fin (r α)) → Fin r'` with `marks_point_inr_pos`: the
  extra mark `k` of `marking α`, carried into the domain by `segmentIncl`,
  is the extra mark `pos ⟨α, k⟩` of the domain. The graph of a class must
  record more than a compact set, since the compact set does not see `pos`.
  So the graph is a pair:
  - `pos`, a finite datum with the discrete topology;
  - the compact set `graph x : NonemptyCompacts (𝒵 × X × E_A)`, the graph
    of the marked pre-trajectory times the point `e`, with `coe_graph`
    and `mem_graph_iff`.

  An isomorphism keeps both: the compact set as for marked trajectories
  and by `KeepsThickening` for `e`; and `pos`, since by
  `KeepsThickening.domainIso_segmentIncl_marking_point_inr` and
  `marks_point_inr_pos` it carries the mark `pos_x ⟨α, k⟩` of `x` to the
  mark `pos_y ⟨α, k⟩` of `y`, while by `KeepsExtraMarks` it carries it to
  the mark `pos_x ⟨α, k⟩` of `y`, and `Marking.point_injective` gives
  `pos_x = pos_y`. The compact set alone does not suffice: if `r α ≥ 2`
  and `ρ (γ α) (e α) = e α` for some
  `γ : (β : A) → Equiv.Perm (Fin (r β))` that is the identity away from
  `α` and not at `α`, as for `e α = 0`, then the thickened trajectory
  `γ • x` of `Thickening/Action.lean` (`smul_toPreTrajectory`, `smul_e`,
  `smul_marking`), with the same `marks`, has the same compact set. Its
  `pos` is that of `x` composed with the relabelling by `γ α`, which
  differs from it, since `pos` is injective on the labels of one datum.
  So it is not isomorphic to `x`. The punctures `start α` and `stop α`
  are not recorded directly: a puncture is not a locally constant datum
  near a more broken trajectory, and the orbits at the punctures, which
  `orbit_start` and `orbit_stop` fix, need not be distinct, since nothing
  in the library rules out a perturbed cylinder between two equal orbits.
  `pos` determines them, as below.

  **A class is determined by its graph**, for Hausdorff `M`
  (`markedThickenedModuli.graph_injective`). Let `x` and `y` have the same
  pair. Then `MarkedPreTrajectory.exists_markedDomainIso_of_graph_eq`
  gives an isomorphism `ι` of their marked pre-trajectories that keeps the
  label of each mark, and the data are recovered in this order:
  - `start` and `stop`. The marked segment of `α` is stable
    (`ThickenedTrajectory.isStable_markedSegment`), and its marks `inl` sit
    only on its end cylinders (`segmentMarking`). So each cylinder `i` with
    `start α ≤ i < stop α` carries an extra mark of `marking α`, or has a
    tree of the segment attached to it whose leaves carry such marks. By
    `marks_point_inr_pos` these are the domain marks `inr (pos ⟨α, k⟩)`.
    So `start α ≤ i < stop α` holds exactly when the mark
    `inr (pos ⟨α, k⟩)` lies on a component attached to `i`
    (`attachedIndex`) for some `k`: the lemma
    `MarkedThickenedTrajectory.start_le_and_lt_stop_iff`. Then `start α`
    is the least such cylinder and `stop α` is one more than the greatest.
    `ι` carries the marks of `x` to those of `y` label by label and
    keeps the index of the cylinder to which a component is attached
    (`TrajectoryDomain.attachedIndex_vertexEquiv`), so `x` and `y`
    have the same `start` and `stop`;
  - `marking α`. By `marks_point_inr_pos`, the mark `inr k` of
    `marking α`, carried into the domain, is the mark `pos ⟨α, k⟩` of the
    domain. `x` and `y` have the same `pos`, and `ι` keeps the label
    `pos ⟨α, k⟩`, so `ι` satisfies
    `KeepsThickening.domainIso_segmentIncl_marking_point_inr`; the labels
    `inl` need nothing more;
  - `e`, the factor `E_A` of the compact set;
  - `b α` and `φ α`, which `Iso` does not ask to keep. They are determined
    by the marked segment (`Iso.sigma_mk_b_trans_φ`).

  So `ι` keeps `start`, `stop`, `e` and each `marking α`, and is an
  isomorphism of marked thickened trajectories. The topology on
  `markedThickenedModuli σ p q β h 𝔰 A r'` is induced by the class's pair,
  with `isInducing_graph`, `continuous_graph` and `isEmbedding_graph`. The
  topology on `thickenedModuli σ p q β h 𝔰 A` is the supremum over `r'` of
  the topologies coinduced by `thickenedModuli.forgetMarks`, as on
  `trajectoryModuli`. The atlas maps change `pos` only through finite
  maps: `act γ` composes it with the relabelling by `γ`, and
  `footprintMap` restricts it to the smaller set of data. So
  `continuous_act`, `continuous_kuranishi` and `continuous_footprintMap`,
  which `ImplicitAtlas.Core` asks for, reduce
  to the compact sets; the last two are in `Atlas.lean`, with the maps.
  Part of `96N76`.

Issues: one for marked trajectories, graphs and the metric independence;
one for the topology on `trajectoryModuli`; one for the thickened version
and continuity of the atlas maps.

### `Hausdorff.lean`: Hausdorff, countable base, sequences

Imports `GromovTopology.lean`. Nothing in these arguments needs the Floer
equation: continuity of `w` and finiteness of automorphisms suffice. So
the issue may first prove them for an abstract space of stable maps with a
continuous `w` and a graph map, and then apply it twice (to `trajectoryModuli` and to
`thickenedModuli`), which avoids proving each step twice.

- `Floer.isOpenMap_forgetMarks`;
- `Floer.trajectoryModuli.secondCountableTopology` (instance);
- `Floer.tendsto_nhds_iff_exists_marks`: for `(x, P)` in `markedModuli`, a
  sequence `x_ν` tends to `x` exactly when for large `ν` there are marks
  `P_ν` with `(x_ν, P_ν) → (x, P)`;
- `Floer.trajectoryModuli.t2Space` (instance), in `Separation.lean`, which
  imports `TwoMarkings.lean`;
- `Floer.thickenedModuli.isOpenMap_forgetMarks`, `.secondCountableTopology`,
  `.tendsto_nhds_iff_exists_marks`, in `Thickening/Hausdorff.lean`, and
  `.t2Space`.

Together these are `F4NH9`; the docstring of `t2Space` carries its
milestone line, and those of the other theorems say which clause they
state. Issues: one for openness and the countable base; one for the
sequential criterion and Hausdorffness; one for the thickened version.

### `Limit/`: the analysis of sequences of trajectories

Tau Ceti treats one cylinder with data independent of $s$ outside a
window, and broken limits only for weakly exact $\omega$. The compactness
theorem needs data that vary along a broken flow line on a simplex, trees
of spheres for any closed $M$, and both together. These steps get a folder
of their own, so that `Compactness.lean` holds only the statements of
`P9E7N`:

- `Limit/Energy.lean`: `Floer.Trajectory.energy` (the sum of the Floer
  energies of the cylinders, through `TauCeti.SmoothTwoForm.floerEnergyDensity`,
  and the areas of the spheres), `energy_nonneg`, and the identity
  `energy = a(β) + ∫ H_n(γy) - ∫ H_0(γx) - ∫ curvature`, with `a(β)` the
  area `CylinderClass.area` of `β` and the curvature of
  $K=H_{\ell(s)}dt$ equal to $\partial_s(H_{\ell(s)})$ and bounded by
  $c(\sigma)$ since `simplexFlowField` has $\int|\dot\ell_j|\,ds\le1$ in
  each coordinate along a flow line. Uses the one-cylinder identity at
  classes of cylinders,
  `IsNondegenerate.integral_floerEnergyDensity_eq_area_ofAsymptotic`
  (`Limit/CylinderClassEnergy.lean`), on each cylinder, and the additivity
  of `CylinderClass.area` along `CylinderClass.chain` (`area_chain`) and
  under the spherical classes (`area_vadd`) for `β`.
- `Limit/Bubbling.lean`: the sphere trees of the limit, for any closed
  $M$, starting from Tau Ceti's bubble tree at each bubbling point
  (`IsNondegenerate.exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball`,
  with the parametric quanta of `Rescaling/Concentration.lean` for data
  that move with $\ell(s)$) and its spheres closed up by
  `IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint`. It adds
  only what that tree does not record: which levels are ghosts and how
  they are contracted or kept as stable components; that no energy is
  lost in the necks between consecutive levels and that each level is
  attached at its bubbling point, from `Compactness/Neck.lean` and
  `Compactness/Attachment.lean`; the assembly of the tree into a
  `TrajectoryDomain` with $w$ converging in the graph sense of
  `GromovTopology.lean`; and the $s$-dependent data along a broken flow
  line, through Gromov's graph construction of `Floer/Graph/`.

  Each sphere component of `x ν` is read through a Möbius map `g ν a`
  that sends `∞` to its node toward its parent (toward its cylinder, for
  a root of the forest). What is left free is a dilation `z ↦ λ z`, and
  it is taken large enough for two conditions at once: the energy of the
  component on the unit disc of the chart at `∞` is below half the energy
  quantum, so that `∞` does not bubble; and the nodes toward all the
  children of the component, read through `(g ν a).symm`, lie in the
  open unit disc of the affine chart. Both hold for every large enough
  `λ`, since a component has finitely many children and none of them is
  at its node toward the parent. So the limit `ζ a b` of the point of a
  child `b` on `a` is never `∞`, and every child is placed in the tree of
  the limit of `a` in the affine chart (`Merge.lean`): children that come
  together at a point, or that fall into a neck, hang under the constant
  levels of a tree of rescaled differences, and the root of such a tree
  meets the rest of the component at its own point `∞`, which is the
  side of the parent, as the mark of a tree requires. The children are
  not gathered by rescaled differences about the node toward the parent,
  read in the chart at `∞`: the root of such a tree would face the body
  of the component and its leaf `0` the parent, the two exchanged, and
  the marked domains of the sequence would in general not converge to
  the marked domain of the resulting tree (four flags split as
  {parent, `C`} | {`A`, `B`} in the limit, as {parent, `A`} | {`B`, `C`}
  in such a tree, for children at `n`, `n²`, `n³` on a constant
  component).
- `Limit/Breaking.lean`: the broken limit along a sequence of broken flow
  lines on $\Delta^n$: levels at regular action values and their necks,
  from Tau Ceti's `Floer/Breaking/Manifold.lean` (the limit along a neck),
  `Trajectory/Compactness/Breaking.lean`, `BrokenLimit.lean` and
  `JunctionOrbit.lean`, extended from weakly exact
  $\omega$ to the case where bubbles carry away area, using the energy
  quantum of `Limit/Bubbling.lean`.

Issues: these are the largest steps of the part. Each file gets one issue
to be split again when it is taken up, after a survey of Tau Ceti's
`Floer/Trajectory/Compactness/` and `Floer/Compactness/` at the commit
then pinned.

### `Compactness.lean`: the statements of `P9E7N`

Imports `Hausdorff.lean`, `Limit/`, and `Module.lean`, the files under
`Stratum/` and `Basic.lean` of *Flow category diagrams*.

- `Floer.Trajectory.energy_le`:
  $0\le E\le a(\beta)+\int_0^1H_n(\gamma_y)-\int_0^1H_0(\gamma_x)+c(\sigma)$
  for every trajectory, with $a(\beta)$ the area `CylinderClass.area` of `β`
  and `Floer.JHSimplex.variation σ` the plan's $c(\sigma)$
  (defined in `Simplex/Basic.lean` as the sum over $j$ of the maxima of
  $|\partial H/\partial x_j|$).
- `Floer.exists_subseq_eq_tendsto`: for $q_\nu$ with $a(q_\nu)$ bounded above
  and $x_\nu\in\overline{\mathcal M}(\sigma,p,q_\nu)$, a subsequence has all
  $q_\nu$ equal to one $q$ and converges in `cappedTrajectoryModuli σ p q`.
- `Floer.trajectoryModuli.compactSpace` (instance), from the previous
  theorem and second countability (`Hausdorff.lean`), which make
  sequential compactness enough.
- `Floer.finite_setOfPred_nonempty_action_le`: only finitely many $q$ of
  action at most a given bound have a nonempty space. It follows from
  `exists_subseq_eq_tendsto`: infinitely many such $q$ would give a sequence
  of trajectories with pairwise distinct $q_\nu$ and no subsequence with
  constant $q_\nu$. The energy bound alone does not give it, since the
  areas of $\pi$ may accumulate.
- `Floer.finite_strata`: the strata of *Flow category diagrams*, taken for
  the support of the triples with nonempty `trajectoryModuli`, are finite
  for every triple; from the previous theorem applied at each vertex of
  each face.

These are `P9E7N`; the milestone line is on `compactSpace`, and the others
name their clause. One issue for the energy bound, one for convergence and
compactness, one for the two finiteness statements.

## Build order and dependencies

`Simplex/Basic.lean` and `Orbit.lean` can start at once, and `Generators.lean`
follows them and `Module.lean` of *Flow category diagrams*. `Trajectory/`
waits for `Generators.lean` and for the genus-zero curves of *Stable
curves*; `Thickening/` follows it and also waits for
`Stratum/AtlasIndex.lean` of *Flow category diagrams*, not for its
`ImplicitAtlas/`, and for its two refactors; `GromovTopology.lean` and
`Hausdorff.lean` follow `Trajectory/`, and their thickened versions
`Thickening/`; `Limit/Energy.lean` needs only `Trajectory/`, and
`Limit/Bubbling.lean` and `Limit/Breaking.lean` follow it; `Compactness.lean` comes last and also
needs `Module.lean`, the files under `Stratum/` and `Basic.lean` of *Flow
category diagrams*. `Thickening/Regular/` follows `Thickening/` and the
refactor of *Gromov–Witten atlas* that its first issue makes. Of
*Gromov–Witten atlas* the part uses only the merged curve charts that
`Thickening/` takes, and the unfoldings and `StableMap.sectionDeriv` that
`Regular/` takes.

The files of *Classes of loops and of cylinders*: `CylinderClass/Basic.lean` and
`ReferenceLoop.lean` can start at once, and `LoopCappedOrbit.lean`
follows both and `Orbit.lean`. The refactor of the merged files to the new
index waits for `LoopCappedOrbit.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli
  spaces of pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20
  (2016), §10 and Appendix C.
* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019],
  J. Amer. Math. Soc. 32 (2019), §2.
* [F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder,
  *Compactness results in symplectic field theory*][BourgeoisEliashbergHoferWysockiZehnder2003],
  Geom. Topol. 7 (2003).
* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in
  Hamiltonian dynamics on closed symplectic manifolds*][GinzburgGurel2016],
  Compos. Math. 152 (2016), §2.1 and §3.2.
