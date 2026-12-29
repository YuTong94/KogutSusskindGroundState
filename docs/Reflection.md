# Plane transfer and reflection for the sampled measure

The main application is [RunPlan.reflects](../KSVacuum/RegularUpperTileReflects.lean). It proves [the reflection input](../KSVacuum/RegularUpperTilePressure.lean) for a straight grid with both terminal counts divisible by 32, under the scale and elliptic hypotheses there. The law is the one obtained from the physical short-time kernel. This page describes how the proof handles the time direction and the spatial directions together.

## Passing from a finite walk to the sampled law

For $a,s>0$ and $36as\le1$, [marked_limit](../KSVacuum/CoverKernelReflectTransfers.lean) computes the mass of a Borel event on the original slices as the limit of its mass on thinned finite walks. This includes the total mass. The same file proves **plane_transfers**, the three transfer representations needed for the [order of the pressures](../KSVacuum/RegularUpperPressureOrder.lean).

The [sampled plane kernel](../KSVacuum/CoverKernelReflectPlaneKernel.lean) and the spatial constructions let one mark blocks by measurable events. The proof of [trace Hölder](../KSVacuum/RegularUpperHolderBound.lean) first bounds a normalized matrix product using [complex interpolation](../KSVacuum/RegularUpperHolderInterpolation.lean). The [normalized chessboard inequality](../KSVacuum/RegularUpperChessBoard.lean) applies the one-axis estimates successively along all three axes. It bounds the marked mass divided by the partition function by a geometric mean of the corresponding repeated tests.

## From reflected blocks to failures of a physical test

A plaquette at a later level reads a finite block of the original field. [The local evaluation](../KSVacuum/RegularUpperTileInitial.lean) permits unequal initial knot words before the straight steps. [Grouping eight subtiles](../KSVacuum/RegularUpperTileGroup.lean) preserves the repeated event. The [exceptional event bound](../KSVacuum/RegularUpperTileException.lean) and [containment estimate](../KSVacuum/RegularUpperTileHole.lean) control the loss from testing only part of the block. [The rounded plans](../KSVacuum/RegularUpperTilePlan.lean) supply the required cuts for the uniform application.

For an array with unequal spacings, [Family.array_estimate](../KSVacuum/RegularUpperChessComparison.lean) compares the original law with a repeated test on a shorter torus. If $P$ bounds the probability per copy on the shorter torus, $V$ bounds the physical volume and $E$ bounds the pressure oscillation, the resulting probability is at most

$$
\left(\exp(14VE)P\right)^{\#\text{marked blocks}}.
$$

[The rectangular pressure estimates](../KSVacuum/CoverKernelRectPressure.lean) provide compact and shrinking scale versions given the microscopic seed, moment and scale budgets and tail hypotheses. The proof of **RunPlan.reflects** supplies the uniform reflection assumption used there. [The rectangular schedule](../KSVacuum/RegularUpperTileRectangle.lean) specifies the reflected first step and the straight later grids. [The repeated marks](../KSVacuum/RegularUpperTileTiled.lean) force failures at distinct plaquettes. [RunPlan.faces](../KSVacuum/RegularUpperTileActual.lean) applies the unequal-grid estimate and [ready_faces](../KSVacuum/RegularUpperTileScheduled.lean) covers both time periods. [Clock.paired](../KSVacuum/RegularUpperCompactPair.lean) uses one scalar for both unpinned traces in the compact argument.
