# The logarithmic integral by variation of the Gaussian variance

This follows the second derivation in [§4 of the revised argument](../paper/archive/2026-12-30/prop3/expansion.tex). The main finite-dimensional estimate is [Variance.Data.heat](../KSVacuum/VarianceTheorem.lean). The [application to a rectangular step](../KSVacuum/RectBulkReduction.lean) has a further hypothesis on the inverse map and the forward log determinant, each tested through order eight. The estimates below distinguish fixed-volume constants from those uniform in the periods.

## Domain of the smooth representative

Write $u$ for the classical stationary point in a real cube of radius $R$, $E$ for the classical action, and

\[
 H(x)=2\int_0^1(1-t)D^2 E(u+tx)\,dt,\qquad w(x)=H(x)^{1/2}x.
\]

[The pencil](../KSVacuum/MorsePencil.lean) stays invertible throughout both compact resolvent integrals. [Differentiation of the resolvents](../KSVacuum/MorseResolvent.lean) and [radial averaging](../KSVacuum/MorseRadial.lean) prove [smoothness of the forward map](../KSVacuum/MorseWell.lean). Its lower Lipschitz estimate passes to the derivative at every interior point. [Local inversion](../KSVacuum/MorseBack.lean) then gives smoothness of the selected inverse and [the reciprocal Jacobian](../KSVacuum/MorseJacobian.lean) on the required image.

[The nested radii](../KSVacuum/MorseRadii.lean) allow one smooth radial cutoff on each real colour triple. [The cutoff](../KSVacuum/SmoothExtensionTriple.lean) is exactly the identity on a smaller neighbourhood, is equivariant under orthogonal colour rotations and sends all arguments into a cube with an interior inverse. The [smooth extension](../KSVacuum/MorseExtension.lean) agrees on a neighbourhood of every sampled point. Only equality on the region of integration enters [local_mass](../KSVacuum/RegularPartition.lean). [Bounded derivatives at fixed volume](../KSVacuum/SmoothExtensionCompact.lean) follow by reproducing the translated function near any point at a point of a compact set. This property is preserved under differentiation.

[The four extended inputs](../KSVacuum/MorseComponents.lean) are independent of $z$. The first contains both the negative log of the reconstructed Haar density and $+\log|\det Dw|$ evaluated at the inverse point. The other three orders use just the corresponding [lower terms of the action](../KSVacuum/RectBulkOrders.lean).

## The variance recursion

Lean writes `coeff U s r` for $C_{r,s}$, with $U_r=V_{r+1}$. For $r+s\le 2$ the recurrence is

\[
 2(s+1)C_{r,s+1}=\Delta C_{r,s}
   -\sum_{a+b=r,\ i+j=s}\nabla C_{a,i}\cdot\nabla C_{b,j}.
\]

Pairs are ordered. [The polynomial](../KSVacuum/VarianceEndpoints.lean) is $P(z)=\sum_{r+s\le3}z^{r+s}C_{r,s}(0)$. In particular the constant coefficient is $U_0(0)$ and the linear coefficient is $(U_1+\tfrac12\Delta U_0-\tfrac12|\nabla U_0|^2)(0)$.

Rescale the manuscript's time to $t\in[0,1]$ and set $W(t,x)=\sum_{r+s\le3}z^{r+s}t^s C_{r,s}(x)$. [Cancellation](../KSVacuum/VarianceCancellation.lean) and [factorization](../KSVacuum/VarianceResidual.lean) give

\[
 \left|\partial_t W-\tfrac z2\Delta W+\tfrac z2 |\nabla W|^2\right|\le 82D z^4,\qquad 0<z\le1.
\]

Here $D$ bounds the individual third-layer Laplacians and the remaining gradient products. [A finite $D$ exists](../KSVacuum/VarianceCompact.lean) for the smooth inputs above. To obtain a bound linear in volume, [spatial tests](../KSVacuum/LocalJetSpatial.lean) control derivative entries with exponential decay between any two labels. The [product rule](../KSVacuum/LocalJetProduct.lean) keeps one chosen label. Each Laplacian or contracted pair of gradients costs two available derivatives. [Eight derivatives suffice](../KSVacuum/LocalJetExtensive.lean) for $D\le d C$ on grids with uniform polynomial volume growth. The last sum has $d$ terms, one per scalar coordinate.

For $X$ Gaussian of covariance $z I$, set $F(t)=\mathbb E\exp(-W(t,\sqrt{1-t}\,X))$. [Differentiation on the open interval](../KSVacuum/VarianceDerivative.lean) uses an integrable majorant. [Gaussian integration by parts](../KSVacuum/VarianceTrace.lean) cancels the factor from the derivative of the square root. The [logarithmic estimate](../KSVacuum/VarianceLogarithm.lean) uses positivity, continuity at both endpoints and the mean value theorem. This proves

\[
 \left|-\log\mathbb E\exp\left(-\sum_{r=0}^3 z^r U_r(X)\right)-P(z)\right|\le 82D z^4 .
\]

## The two physical integrals

[At fixed volume](../KSVacuum/MorseFourth.lean), one constant works for all sufficiently small positive $z$ and every measurable restriction lying between the stated balls. The [regular mass](../KSVacuum/RectBulkMass.lean) uses the actual forest disintegration and a measure-preserving rearrangement of the real coordinates. [The scalar count](../KSVacuum/RectBulkExtensive.lean) is $d=6(NMT-nml)$ for the two rectangular grids. Write $Z$ for either the restricted mass or the enclosing box integral. [Both estimates](../KSVacuum/RectBulkPair.lean) give positivity and

\[
 \left|-\log Z-\left(E(u)/z-\log((\sqrt{2\pi z})^d)+P(z)\right)\right|
 \le 82D z^4+4d\exp(-a^2 z^{-1/50}/4).
\]

The increase in negative log mass on restricting to the regular set lies between zero and the last term alone. The positive width $a$ comes from the [interior margin](FiberMargin.md) and the change of coordinates.

[Mesh.chart_bulk](../KSVacuum/RectBulkReduction.lean) gives $D=dC$ and one sufficiently small spacing range for the indicated family of meshes. Its inputs include the geometry, ratio, window, tensor bounds and classical symmetry from the margin theorem. [The interaction bounds](../KSVacuum/RectBulkSpatial.lean) and [cutoff bounds](../KSVacuum/SmoothExtensionLocalized.lean) are proved. [The two chart estimates](../KSVacuum/RectBulkChart.lean) require exponential derivative bounds through order eight on the respective domains. They follow from the spatial estimates below.

## Spatial estimates for the matrix operations

[The averaged Hessian](../KSVacuum/LocalJetRadial.lean) inherits the spatial estimates with two extra derivatives of the classical potential. The proof [passes the individual directional derivatives through the parameter integral](../KSVacuum/LocalJetIntegration.lean) on the open ball. [Matrix products](../KSVacuum/LocalJetMatrixProduct.lean) keep a specified derivative label while summing the common index. [Differentiating an inverse](../KSVacuum/LocalJetMatrixDerivative.lean) inserts the differentiated matrix between two copies of the inverse with a minus sign. [MatrixTest.inverse](../KSVacuum/LocalJetMatrixInverse.lean) iterates this operation to arbitrary finite order given exponential decay of the undifferentiated inverse entries.

[The positive matrix pencil](../KSVacuum/LocalJetPencil.lean) and its [resolvents](../KSVacuum/LocalJetResolvent.lean) give estimates for derivatives of the [matrix square root](../KSVacuum/LocalJetRoot.lean). The Jacobian also contains a term from differentiating that square root against the displacement. [The inverse estimates](../KSVacuum/LocalJetInverseEntries.lean) handle this nonsymmetric matrix. [Implicit differentiation](../KSVacuum/LocalJetInverseMap.lean) then bounds the inverse chart itself.

[Jacobi's formula](../KSVacuum/LocalJetJacobi.lean) expresses the derivative of the log of the absolute determinant as a trace with one derivative distinguished. [The marked matrix trace](../KSVacuum/LocalJetMarkedTrace.lean) keeps this label during summation. The [scalar trace estimate](../KSVacuum/LocalJetTrace.lean) used for the variance recursion lives in a separate lower-level module.

[Well.chart_bounds](../KSVacuum/MorseSpatial.lean) combines these bounds. [Mesh.chart_derivatives](../KSVacuum/RectBulkDerivatives.lean) supplies the eleven classical derivative orders needed on the free ball. [The uniform conclusion](../KSVacuum/RectBulkUniformSite.lean) absorbs the exponential tail into an error of at most $C NMT z^4$, with $C$ independent of the periods. The [rooted expansion](RootedExpansion.md) gives a common decomposition of the main terms and describes the remaining steps toward iteration.
