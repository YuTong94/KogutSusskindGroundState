import KSVacuum.RootedJetCompression
import KSVacuum.RootedJetMatrix

/-!
# The weighted circulation estimate from compressed physical curl bounds
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Mesh TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow Real
variable {k n m l r N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {φ : Vert N M T → Vert n m l}
  {L : (Edge n m l → Color) → Edge N M T → ℍ}
  {β E μ δ : ℝ} {X : Edge n m l → Color} {x y : Vert N M T}

structure CurlBound (k : ℕ) (β E : ℝ) (φ : Vert N M T → Vert n m l)
    (L : (Edge n m l → Color) → Edge N M T → ℍ) : Prop where
  large : 2 ≤ k
  nonneg : 0 ≤ E
  compress : Compression k φ
  skew : ∀ X, Skew (L X)
  curl_le : ∀ x i j δ X, 0 ≤ δ → Growing (φ x) β δ X →
    ‖curl x i j (L X)‖ ≤ curlRate k E * δ

variable (g : CurlBound k β E φ L) (p : 0 ≤ μ) (q : μ ≤ β/2/2/2)
  (u : 0 ≤ δ) (b : Growing (φ x) (8*μ) δ X)

include g
omit [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] in
theorem CurlBound.price : 0 ≤ curlRate k E :=
  Local.amp_nonneg g.nonneg (by exact_mod_cast g.large : (2:ℝ) ≤ k)

include p q u b

omit [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] in
theorem CurlBound.local_curl (a : Near r x y) (i j : Fin 3) :
    ‖curl y i j (L X)‖ ≤ curlRate k E * (δ * exp (μ * (r/(k:ℝ)+2))) :=
  g.curl_le y i j _ X (by positivity) (Compression.growth g.compress a u p q b)

omit [NeZero n] [NeZero m] [NeZero l] in
theorem CurlBound.local_colour (z : Fin 3 → ℤ) (i j : Fin 3) (h : InBox z r) :
    |colour (circulation x z i (L X)) j| ≤
      logCost * (2*r*(curlRate k E * (δ * exp (μ * (r/(k:ℝ)+2))))) := by
  have e := exponential_tangent (colourField (L X))
  rw [imaginary_colourField _ (g.skew X)] at e
  exact circulation_sharp x z i j e (fun _ a => g.local_curl p q u b a) h
    (mul_nonneg g.price (by positivity))

end KSVacuum.Haar.Forest.Rect.Linearized
