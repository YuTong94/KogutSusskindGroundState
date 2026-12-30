import KSVacuum.WeakMaxwellUniform

/-!
# Deriving the uniform periodic comparison directly from one physical grid step
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}
variable {r : ℕ} {u v : Uneven.AxisMap r} {E : Responses u v c} {C : ℝ}
variable (P : Mesh k N M T n m l)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
open Atlas Mesh Linearized Hessian TreeChart.Series
open Uneven.Slab.Elliptic
variable [NeZero X] [NeZero Y]
variable (s : P.GridStep g f u v X Y c B β) {α A : ℝ} (w : Window k)
    (p : 0 < α) (z : 0 ≤ A)
    (size : FitsWindow n m l (depthAt w α A (rateOf β) (matrixPrice B β) B))

include s

omit [NeZero T] [NeZero l] in
theorem cycle_grid (q : ℕ) :
    (cycleMesh P q).GridStep g f u v X Y c B β := by
  let a := s.input
  let y := a.grids
  have b : (cycleMesh P q).Successor g f X Y c B β :=
    ⟨y.east,y.north,y.time,by rw [y.count,mul_right_comm],y.child,y.parent,y.tiling⟩
  exact ⟨⟨b,a.cover,a.test,a.aspect,a.scale_bound,a.rate⟩,
    s.quotient,s.cover,s.test,s.east,s.north⟩

omit [NeZero T] [NeZero l] in
theorem child_valid (D : Responses g f c) : Valid D N M :=
  ⟨⟨_,_,_,s.input.assignment P D,s.input.exponent P⟩,X,Y,B,β,
    s.input.grids.child.east.toRepeats,s.input.grids.child.north.toRepeats,s.input.cover,
    s.input.aspect⟩

omit [NeZero T] [NeZero l] in
theorem parent_valid (E : Responses u v c) : Valid E n m :=
  ⟨⟨_,_,_,s.assignment P E,s.input.exponent P⟩,X,Y,B,β,
    s.quotient.east.toRepeats,s.quotient.north.toRepeats,s.cover,s.input.aspect⟩

attribute [local irreducible] freeRadius curvatureLimit chartRadius stationaryRate

include p z size
theorem periodic_step (D : Responses g f c) (E : Responses u v c) :
    PeriodicStep P D E (2 * |stationaryRate w α A (rateOf β) (matrixPrice B β) B 1|) := by
  refine ⟨child_valid P s D,parent_valid P s E,by positivity,?_,?_⟩
  · intro q _ F _
    let Q := cycleMesh P q
    let a := (cycle_grid P s q).input
    have bound := (cycled P q).parent.fits size
    have p₁ := a.grids.child.east.toRepeats
    have p₂ := a.grids.child.north.toRepeats
    exact ⟨Q.responseLift w α A (rateOf β) (matrixPrice B β) B D (colourField F),
      Q.response_least w p (a.exponent Q) p₁ p₂ a.cover a.aspect (a.assignment Q D)
        a.rate.positive bound z (colourField F),
      uniform_lift Q w p (a.exponent Q) p₁ p₂ a.cover a.aspect (a.assignment Q D)
        a.rate.positive bound z F⟩
  intro q _ F A sk least y
  have e := (cycle_grid P s q).linear (cycleMesh P q) y (colourField F) E A least
  rwa [imaginary_colourField _ sk] at e

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
