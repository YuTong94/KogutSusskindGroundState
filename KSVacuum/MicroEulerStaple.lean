import KSVacuum.MicroEulerPair
import KSVacuum.MicroHeatPotential
import KSVacuum.Rows

/-!
# The two adjacent plaquette contributions at each spatial link
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ}

abbrev Field (N M : ℕ) := SpatialEdge N M → Biquat

abbrev Path (N M : ℕ) := C(I,Field N M)

abbrev Weight (N M : ℕ) := SpatialSite N M → ℂ

abbrev Lines (N M : ℕ) := SpatialEdge N M → Line

def forward (u : Lines N M) (x : SpatialSite N M) (i : Axis) : Line :=
  u (x,i.other) * u (x + spatialStep i.other,i) * flipL (u (x + spatialStep i,i.other))

def backward (u : Lines N M) (x : SpatialSite N M) (i : Axis) : Line :=
  flipL (u (x,i.other)) * u (x,i) * u (x + spatialStep i,i.other)

def staple (ν : Weight N M) (u : Lines N M) (e : SpatialEdge N M) : Line :=
  let x := e.1 - spatialStep e.2.other
  ν e.1 • forward u e.1 e.2 + ν x • backward u x e.2

def magnetic (u v : Line) := dot v u * u - v

def acceleration (ν : Weight N M) (u w : Lines N M) (e : SpatialEdge N M) : Line :=
  magnetic (u e) (staple ν u e) - dot (w e) (w e) * u e

def staplePrice (L : ℝ) : ℝ := 8 * ‖flipL‖ * L^3

def magneticPrice (L : ℝ) : ℝ :=
  2 * (‖centerL‖ * (2 * staplePrice L * (‖flipL‖ * L))) * L + staplePrice L

def forcePrice (L : ℝ) : ℝ :=
  magneticPrice L + 2 * (‖centerL‖ * (2 * ‖flipL‖)) * L

variable {d L r S : ℝ} {u v w z : Lines N M}
  (h : ∀ e, Pair d (u e) (v e) L) (e : SpatialEdge N M)
include h

theorem staple_pair (ν : Weight N M) (a : ∀ x, ‖ν x‖ ≤ S) :
    Pair d (staple ν u e) (staple ν v e) (staplePrice L*S) := by
  let x := e.1 - spatialStep e.2.other
  have f := ((h (e.1,e.2.other)).mul (h (e.1 + spatialStep e.2.other,e.2))).mul
    ((h (e.1 + spatialStep e.2,e.2.other)).linear flipL)
  have b := (((h (x,e.2.other)).linear flipL).mul (h (x,e.2))).mul
    (h (x + spatialStep e.2,e.2.other))
  convert (f.smul (a e.1)).add (b.smul (a x)) using 1 <;> try rfl
  unfold staplePrice
  ring

theorem magnetic_pair (ν : Weight N M) (a : ∀ x, ‖ν x‖ ≤ S) :
    Pair d (magnetic (u e) (staple ν u e)) (magnetic (v e) (staple ν v e))
      (magneticPrice L*S) := by
  have b := staple_pair h e ν a
  convert ((b.dot_bound (h e)).mul (h e)).sub b using 1 <;> try rfl
  unfold magneticPrice
  ring

theorem acceleration_pair (ν : Weight N M) (a : ∀ x, ‖ν x‖ ≤ r^2)
    (g : ∀ i, Pair d (w i) (z i) r) :
    Pair d (acceleration ν u w e) (acceleration ν v z e) (forcePrice L*r^2) := by
  convert (magnetic_pair h e ν a).sub (((g e).dot_bound (g e)).mul (h e)) using 1 <;> try rfl
  unfold forcePrice
  ring

end KSVacuum.Physical.MicroEuler
