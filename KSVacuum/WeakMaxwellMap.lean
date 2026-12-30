import KSVacuum.WeakMaxwellRead

/-!
# Each covering readout is a continuous linear functional in the product topology
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}

variable (u : Energy.Lattice) (i : Fin 3)

def rayMap (u : Energy.Lattice) (i : Fin 3) : ℕ → (Index → ℍ) →L[ℝ] ℍ
  | 0 => 0
  | d+1 => ContinuousLinearMap.proj (slotAt u i) + rayMap (hop u i 1) i d

def lineMap (d : ℤ) : (Index → ℍ) →L[ℝ] ℍ :=
  match d with
  | .ofNat j => rayMap u i j
  | .negSucc j => -rayMap (hop u i d) i (j+1)

def sideMap (u : Energy.Lattice) (a b : ℤ) : (Index → ℍ) →L[ℝ] ℍ :=
  lineMap u 0 a + lineMap (hop u 0 a) 1 b

def detourMap (a b d : ℤ) : (Index → ℍ) →L[ℝ] ℍ :=
  (sideMap u a b + lineMap (hop (hop u 0 a) 1 b) i d) - sideMap (hop u i d) a b

variable (P : Mesh k N M T n m l)

def coverMap (e : Index) : (Index → ℍ) →L[ℝ] ℍ :=
  ((Fintype.card (Sample k):ℝ)⁻¹) •
    ∑ z : Sample k, detourMap (blockOrigin P (origin e)) e.2.1
      (KSVacuum.shift z.1) (KSVacuum.shift z.2) (blockSpan P (origin e) e.2.1)

variable (A : Index → ℍ)

theorem rayMap_apply (d : ℕ) : rayMap u i d A = (ray A u i d).sum := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    simp [rayMap,ray,slotAt,ih]

theorem lineMap_apply (d : ℤ) : lineMap u i d A = (signedRay A u i d).sum := by
  cases d with
  | ofNat j => exact rayMap_apply u i A j
  | negSucc j => simp [lineMap,rayMap_apply,signedRay,reverse_sum]

theorem coverMap_apply (e : Index) : coverMap P e A = readCover P A e := by
  simp [coverMap,detourMap,sideMap,lineMap_apply,readCover,avg,bypass,spur]

theorem readCover_add (B : Index → ℍ) : readCover P (A+B) = readCover P A + readCover P B := by
  funext e
  simp only [Pi.add_apply,← coverMap_apply,map_add]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
