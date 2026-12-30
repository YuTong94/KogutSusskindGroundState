import KSVacuum.WeakMaxwellLabels
import KSVacuum.WeakMaxwellTransport
import KSVacuum.RectBlockWords

/-!
# Ordered detours of an infinite additive field and the finite twisted readout
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable (P : Mesh k N M T n m l)

def blockOrigin (v : Energy.Lattice) : Energy.Lattice :=
  (P.time.axis.t v.1,P.east.axis.t v.2.1,P.north.axis.t v.2.2)

def blockSpan (v : Energy.Lattice) (i : Fin 3) : ℕ :=
  ![(P.east.axis.t (v.2.1+1) - P.east.axis.t v.2.1).toNat,
    (P.north.axis.t (v.2.2+1) - P.north.axis.t v.2.2).toNat,
    (P.time.axis.t (v.1+1) - P.time.axis.t v.1).toNat] i

def spur (A : Index → ℍ) (u : Energy.Lattice) (a b : ℤ) :=
  (signedRay A u 0 a).sum + (signedRay A (hop u 0 a) 1 b).sum

def bypass (A : Index → ℍ) (u : Energy.Lattice) (i : Fin 3) (a b d : ℤ) :=
  (spur A u a b + (signedRay A (hop (hop u 0 a) 1 b) i d).sum) -
    spur A (hop u i d) a b

def readCover (A : Index → ℍ) (i : Index) :=
  avg (fun z : Sample k => bypass A (blockOrigin P (origin i)) i.2.1
    (KSVacuum.shift z.1) (KSVacuum.shift z.2) (blockSpan P (origin i) i.2.1))

def read (Ω : GroupQ) (A : Edge N M T → ℍ) :=
  restrictField n m l (readCover P (unfoldField Ω A))

open QuotientVolume

def readCircle [NeZero N] [NeZero n] [NeZero T] [NeZero l]
    (Q : Mesh k N N T n n l) (Ω : GroupQ) (A : Circle.Data N T) :=
  toCircle (read Q Ω (fromCircle A))

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
