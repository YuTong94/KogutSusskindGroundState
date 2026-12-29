import KSVacuum.RectForestNeighbors

/-!
# Three rectangular directions and parity of the parent lattice
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}

abbrev Vert (N M T : ℕ) := ZMod N × ZMod M × ZMod T
abbrev Edge (N M T : ℕ) := Vert N M T × Fin 3

def step (i : Fin 3) : Vert N M T := ![(1,0,0),(0,1,0),(0,0,1)] i

def tip (e : Edge N M T) := e.1 + step e.2

structure Mesh (k N M T n m l : ℕ) where
  east : Partition k N n
  north : Partition k M m
  time : Partition k T l

namespace Mesh
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)

def parentCell : Vert n m l := (P.east.owner x.1,P.north.owner x.2.1,P.time.owner x.2.2)
def anchor : Vert N M T := (P.east.base v.1,P.north.base v.2.1,P.time.base v.2.2)

def parity (v : Vert n m l) : ZMod 2 :=
  ZMod.castHom P.east.even (ZMod 2) v.1 + ZMod.castHom P.north.even (ZMod 2) v.2.1 +
    ZMod.castHom P.time.even (ZMod 2) v.2.2

def black (v : Vert n m l) : Bool := decide (P.parity v = 0)

theorem parity_step : P.parity (v + step i) = P.parity v + 1 := by
  simp only [parity,Prod.fst_add,Prod.snd_add,map_add]
  have h {p : ℕ} (w : 2 ∣ p) : ((1:ZMod p).cast:ZMod 2) = 1 := map_one (ZMod.castHom w (ZMod 2))
  fin_cases i <;> simp [step,h P.east.even,h P.north.even,h P.time.even] <;> abel

theorem opposite : P.black (v + step i) = !P.black v := by
  have q : ∀ a : ZMod 2, decide (a+1 = 0) = !decide (a = 0) := by decide
  rw [black,black,parity_step,q]

theorem adjacent (h : P.black v = true) : P.black (v + step i) = false := by
  rw [opposite,h]
  rfl

def blackCell := P.black (P.parentCell x)

def height : ℕ :=
  let a := P.east.coord x.1
  let b := P.north.coord x.2.1
  let d := P.time.coord x.2.2
  if a+b+d = 0 then 0
  else if P.blackCell x then P.east.length (P.east.owner x.1) - a + b + d
  else a + b + d

def rooted := P.east.coord x.1 + P.north.coord x.2.1 + P.time.coord x.2.2 = 0

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

theorem cell_anchor : P.parentCell (P.anchor v) = v :=
  Prod.ext (P.east.at_base _).1 (Prod.ext (P.north.at_base _).1 (P.time.at_base _).1)

theorem at_anchor : P.rooted (P.anchor v) := by
  simp only [rooted,anchor,(P.east.at_base _).2,(P.north.at_base _).2,(P.time.at_base _).2]

theorem anchor_iff : P.rooted x ↔ x = P.anchor (P.parentCell x) := by
  constructor
  · intro h
    unfold rooted at h
    unfold anchor parentCell
    exact Prod.ext (by simpa [show P.east.coord x.1 = 0 by omega] using
      (P.east.reconstruct x.1).symm)
      (Prod.ext (by simpa [show P.north.coord x.2.1 = 0 by omega] using
        (P.north.reconstruct x.2.1).symm)
        (by simpa [show P.time.coord x.2.2 = 0 by omega] using
          (P.time.reconstruct x.2.2).symm))
  intro h
  rw [h]
  exact P.at_anchor _

end Mesh

end KSVacuum.Haar.Forest.Rect
