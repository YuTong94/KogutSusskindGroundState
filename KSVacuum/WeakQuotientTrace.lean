import KSVacuum.WeakMaxwellFlatRead
import KSVacuum.WeakMaxwellTelescope

/-!
# An oriented transport that records the signed time and the lifted angle
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted.Clock

open scoped Quaternion
open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}

abbrev Carrier := ℤ × ℍ
abbrev Motion := Equiv.Perm Carrier

def advance (i : Fin 3) : ℤ := if i = 2 then 1 else 0

/-- We use the inverse of the permutation for forward travel so
multiplication reads a word in the physical order. -/
def letter (Ω : GroupQ) (A : Edge N M T → ℍ) (e : Edge N M T) : Motion where
  toFun p := (p.1 - advance e.2,
    p.2 - turn (sheet T Ω (p.1 - advance e.2)) (A e))
  invFun p := (p.1 + advance e.2,p.2 + turn (sheet T Ω p.1) (A e))
  left_inv p := by simp
  right_inv p := by simp

def Tracks (g : Motion) (t u : ℤ) (a : ℍ) :=
  ∀ z : ℍ, g⁻¹ (t,z) = (u,z+a)

namespace Tracks

variable {g h : Motion} {t u v : ℤ} {a b : ℍ}

theorem one (t : ℤ) : Tracks 1 t t 0 := by
  intro z
  rw [add_zero]
  rfl

theorem join (p : Tracks g t u a) (q : Tracks h u v b) :
    Tracks (g*h) t v (a+b) := by
  intro z
  rw [mul_inv_rev,Equiv.Perm.mul_apply,p,q,add_assoc]

theorem reverse (p : Tracks g t u a) : Tracks g⁻¹ u t (-a) := by
  intro z
  apply (g⁻¹).injective
  rw [inv_inv,show g⁻¹ (g (u,z)) = (u,z) from g.symm_apply_apply _,p]
  simp

end Tracks

variable (Ω : GroupQ) (A : Edge N M T → ℍ) (u : Energy.Lattice) (i : Fin 3)

theorem step_tracks :
    Tracks (letter Ω A (project N M T u,i)) u.1 (hop u i 1).1
      (unfoldField Ω A (u.1,i,u.2)) := by
  intro z
  have t : (hop u i 1).1 = u.1 + advance i := by fin_cases i <;> simp [hop,advance]
  rw [t]
  rfl

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted.Clock
