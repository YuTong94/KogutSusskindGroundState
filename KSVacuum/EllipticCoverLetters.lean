import KSVacuum.EllipticUnitRead

/-!
# Padding a two-length word by its complementary letters
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

/-- A full period has four times the prescribed radius. -/
def slot (L : ℕ) (i : ℤ) := (i + L) % (4*L)

def letter (s : Pattern n) (i : ℤ) := s.p (i+1) - s.p i

def paddedLetter (s : Pattern n) (L : ℕ) (i : ℤ) :=
  if slot L i < 2*L then letter s (slot L i - L)
  else 2*n + 1 - letter s (slot L i - 3*L)

variable (s : Pattern n)

theorem admissible (L : ℕ) (i : ℤ) :
    paddedLetter s L i = n ∨ paddedLetter s L i = (n:ℤ)+1 := by
  rw [paddedLetter,letter,letter]
  split
  · exact s.step _
  have a := s.step (slot L i - 3*L)
  omega

theorem retained (h : -(L:ℤ) ≤ i) (u : i < L) : paddedLetter s L i = letter s i := by
  have a : slot L i = i + L := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [paddedLetter,a,ite_eq_left (show i + L < 2*L by omega),add_sub_cancel_right]

theorem slot_shift (L : ℕ) (i : ℤ) :
    slot L (i+2*L) = (slot L i + 2*L) % (4*L) := by
  rw [slot,slot,Int.emod_add_emod,add_right_comm i]

theorem complement (h : 0 < L) (i : ℤ) :
    paddedLetter s L (i+2*L) + paddedLetter s L i = 2*n + 1 := by
  have a : 0 ≤ slot L i := Int.emod_nonneg _ (by omega)
  have e : slot L i < 4*L := Int.emod_lt_of_pos _ (by omega)
  rw [paddedLetter,paddedLetter,slot_shift]
  by_cases q : slot L i < 2*L
  · rw [Int.emod_eq_of_lt (by omega) (by omega),ite_eq_left q,
      ite_eq_right (by omega),show slot L i+2*L-3*L = slot L i - L by omega]
    omega
  have f : (slot L i + 2*L) % (4*L) = slot L i-2*L := by
    rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [f,ite_eq_right q,ite_eq_left (by omega),
    show slot L i-2*L-L = slot L i-3*L by omega]
  omega

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
