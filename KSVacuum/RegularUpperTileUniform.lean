import KSVacuum.RegularUpperTileProgram

/-!
# The finite local observable for an arbitrary number of straight refinements
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def wide (m j : ℕ) := 8*m^j-1

theorem wide_eq (hm : 0 < m) (j : ℕ) : wide m j + 1 = 8*m^j := by
  exact Nat.sub_add_cancel (show 0 < 8*m^j by positivity)

theorem wide_cast (hm : 0 < m) (j : ℕ) :
    (wide m j:ℤ)+1 = 8*(m:ℤ)^j := by exact_mod_cast wide_eq hm j

theorem wide_step (hm : 0 < m) (j : ℕ) : wide m (j+1)+1 = (wide m j+1)*m := by
  rw [wide_eq hm,wide_eq hm,pow_succ,mul_assoc]

def straightZoom (e : A+1 = (a+1)*m) : Zoom m A A A a a a :=
  ⟨Cuts.straight e,Cuts.straight e,Cuts.straight e⟩

namespace Program

def uniform (hm : 0 < m) : ∀ j, Program (wide m j) (wide m j) (wide m j) 7 7 7
  | 0 => identity 7 7 7
  | j+1 => (uniform hm j).after (step (straightZoom (wide_step hm j)) hm)

/-- A nonconstant first refinement followed by ordinary steps. -/
def initial {j : ℕ} (hm : 0 < m) (hk : 0 < k)
    (P : Zoom k A B C (wide m j) (wide m j) (wide m j)) : Program A B C 7 7 7 :=
  (uniform hm j).after (step P hk)

end Program

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
