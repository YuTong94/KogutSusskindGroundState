import KSVacuum.IrregularAxis

/-!
# Coupling the composite tent with a single nominal draw
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

def join (b n : ℕ) : Draw b × Draw n ≃ Draw (b*n) :=
  (Equiv.prodProdProdComm (Fin b) (Fin b) (Fin n) (Fin n)).trans
    (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)

theorem join_shift (a : Draw b) (d : Draw n) :
    shift (join b n (a,d)) = (n:ℤ)*shift a + shift d := by
  change (↑(finProdFinEquiv (a.1,d.1)).val:ℤ) - (finProdFinEquiv (a.2,d.2)).val = _
  simp only [finProdFinEquiv_apply_val,Nat.cast_add,Nat.cast_mul,shift]
  ring

theorem support (a : Draw b) : -(b:ℤ) < shift a ∧ shift a < b := by
  unfold shift
  omega

namespace Pattern
variable (s : Pattern n)

def spot (b : ℕ) (j : ℤ) (a : Draw (b*n)) :=
  let z := (join b n).symm a
  s.p (b*j + shift z.1) + shift z.2

theorem spot_join (j : ℤ) (a : Draw b) (d : Draw n) :
    s.spot b j (join b n (a,d)) = s.p (b*j + shift a) + shift d := by
  simp [spot]

theorem spot_range (j : ℤ) (a : Draw (b*n)) :
    s.spot b j a ∈ Set.Ioo (s.p (b*(j-1))) (s.p (b*(j+1))) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (join b n).surjective a
  rw [spot_join,mul_sub,mul_one,mul_add,mul_one]
  have v := support x
  have w := support y
  have e := s.apart (show (b:ℤ)*j - b < b*j + shift x by omega)
  have f := s.apart (show (b:ℤ)*j + shift x < b*j + b by omega)
  exact ⟨by omega,by omega⟩

theorem close (j : ℤ) (a : Draw (b*n)) :
    100 * |s.spot b j a - s.p (b*j) - shift a| ≤ (↑(b*n):ℤ) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (join b n).surjective a
  rw [spot_join,join_shift,show s.p (b*j+shift x) + shift y - s.p (b*j) -
      ((n:ℤ)*shift x+shift y) = s.p (b*j+shift x) - s.p (b*j) - (n:ℤ)*shift x by abel]
  have v := support x
  have h : 100*b ≤ b*n := by rw [mul_comm]; exact Nat.mul_le_mul_left _ s.large
  have u := abs_lt.mpr v
  have e := s.discrepancy (b*j) (shift x)
  omega

def axis (hb : 0 < b) : AxisMap (b*n) where
  admissible := Or.inr <| s.large.trans (Nat.le_mul_of_pos_left _ hb)
  t j := s.p (b*j)
  span j := by
    rw [mul_add,mul_one]
    have h := s.distance (b*j) b
    rw [Nat.cast_mul,mul_comm (b:ℤ)]
    exact ⟨h.1,h.2.trans (by nlinarith [s.large])⟩
  pos := s.spot b
  inside := s.spot_range
  close := s.close

end Pattern
end KSVacuum.Uneven
