import KSVacuum.RectFoldLocal

/-!
# A translated window sum whose multiplicity does not depend on the periods
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Folding

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)

abbrev Box (r : ℕ) := Fin (2*r+1) × Fin (2*r+1) × Fin (2*r+1)

def entry (i : Fin (2*r+1)) : ℤ := i.val - (r:ℤ)

theorem entry_exists (a : ℤ) (h : a.natAbs ≤ r) : ∃ i : Fin (2*r+1), entry i = a := by
  exact ⟨⟨(a+r).toNat,by omega⟩,by simp only [entry]; omega⟩

def delta (i : Box r) : Vert N M T := (entry i.1,entry i.2.1,entry i.2.2)

theorem box_cover (a : Near r x y) : ∃ i : Box r, y = x + delta i := by
  obtain ⟨u,p,h⟩ := a.east
  obtain ⟨v,b,q⟩ := a.north
  obtain ⟨w,c,s⟩ := a.time
  obtain ⟨i,rfl⟩ := entry_exists u p
  obtain ⟨j,rfl⟩ := entry_exists v b
  obtain ⟨l,rfl⟩ := entry_exists w c
  exact ⟨(i,j,l),Prod.ext h (Prod.ext q s)⟩

def windowSum (f : Vert N M T → ℝ) (r : ℕ) (x : Vert N M T) :=
  ∑ i : Box r, f (x + delta i)

theorem window_member {f : Vert N M T → ℝ} (h : ∀ y, 0 ≤ f y) (a : Near r x y) :
    f y ≤ windowSum f r x := by
  obtain ⟨i,rfl⟩ := box_cover a
  exact Finset.single_le_sum (f := fun i : Box r => f (x+delta i)) (fun _ _ => h _)
    (Finset.mem_univ i)

theorem window_total [NeZero N] [NeZero M] [NeZero T] (r : ℕ) (f : Vert N M T → ℝ) :
    ∑ x, windowSum f r x = (2*(r:ℝ)+1)^3 * ∑ y, f y := by
  unfold windowSum
  rw [Finset.sum_comm]
  have e (i : Box r) : (∑ x, f (x + delta i)) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.addRight (delta i)) _
  simp only [e,Finset.sum_const,Finset.card_univ,Box,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end KSVacuum.Haar.Forest.Rect.Folding
