import KSVacuum.RectTreeLoop

/-!
# Exact support inside the smallest lifted coordinate box of a loop
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas
variable {k n m l r N M T : ℕ}
  (U : Edge N M T → GroupQ) (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
variable {V W : Edge N M T → GroupQ}

def InBox (z : Fin 3 → ℤ) (r : ℕ) := ∀ i, (z i).natAbs ≤ r

def Size (z : Fin 3 → ℤ) (i : Fin 3) (r : ℕ) := InBox z r ∧ InBox (advanceAt i z 1) r

theorem segment_inside (d : ℕ)
    (h : ∀ t : ℤ, 0 ≤ t → t ≤ d → V (shiftAt x i t,i) = W (shiftAt x i t,i)) :
    segment V x i d = segment W x i d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [segment_tail,segment_tail,ih (fun _ a b => h _ a (by omega)),h _ (by omega) (by omega)]

theorem walk_inside (d : ℤ)
    (h : ∀ t : ℤ, t.natAbs ≤ d.natAbs → V (shiftAt x i t,i) = W (shiftAt x i t,i)) :
    walk V x i d = walk W x i d := by
  cases d with
  | ofNat n => exact segment_inside _ _ n fun t a b => h _ (by change t.natAbs ≤ n; omega)
  | negSucc n =>
    rw [walk,walk]
    congr 1
    apply segment_inside
    intro t a b
    rw [shift_sum]
    exact h _ (by omega)

theorem arrive_near (u : InBox z r) : Near r x (arrive x z) := by
  rw [arrive,offsetAt,move_t,move_y,move_x]
  exact ⟨⟨_,u 0,rfl⟩,⟨_,u 1,rfl⟩,⟨_,u 2,rfl⟩⟩

theorem ordered_inside (u : InBox z r) (h : Agree x r V W) : ordered x z V = ordered x z W := by
  have x₀ : walk V x 0 (z 0) = walk W x 0 (z 0) := h.walk_eq _ (u _)
  have x₁ : walk V (shiftAt x 0 (z 0)) 1 (z 1) = walk W (shiftAt x 0 (z 0)) 1 (z 1) := by
    apply walk_inside
    intro t a
    rw [move_y,move_x]
    exact h _ ⟨⟨_,u 0,rfl⟩,⟨t,a.trans (u 1),rfl⟩,.refl _⟩
  rw [ordered,ordered,connector,connector,x₀,x₁]
  congr 1
  apply walk_inside
  intro t a
  rw [move_t,offsetAt,move_y,move_x]
  exact h _ ⟨⟨_,u 0,rfl⟩,⟨_,u 1,rfl⟩,⟨t,a.trans (u 2),rfl⟩⟩

theorem loop_inside (u : Size z i r) (h : Agree x r V W) : loop V x z i = loop W x z i := by
  rw [loop,loop,ordered_inside _ _ u.1 h,ordered_inside _ _ u.2 h,h _ (arrive_near x z u.1)]

end KSVacuum.Haar.Forest.Rect.TreeChart
