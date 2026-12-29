import KSVacuum.RectFillOrdered

/-!
# Maximum coordinate distance on a three-dimensional torus
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)

def Around (r : ℕ) (x y : ZMod N) := ∃ a : ℤ, a.natAbs ≤ r ∧ y = x + a

theorem Around.refl (x : ZMod N) : Around r x x := ⟨0,by simp,by simp⟩

theorem Around.symm {x y : ZMod N} (a : Around r x y) : Around r y x := by
  obtain ⟨v,h,rfl⟩ := a
  exact ⟨-v,by omega,by simp⟩

theorem Around.mono {x y : ZMod N} (a : Around r x y) (h : r ≤ t) : Around t x y := by
  obtain ⟨v,p,e⟩ := a
  exact ⟨v,p.trans h,e⟩

theorem Around.trans {x y z : ZMod N} (a : Around r x y) (b : Around t y z) :
    Around (r+t) x z := by
  obtain ⟨v,p,rfl⟩ := a
  obtain ⟨w,q,rfl⟩ := b
  exact ⟨v+w,by omega,by simp [add_assoc]⟩

structure Near (r : ℕ) (x y : Vert N M T) : Prop where
  east : Around r x.1 y.1
  north : Around r x.2.1 y.2.1
  time : Around r x.2.2 y.2.2

theorem Near.refl (x : Vert N M T) : Near r x x :=
  ⟨.refl _,.refl _,.refl _⟩

theorem Near.symm (a : Near r x y) : Near r y x :=
  ⟨a.east.symm,a.north.symm,a.time.symm⟩

theorem Near.mono (a : Near r x y) (h : r ≤ t) : Near t x y :=
  ⟨a.east.mono h,a.north.mono h,a.time.mono h⟩

theorem Near.trans (a : Near r x y) (b : Near t y z) : Near (r+t) x z :=
  ⟨a.east.trans b.east,a.north.trans b.north,a.time.trans b.time⟩

theorem Near.join (a : Near r x y) (b : Near t y z) (h : r+t ≤ R) : Near R x z :=
  (a.trans b).mono h

end KSVacuum.Haar.Forest.Rect
