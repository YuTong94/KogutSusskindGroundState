import KSVacuum.EllipticCellLinear

/-!
# Exact energy excess on a linear fiber of cyclic endpoint histories
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {T : ℕ} [NeZero T] {S S' : Fin T → Slice N}
variable {m : ℕ} [NeZero m] {g f : AxisMap k} {Y : Fin T → Fields m} {W : Fin T → Slice N}

/-- The ring index d counts backwards from observation time zero. -/
def reads (g f : AxisMap k) (m : ℕ) (S : Fin T → Slice N) (t : Fin T) :=
  L g f N m (S (-t)).field

def Critical (g f : AxisMap k) (m : ℕ) (c : ℝ) (S : Fin T → Slice N) :=
  ∀ W : Fin T → Slice N, reads g f m W = 0 → ringPair k c W S = 0

def Minimizes (g f : AxisMap k) (c : ℝ) (Y : Fin T → Fields m) (S : Fin T → Slice N) :=
  reads g f m S = Y ∧ ∀ W : Fin T → Slice N, reads g f m W = Y → energy k c S ≤ energy k c W

omit [NeZero N] [NeZero m] [NeZero T] in
theorem reads_sub (g f : AxisMap k) (m : ℕ) (S W : Fin T → Slice N) :
    reads g f m (S-W) = reads g f m S - reads g f m W := by
  funext t
  simp only [reads,Pi.sub_apply,Slice.field_sub,map_sub]

theorem ring_sub_left (k : ℕ) (c : ℝ) (S W S' : Fin T → Slice N) :
    ringPair k c (W-S) S' = ringPair k c W S' - ringPair k c S S' := by
  rw [← ring_conj k c S' (W-S),← ringLinear_apply,map_sub,map_sub,
    ringLinear_apply,ringLinear_apply,ring_conj,ring_conj]

theorem ring_sub_right (k : ℕ) (c : ℝ) (S W S' : Fin T → Slice N) :
    ringPair k c S' (W-S) = ringPair k c S' W - ringPair k c S' S := by
  rw [← ringLinear_apply,map_sub,ringLinear_apply,ringLinear_apply]

theorem energy_split (h : ringPair k c (W-S) S = 0) :
    energy k c W = energy k c S + energy k c (W-S) := by
  have b := ring_conj k c (W-S) S
  rw [h,map_zero] at b
  have y := ring_sub_right k c S W (W-S)
  have z := ring_sub_right k c S W S
  rw [h] at y
  rw [← b] at z
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← ring_self,← ring_self,← ring_self,y,sub_zero,ring_sub_left]
  rw [sub_eq_zero.mp z.symm]
  ring

omit [NeZero m] in
theorem Critical.split (h : Critical g f m c S) (w : reads g f m W = reads g f m S) :
    energy k c W = energy k c S + energy k c (W-S) :=
  energy_split (h _ (by rw [reads_sub,w,sub_self]))

omit [NeZero m] in
theorem Critical.minimizes (h : Critical g f m c S) (hc : 0 < c) (v : reads g f m S = Y) :
    Minimizes g f c Y S := by
  refine ⟨v,fun W w => ?_⟩
  rw [h.split (w.trans v.symm)]
  exact le_add_of_nonneg_right (energy_nonneg hc _ _)

omit [NeZero m] in
theorem Critical.zero_difference (h : Critical g f m c S) (hc : 0 < c)
    (v : reads g f m S = Y) (w : Minimizes g f c Y W) :
    energy k c (W-S) = 0 := by
  have p := w.2 S v
  rw [h.split (w.1.trans v.symm)] at p
  exact le_antisymm (by linarith) (energy_nonneg hc ..)

end KSVacuum.Uneven.Slab.Elliptic
