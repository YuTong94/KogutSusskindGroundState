import KSVacuum.RectWordFactor

/-!
# Anchor gauge covariance for actual shifted outgoing words
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {G : Type} [Group G] (U W : Edge N M T → G)
  (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star)
variable (H : Vert N M T → G)

def changeFrame (e : Edge N M T) := (H e.1)⁻¹ * U e * H (tip e)

theorem segment_gauge (r : ℕ) :
    segment (changeFrame U H) x i r = (H x)⁻¹ * segment U x i r * H (shiftAt x i r) := by
  induction r generalizing x with
  | zero => simp [segment]
  | succ r ih =>
    rw [segment,ih,segment,changeFrame]
    change ((H x)⁻¹ * U (x,i) * H (x+step i)) *
      ((H (x+step i))⁻¹ * segment U (x+step i) i r * H (shiftAt (x+step i) i r)) = _
    rw [← shift_one,shift_sum,add_comm (1:ℤ),Nat.cast_succ]
    simp [mul_assoc]

theorem walk_gauge :
    walk (changeFrame U H) x i d = (H x)⁻¹ * walk U x i d * H (shiftAt x i d) := by
  cases d with
  | ofNat n => exact segment_gauge _ _ _ _ _
  | negSucc n =>
    rw [walk,walk,segment_gauge,shift_sum,show Int.negSucc n + ((n+1:ℕ):ℤ) = 0 by omega,
      shift_zero,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]

theorem connector_gauge :
    connector (changeFrame U H) x a b = (H x)⁻¹ * connector U x a b * H (offsetAt x a b) := by
  simp [connector,walk_gauge,offsetAt,mul_assoc]

theorem detour_gauge :
    detour (changeFrame U H) x i a b d = (H x)⁻¹ * detour U x i a b d *
      H (shiftAt x i d) := by
  simp [detour,connector_gauge,walk_gauge,offset_shift,mul_assoc]

namespace Mesh

def flipPort (p : Port) : Port := (p.1,!p.2)

variable [NeZero n] [NeZero m] [NeZero l]

theorem word_gauge (p : Port) :
    P.word (changeFrame U H) a b v p = (H (P.anchor v))⁻¹ *
      P.word U a b v p * H (P.anchor (other v p)) := by
  rw [word,detour_gauge,destination,word]

theorem word_back (p : Port) :
    P.word U a b (other v p) (flipPort p) = (P.word U a b v p)⁻¹ := by
  have h : P.travel (other v p) (flipPort p) = - P.travel v p := by
    rcases p with ⟨i,b⟩
    cases b <;> simp [flipPort,travel,other]
  rw [word,word,h,← destination]
  exact reverse_word ..

end Mesh

end KSVacuum.Haar.Forest.Rect
