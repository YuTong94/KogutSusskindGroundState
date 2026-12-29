import KSVacuum.RectLocalSteps

/-!
# Finite propagation of signed path transports
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable {G : Type} {U W : Edge N M T → G} {a b d : ℤ}

def Agree {G : Type} (x : Vert N M T) (r : ℕ) (U W : Edge N M T → G) :=
  ∀ e, Near r x e.1 → U e = W e

namespace Agree

theorem center (h : Agree x r U W) : U (x,i) = W (x,i) := h _ (.refl _)

theorem mono (h : Agree x r U W) (p : t ≤ r) : Agree x t U W :=
  fun e u => h e (u.mono p)

theorem move (h : Agree x r U W) (b : Near t x y) (le : t+R ≤ r) : Agree y R U W :=
  fun e u => h e (b.join u le)

variable [Group G]

theorem segment_eq (h : Agree x r U W) (u : t ≤ r) :
    segment U x i t = segment W x i t := by
  induction t generalizing x r with
  | zero => rfl
  | succ t ih =>
    rw [segment,segment,h.center i,ih (r := t) (h.move (near_add i) (by omega)) le_rfl]

theorem walk_eq (h : Agree x r U W) (u : d.natAbs ≤ r) :
    walk U x i d = walk W x i d := by
  cases d with
  | ofNat n => exact h.segment_eq i u
  | negSucc n =>
    rw [walk,walk]
    congr 1
    have q (j : ℕ) (b : j ≤ n+1) :
        segment U (shiftAt x i (-(j:ℤ))) i j = segment W (shiftAt x i (-(j:ℤ))) i j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [segment,segment,h _ ((near_shift i _).mono (by omega)),
          ← shift_one,shift_sum,show -((j+1:ℕ):ℤ)+1 = -(j:ℤ) by omega,ih (by omega)]
    exact q _ le_rfl

theorem connect_eq (h : Agree x r U W) (u : a.natAbs + b.natAbs ≤ r) :
    connector U x a b = connector W x a b := by
  rw [connector,connector,h.walk_eq 0 (by omega),
    (h.move (near_shift 0 a) u).walk_eq 1 le_rfl]

end Agree

end KSVacuum.Haar.Forest.Rect
