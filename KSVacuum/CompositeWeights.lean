import KSVacuum.JoinedAverage

/-!
# Weights on the cover as in Appendix B
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


def offsets (k : ℕ) := Icc (-(k:ℤ)) (k:ℤ)

theorem draw_tent (k : ℕ) (x : ℤ) :
    avg (fun a : Draw k => if shift a = x then (1:ℝ) else 0) = tent k x := by
  rw [draw_avg,draw_count,tent]

theorem draw_sum (k : ℕ) (u : ℤ → ℝ) :
    avg (fun a : Draw k => u (shift a)) = ∑ x ∈ offsets k, tent k x * u x := by
  simp_rw [← draw_tent]
  simp only [avg,smul_eq_mul,mul_assoc,← mul_sum,sum_mul]
  rw [sum_comm (s := offsets k)]
  congr 1
  apply sum_congr rfl
  intro a _
  have e := support a
  have t : shift a ∈ offsets k := mem_Icc.mpr ⟨e.1.le,e.2.le⟩
  simp [ite_mul,t]

def point (x v : ℤ) : ℝ := if v = x then 1 else 0
def before (x v : ℤ) : ℝ := if v ≤ x then 1 else 0

theorem before_delta (x : ℤ) : delta (fun v => -before x v) = point x := by
  funext v
  simp only [delta,before,point]
  split_ifs <;> first | ring1 | omega

theorem Pattern.phi (s : Pattern n) (hb : 0 < b) (j x : ℤ) :
    (s.axis hb).M (point x) j =
      ∑ r ∈ offsets b, tent b r * tent n (x - s.p (b*j+r)) := by
  rw [s.composite_node]
  have q (i : ℤ) : avg (fun d : Draw n => point x (i + shift d)) = tent n (x-i) := by
    unfold point
    simp_rw [show ∀ d : Draw n, i + shift d = x ↔ shift d = x-i from fun _ => by omega]
    exact draw_tent _ _
  simp_rw [q]
  exact draw_sum b (fun r => tent n (x-s.p (b*j+r)))

namespace AxisMap

theorem psi (g : AxisMap k) (j x : ℤ) :
    g.L (point x) j = (k:ℝ)⁻¹ * (g.M (before x) j - g.M (before x) (j+1)) := by
  unfold M L
  rw [← avg_sub,← avg_scale]
  apply congrArg avg
  funext a
  rw [← before_delta,telescope _ (g.ordered j a).le]
  ring

end AxisMap
end KSVacuum.Uneven
