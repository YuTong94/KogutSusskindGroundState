import KSVacuum.HessianChartPinned

/-!
# Uniform marked norms for all retained labels, including repeated ones
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} (G : Grid I) (j : Fin r → I)
open Real
variable {α β B C V : ℝ} {s : ℕ} {K L : (Fin r → I) → ℝ}

structure Marked (G : Grid I) (α B : ℝ) (K : (Fin r → I) → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ K j
  estimate : ∀ (a : Fin r) (i : I), ∑ j ∈ pins a i, exp (α*diameter G j) * K j ≤ B

def envelope (G : Grid I) (α B : ℝ) (j : Fin r → I) :=
  B * exp (-(4*α)*diameter G j)

theorem marked (g : G.Growth V s) (hv : 0 ≤ V) (p : 0 < α) (b : 0 ≤ B) (r : ℕ) :
    Marked G (2*α) (B * pinCost r V (2*α) s) (envelope (r := r) G α B) := by
  refine ⟨fun _ => mul_nonneg b (exp_pos _).le,fun a i => ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pinned G g hv (show 0 < 2*α by positivity) a i) b)
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [envelope,mul_left_comm,← exp_add]
  ring_nf

variable {G} in
theorem Marked.mono (h : Marked G α B K) (ha : β ≤ α) (hb : B ≤ C)
    (q : ∀ j, 0 ≤ L j) (e : ∀ j, L j ≤ K j) : Marked G β C L := by
  refine ⟨q,fun a i => le_trans (sum_le_sum ?_) ((h.estimate a i).trans hb)⟩
  intro j _
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (by positivity)))
    (e j) (q j) (exp_pos _).le

omit [Fintype I] in
theorem weighted_exterior (p : 0 < α) (b : 0 ≤ B) (D : ℕ) :
    exp (α * ((diameter G j:ℝ)+D)) *
      (B * exp (-(4*α)*diameter G j - α*D)) ≤
        exp (2*α*diameter G j) * envelope G α B j := by
  rw [envelope,mul_left_comm,mul_left_comm (exp (2*α*_)),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ b
  rw [exp_le_exp]
  linarith [mul_nonneg p.le (Nat.cast_nonneg (α := ℝ) (diameter G j))]

end KSVacuum.Hessian.Coordinates
