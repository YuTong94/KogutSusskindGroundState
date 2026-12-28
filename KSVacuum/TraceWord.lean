import KSVacuum.TraceLimit
import KSVacuum.HeatTrace
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Infinite products with one distinguished insertion

The factors are written in the energy basis. The functions bounding
the entries can grow with the energies, including at the marked site.
-/

noncomputable section
open Filter Topology Real
namespace KSVacuum.Insertion

abbrev Entries := ℕ → ℕ → ℝ

def word (a : ℕ → ℝ) (B W : Entries) : ℕ → Entries
  | 0 => W
  | l+1 => fun i j => ∑' k, B i k * a k * word a B W l k j

def marked (a : ℕ → ℝ) (B W : Entries) (l : ℕ) :=
  ∑' i, a i * word a B W l i i

structure Envelope (a r : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ a i
  radius : ∀ i, 0 ≤ r i
  sum : Summable (fun i => a i * (r i)^2)

def Fits (r : ℕ → ℝ) (B : Entries) := ∀ i j, |B i j| ≤ r i * r j

variable {a r : ℕ → ℝ} {B W : Entries} (h : Envelope a r)

def scale (a r : ℕ → ℝ) := ∑' i, a i * (r i)^2

namespace Envelope
include h

theorem scale_pos : 0 ≤ scale a r := tsum_nonneg fun i => mul_nonneg (h.pos i) (sq_nonneg _)

theorem one_step (hb : Fits r B) {c : ℝ} (i j k : ℕ)
    (hw : |W k j| ≤ r k * r j * c) :
    ‖B i k * a k * W k j‖ ≤ r i * r j * c * (a k * (r k)^2) := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (h.pos k)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hb i k) (h.pos k)) hw
    (abs_nonneg _) (mul_nonneg (mul_nonneg (h.radius _) (h.radius _)) (h.pos _))).trans
      (le_of_eq (by ring))

theorem bound (hb : Fits r B) (hw : Fits r W) (l i j : ℕ) :
    |word a B W l i j| ≤ r i * r j * scale a r ^ l := by
  induction l generalizing i with
  | zero => simpa only [word,pow_zero,mul_one] using hw i j
  | succ l ih =>
    have b (k : ℕ) := h.one_step (W := word a B W l) hb i j k (ih k)
    have s := h.sum.mul_left (r i * r j * scale a r ^ l)
    have u := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b s
    rw [word,← Real.norm_eq_abs,pow_succ,← mul_assoc]
    exact (norm_tsum_le_tsum_norm u).trans ((u.tsum_le_tsum b s).trans (le_of_eq tsum_mul_left))

theorem word_limit {b w : ℕ → Entries} (hb : ∀ n, Fits r (b n)) (hw : ∀ n, Fits r (w n))
    (eb : ∀ i j, Tendsto (fun n => b n i j) atTop (𝓝 (B i j)))
    (ew : ∀ i j, Tendsto (fun n => w n i j) atTop (𝓝 (W i j))) (l i j : ℕ) :
    Tendsto (fun n => word a (b n) (w n) l i j) atTop (𝓝 (word a B W l i j)) := by
  induction l generalizing i with
  | zero => exact ew i j
  | succ l ih =>
    simp only [word]
    exact tendsto_tsum_of_dominated_convergence
      (h.sum.mul_left (r i * r j * scale a r ^ l))
      (fun k => ((eb i k).mul_const (a k)).mul (ih k)) (Eventually.of_forall fun n k =>
        h.one_step (W := word a (b n) (w n) l) (hb n) i j k (h.bound (hb n) (hw n) l k j))

theorem diagonal_bound (hb : Fits r B) (hw : Fits r W) (l i : ℕ) :
    ‖a i * word a B W l i i‖ ≤ scale a r ^ l * (a i * (r i)^2) := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.pos i)]
  exact (mul_le_mul_of_nonneg_left (h.bound hb hw l i i) (h.pos i)).trans (le_of_eq (by ring))

theorem marked_limit {b w : ℕ → Entries} (hb : ∀ n, Fits r (b n)) (hw : ∀ n, Fits r (w n))
    (eb : ∀ i j, Tendsto (fun n => b n i j) atTop (𝓝 (B i j)))
    (ew : ∀ i j, Tendsto (fun n => w n i j) atTop (𝓝 (W i j))) (l : ℕ) :
    Tendsto (fun n => marked a (b n) (w n) l) atTop (𝓝 (marked a B W l)) := by
  unfold marked
  exact tendsto_tsum_of_dominated_convergence (h.sum.mul_left (scale a r ^ l))
    (fun i => (h.word_limit hb hw eb ew l i i).const_mul (a i))
    (Eventually.of_forall fun n i => h.diagonal_bound (hb n) (hw n) l i)

end Envelope
end KSVacuum.Insertion
