import KSVacuum.HarmonicRecovery

/-!
# Finite trigonometric polynomials and exact propagation of support
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

variable {r s : ℝ → ℂ}

def character (j : ℤ) (τ : ℝ) := wave (j*τ)

theorem next_char (j : ℤ) (τ : ℝ) :
    character j τ * wave τ = character (j+1) τ := by
  unfold character wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem prev_char (j : ℤ) (τ : ℝ) :
    character j τ * conj (wave τ) = character (j-1) τ := by
  have r := next_char (j-1) τ
  rw [sub_add_cancel] at r
  rw [← r,mul_assoc,mul_comm (wave τ),wave_unit,mul_one]

variable {E : Type} [AddCommGroup E] [Module ℂ E]

inductive Band (n : ℕ) : (ℝ → E) → Prop
  | term (j : ℤ) (h : -(n:ℤ) ≤ j) (b : j ≤ n) (x : E) :
      Band n (fun τ => character j τ • x)
  | add {v w} : Band n v → Band n w → Band n (fun τ => v τ + w τ)
  | scale (c : ℂ) {v} : Band n v → Band n (fun τ => c • v τ)

namespace Band
variable {n d : ℕ} {v w : ℝ → E}

theorem constant (n : ℕ) (x : E) : Band n (fun _ => x) := by
  simpa [character,wave] using Band.term 0 (by omega : -(n:ℤ) ≤ 0) (by omega) x

theorem sub (a : Band n v) (b : Band n w) : Band n (fun τ => v τ - w τ) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using a.add (b.scale (-1))

theorem mono (a : Band n v) (e : n ≤ d) : Band d v := by
  induction a with
  | term j h b x => exact term j (by omega) (by omega) x
  | add _ _ i j => exact i.add j
  | scale c _ i => exact i.scale c

theorem propagate {v : ℝ → System N m} (hc : 0 < c) (a : Band n v) :
    Band (n+1) (fun τ => iteration g f c N m τ (v τ)) := by
  induction a with
  | term j h b x =>
    obtain ⟨r,s,t,e⟩ := iteration_range (g := g) (f := f) hc x
    simp only [map_smul,e,smul_add,smul_smul,next_char,prev_char]
    exact ((term j (by omega) (by omega) r).add
      (term (j+1) (by omega) (by omega) s)).add (term (j-1) (by omega) (by omega) t)
  | add _ _ i j => simp only [map_add]; exact i.add j
  | scale c _ i => simp only [map_smul]; exact i.scale c

end Band
end KSVacuum.Uneven.Slab
