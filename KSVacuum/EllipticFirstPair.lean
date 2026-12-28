import KSVacuum.EllipticCharacter

/-!
# The two lowest radial factors give a uniform entry bound
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {A D : Nodes N →ₗ[ℂ] Nodes N} {C L : ℝ}
variable {s : ℕ → ℝ} {t : ℝ}

def cap (B : ℝ) := 3*π*B

theorem cap_pos (h : 0 < B) : 0 < cap B := by unfold cap; positivity

def Capped (B : ℝ) (s : ℕ → ℝ) := ∀ n ≤ 2, s n ≤ cap B

theorem ordinary_cap (hc : 0 < c) (l : scale c ≤ B) : Capped B (mass c) := by
  intro n h
  have p : 0 < B := lt_of_lt_of_le (inv_pos.mpr hc) ((inv_le_scale hc).trans l)
  have a : (n:ℝ) ≤ 2 := by exact_mod_cast h
  apply (mass_upper hc l n).trans
  unfold cap
  nlinarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ π*B)]

theorem odd_cap (hc : 0 < c) (l : scale c ≤ B) : Capped B (pole c) := by
  intro n h
  apply le_trans _ (ordinary_cap hc l n h)
  unfold pole mass
  push_cast
  field_simp
  linarith [pi_pos]

def pair (s : ℕ → ℝ) (p : ℝ) := normalized (s 0) p * normalized (s 1) p

theorem pair_rows (hk : 0 < k) (r : Rate B α) (h : Poles B s) :
    Rows k (2*α) (productCost B) (radial k N (pair s)) := by
  have p : 2*α ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [r.pos], by linarith [r.small]⟩
  have l (i : ℕ) : 2*(2*α) ≤ s i := by linarith [r.mass (h.admissible i),r.pos]
  have g := finite_rows (N := N) hk h p l (t := 0) ⟨le_rfl,zero_le_one⟩ (range 2)
  unfold pair
  simpa only [partialProduct,prod_range_succ,prod_range_zero,one_mul,mix_zero] using g

theorem normalized_tail (q : 0 < a) (l : a ≤ C) (p : ℝ) :
    normalized a p ≤ (1+C^2)*tail p := by
  unfold normalized tail
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have t := pow_le_pow_left₀ q.le l 2
  nlinarith [mul_le_mul_of_nonneg_right t (sq_nonneg p),sq_nonneg (C*a),sq_nonneg p]

theorem pair_tail (h : Poles B s) (l : Capped B s) (p : ℝ) :
    |pair s p| ≤ (1+cap B^2)^2*tail p^2 := by
  rw [pair,abs_of_pos (mul_pos (normalized_pos (h.pos _) _) (normalized_pos (h.pos _) _)),
    ← mul_pow,sq]
  exact mul_le_mul (normalized_tail (h.pos _) (l 0 (by decide)) _)
    (normalized_tail (h.pos _) (l 1 (by decide)) _) (normalized_pos (h.pos _) _).le
    (mul_nonneg (by positivity) (tail_pos _).le)

def entryCost (B : ℝ) := 8*(1+cap B^2)

theorem entryCost_pos (B : ℝ) : 0 < entryCost B := by unfold entryCost; positivity

theorem pair_bound (hk : 0 < k) (q : k ≤ N) (h : Poles B s) (l : Capped B s)
    (z x : Site N) : ‖entry (radial k N (pair s)) z x‖ ≤ (entryCost B/k)^2 := by
  have hn := hk.trans_le q
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 by positivity)
  refine (kernel_majorant k (pair s) z x).trans ?_
  calc
    _ ≤ ∑ i : ZMod N, ∑ j : ZMod N, (1+cap B^2)^2*tail (fineWave k i j)^2 :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => pair_tail h l _
    _ = (1+cap B^2)^2 * ∑ i : ZMod N, ∑ j : ZMod N, tail (fineWave k i j)^2 :=
      by simp only [mul_sum]
    _ ≤ (1+cap B^2)^2 * (8*((N:ℝ)/k))^2 :=
      mul_le_mul_of_nonneg_left (wave_sum hk q) (by positivity)
    _ = _ := by unfold entryCost; ring

end KSVacuum.Uneven.Slab.Elliptic
