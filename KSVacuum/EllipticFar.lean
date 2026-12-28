import KSVacuum.EllipticRates

/-!
# The odd-mass sum for data vanishing within the observed radius
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}

def tailCost (B : ℝ) := 128 * length B * B + 8192 * (length B)^2 * B

theorem tailCost_pos (p : 0 < B) : 0 < tailCost B := by
  have := length_pos p
  unfold tailCost
  positivity

theorem pole_estimate (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (s : scale c ≤ B)
    (hR : 0 ≤ R) (hp : 0 ≤ H) (b : Growth v k α H z) (d : Away v k z R)
    (i : Fin 3) (n : ℕ) :
    let g := ‖((1/c:ℝ):ℂ) * difference k i N (massiveInv k N (pole c n) v) z‖
    ((n:ℝ)+1)*g ≤ tailCost B * H ∧ R*((n:ℝ)+1)^2*g ≤ tailCost B * H := by
  let a := pole c n
  let t := ‖difference k i N (massiveInv k N a v) z‖
  have hB := r.positive
  have lp := length_pos hB
  have la := (scale_c hc).trans s
  have pa : Admissible B a := pole_admissible hc la n
  have u : (n:ℝ) + 1 ≤ length B*a := pole_lower hc la n
  have q : 1/c ≤ B := by rw [one_div]; exact (inv_le_scale hc).trans s
  have p := r.pos
  obtain ⟨w,y⟩ : a*t ≤ 128*H ∧ R*a^2*t ≤ 8192*H :=
    difference_away hk pa.1 (by linarith [r.small]) (by linarith [r.mass pa]) hR hp b d i
  have tz : 0 ≤ t := norm_nonneg _
  have m : 1/c*t ≤ B*t := mul_le_mul_of_nonneg_right q tz
  dsimp only
  rw [norm_mul,Complex.norm_real,norm_of_nonneg (by positivity : 0 ≤ 1/c)]
  change ((n:ℝ)+1)*(1/c*t) ≤ _ ∧ R*((n:ℝ)+1)^2*(1/c*t) ≤ _
  unfold tailCost
  constructor
  · apply le_trans (mul_le_mul u m (by positivity) (by have := pa.1; positivity))
    linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ length B*B by positivity),
      show 0 ≤ length B^2*B*H by positivity]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) u 2) hR) m (by positivity) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left y (show 0 ≤ length B^2*B by positivity),
    show 0 ≤ length B*B*H by positivity]

/-- Radius R is in output units. There is no logarithm of the fine spacing. -/
theorem green_far (r : Rate B α) (hk : 0 < k) (hc : 0 < c) (s : scale c ≤ B)
    (hR : 0 < R) (l : R ≤ 1) (hp : 0 ≤ H) (b : Growth v k α H z) (d : Away v k z R)
    (i : Fin 3) :
    ‖difference k i N (traceGreen k N c v) z‖ ≤ 5 * (tailCost B * H) * loss R :=
  logarithmic hR l (mul_nonneg (tailCost_pos r.positive).le hp)
    (fun n => (pole_estimate r hk hc s hR.le hp b d i n).1)
    (fun n => (pole_estimate r hk hc s hR.le hp b d i n).2) (green_point hc k i v z)

end KSVacuum.Uneven.Slab.Elliptic
