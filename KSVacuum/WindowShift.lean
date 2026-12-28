import KSVacuum.Hodge
import KSVacuum.RegularBlock

/-!
# Real-space low-frequency counting, translation estimate

The square moving average on the cover is close to the original field
in mean square. Its error depends on the window width and the ordinary
difference energy. No divisibility is required.
-/

noncomputable section
open scoped Quaternion
open Finset
namespace KSVacuum.Oscillator
open Axis Hodge
variable {N d : ℕ} {f : Site → ℍ}

theorem axis_telescope (v : Site) (i : Axis) (n : ℕ) :
    (∑ k ∈ range n, fwd i f (move v i k)) = f (move v i n) - f v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,fwd,move_move,Nat.cast_succ]
    abel

theorem move_energy (hn : 0 < N) (hf : Periodic N f) (i : Axis) (n : ℕ) :
    mass N (fun v => f (move v i n) - f v) ≤ (n:ℝ)^2 * mass N (fwd i f) := by
  have he : Periodic N (fun v => ‖fwd i f v‖^2) := by
    intro v j
    simp only [periodic_fwd hf i v j]
  have e (v : Site) : ‖f (move v i n) - f v‖^2 ≤
      (n:ℝ) * ∑ k ∈ range n, ‖fwd i f (move v i k)‖^2 := by
    rw [← axis_telescope]
    simpa only [card_range] using sq_norm_sum_le (range n) (fun k => fwd i f (move v i k))
  unfold mass
  apply (siteSum_mono e).trans
  rw [siteSum_mul,siteSum_sum]
  simp_rw [he.sum_move hn]
  rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]

theorem split_sq (u v : ℍ) : ‖u+v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

theorem offset_energy (hn : 0 < N) (hf : Periodic N f) (p : Sites d) :
    mass N (fun v => f (v + liftSite p) - f v) ≤
      2*((d:ℝ)-1)^2 * gradientEnergy N f := by
  let g := fun v => f (move v y p.2.val) - f v
  have hg : Periodic N (fun v => ‖g v‖^2) := by
    intro v j
    simp only [g, move_swap v j y, hf _ j]
  have e (v : Site) : ‖f (v + liftSite p) - f v‖^2 ≤
      2*‖g (move v x p.1.val)‖^2 + 2*‖f (move v x p.1.val) - f v‖^2 := by
    have k := split_sq (g (move v x p.1.val)) (f (move v x p.1.val) - f v)
    dsimp only [g] at k ⊢
    rw [sub_add_sub_cancel] at k
    exact k
  have h (i : Axis) (a : Fin d) :
      mass N (fun v => f (move v i a.val) - f v) ≤
      ((d:ℝ)-1)^2 * mass N (fwd i f) := by
    apply (move_energy hn hf i _).trans
    have ha : (a.val:ℝ) ≤ d-1 := by
      have h' : (a.val:ℝ) + 1 ≤ d := by exact_mod_cast a.isLt
      linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) (mass_nonneg _ _)
  unfold mass
  apply (siteSum_mono e).trans
  rw [siteSum_add,siteSum_mul,siteSum_mul,hg.sum_move hn]
  change 2*mass N g + 2*mass N (fun v => f (move v x p.1.val)-f v) ≤ _
  unfold gradientEnergy g
  linarith [h x p.1,h y p.2]

def window (d : ℕ) (f : Site → ℍ) (v : Site) := avg (fun p : Sites d => f (v + liftSite p))

theorem window_error (hn : 0 < N) (hd : 0 < d) (hf : Periodic N f) :
    mass N (fun v => window d f v - f v) ≤ 2*((d:ℝ)-1)^2 * gradientEnergy N f := by
  have : NeZero d := ⟨hd.ne'⟩
  have e (v : Site) : ‖window d f v - f v‖^2 ≤
      avg (fun p : Sites d => ‖f (v + liftSite p) - f v‖^2) := by
    have e := avg_sq_norm (fun p : Sites d => f (v + liftSite p) - f v)
    rwa [avg_sub,avg_const] at e
  unfold mass
  apply (siteSum_mono e).trans
  rw [siteSum_avg]
  exact (avg_mono (fun p : Sites d => offset_energy hn hf p)).trans_eq (avg_const _)

theorem window_lower (hn : 0 < N) (hd : 0 < d) (hf : Periodic N f) :
    mass N f ≤ 2 * mass N (window d f) + 4*((d:ℝ)-1)^2 * gradientEnergy N f := by
  have e (v : Site) : ‖f v‖^2 ≤ 2 * ‖window d f v‖^2 + 2 * ‖window d f v - f v‖^2 := by
    simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, norm_sub_rev] using
      split_sq (window d f v) (f v - window d f v)
  have h := siteSum_mono (N := N) e
  rw [siteSum_add,siteSum_mul,siteSum_mul] at h
  unfold mass at *
  have he := window_error hn hd hf
  unfold mass at he
  linarith

end KSVacuum.Oscillator
