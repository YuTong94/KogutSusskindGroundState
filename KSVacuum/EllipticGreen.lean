import KSVacuum.EllipticHarmonic

/-!
# The odd resolvent sum and its global square-norm bound after one derivative
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}

def traceGreen (k N : ℕ) [NeZero N] (c : ℝ) := radial k N (green c)

theorem green_pair (hc : 0 < c) (k : ℕ) (x v : Nodes N) :
    HasSum (fun n => ((1/c:ℝ):ℂ) * ⟪x,massiveInv k N (pole c n) v⟫_ℂ)
      ⟪x,traceGreen k N c v⟫_ℂ := by
  have z (i j : ZMod N) := (Complex.hasSum_ofReal.mpr
    (green_series hc (fineWave_nonneg k i j))).mul_right (conj (freq N x i j)*freq N v i j)
  have u := hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun j _ => z i j
  have r := u.div_const ((N:ℂ)^2)
  have hn : (N:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne N)
  convert r using 1
  · funext n
    rw [eq_div_iff hn,mul_comm _ ((N:ℂ)^2),mul_left_comm ((N:ℂ)^2),freq_pair]
    simp only [mul_sum,massiveInv,radial_freq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [eq_div_iff hn,mul_comm _ ((N:ℂ)^2),freq_pair]
  simp only [traceGreen,radial_freq]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem green_point (hc : 0 < c) (k : ℕ) (i : Fin 3) (v : Nodes N) (z : Site N) :
    HasSum (fun n => ((1/c:ℝ):ℂ) * difference k i N (massiveInv k N (pole c n) v) z)
      (difference k i N (traceGreen k N c v) z) := by
  have r := green_pair hc k (LinearMap.adjoint (difference k i N) (EuclideanSpace.single z 1)) v
  simpa only [LinearMap.adjoint_inner_left,EuclideanSpace.inner_single_left,map_one,one_mul] using r

theorem phase_le (k : ℕ) (x y : ZMod N) (i : Fin 3) :
    ‖symbol k 0 x y i‖ ≤ fineWave k x y := by
  apply le_of_sq_le_sq _ (fineWave_nonneg k x y)
  rw [fineWave_sq]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)
  change ‖(0:ℂ)‖^2 ≤ _
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  positivity

theorem green_global (hc : 0 < c) (k : ℕ) (i : Fin 3) (v : Nodes N) :
    ‖difference k i N (traceGreen k N c v)‖ ≤ ‖v‖ := by
  have h := NeZero.pos N
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 by positivity)
  rw [node_norm,node_norm,← parseval,← parseval]
  change weight (freq N (difference k i N (traceGreen k N c v))) ≤ weight (freq N v)
  unfold weight
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  obtain ⟨p,q⟩ := green_bounds hc (fineWave_nonneg k x y)
  rw [diff_freq,traceGreen,radial_freq,norm_mul,norm_mul,Complex.norm_real,norm_of_nonneg p,
    mul_comm,← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_mul_of_nonneg_right (phase_le k x y i) p).trans (by linarith only [q]))

end KSVacuum.Uneven.Slab.Elliptic
