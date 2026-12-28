import KSVacuum.EllipticQuotients

/-!
# A summable majorant for centered spatial frequencies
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
open KSVacuum.Measurement.Fourier

def tail (x : ℝ) := 1/(1+x^2)

theorem tail_pos (x : ℝ) : 0 < tail x := by unfold tail; positivity

theorem tail_anti {x y : ℝ} (hx : 0 ≤ x) (q : x ≤ y) : tail y ≤ tail x :=
  div_le_div_of_nonneg_left zero_le_one (by positivity)
    (add_le_add le_rfl (pow_le_pow_left₀ hx q _))

theorem tail_step_bound {x : ℝ} (h : 0 < t) (l : t ≤ 1) (p : 0 ≤ x) :
    t*tail x ≤ 4/(1+x) - 4/(1+(x+t)) := by
  have m : (1+x)*(1+(x+t)) ≤ 4*(1+x^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 1+x),
      sq_nonneg (x-1),sq_nonneg x,p]
  unfold tail
  field_simp
  linarith only [mul_le_mul_of_nonneg_left m h.le]

theorem cycle_tail (h : 0 < t) (l : t ≤ 1) (N : ℕ) [NeZero N] :
    t * ∑ j : ZMod N, tail (t*j.val) ≤ 4 := by
  have e : ∑ j : ZMod N, tail (t*j.val) = ∑ j ∈ range N, tail (t*j:ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => tail (t*j:ℝ)) N,
      ← (ZMod.finEquiv N).toEquiv.sum_comp (fun j => tail (t*j.val))]
    cases N with
    | zero => exact False.elim ((NeZero.ne 0) rfl)
    | succ n => rfl
  rw [e,mul_sum]
  let L := fun j : ℕ => 4/(1+t*j)
  have v (j : ℕ) : t*tail (t*j) ≤ L j - L (j+1) := by
    simpa only [L,Nat.cast_add,Nat.cast_one,mul_add,mul_one] using
      tail_step_bound h l (show 0 ≤ t*j by positivity)
  apply (sum_le_sum fun i _ => v i).trans
  rw [sum_range_sub']
  exact (sub_le_self _ (show 0 ≤ L N by unfold L; positivity)).trans_eq (by simp [L])

theorem char_turn (i : ZMod N) : ZMod.stdAddChar i = turn (i.val/(N:ℝ)) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,turn,mul_comm Complex.I]

theorem phase_floor (k : ℕ) (i : ZMod N) :
    (k:ℝ)/N * i.valMinAbs.natAbs ≤ ‖phase k i‖ := by
  have n : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have q : i.valMinAbs.natAbs ≤ i.val := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact min_le_left _ _
  have a : i.valMinAbs.natAbs + i.val ≤ N := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    have := i.val_lt
    omega
  have t : (i.valMinAbs.natAbs:ℝ)/N ≤ |(i.val:ℝ)/N| := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast q) n.le
  have s : |(i.val:ℝ)/N| ≤ 1 - (i.valMinAbs.natAbs:ℝ)/N := by
    rw [abs_of_nonneg (by positivity),le_sub_iff_add_le,← add_div,div_le_one n,add_comm]
    exact_mod_cast a
  rw [phase,norm_mul,Complex.norm_natCast,char_turn]
  apply le_trans _ (mul_le_mul_of_nonneg_left (chord t s (by positivity)) (Nat.cast_nonneg k))
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  linarith only [show 0 ≤ (i.valMinAbs.natAbs:ℝ)/N by positivity]

theorem centered_tail (h : 0 < t) (l : t ≤ 1) (N : ℕ) [NeZero N] :
    t * ∑ j : ZMod N, tail (t*j.valMinAbs.natAbs) ≤ 8 := by
  have v (i : ZMod N) :
      tail (t*i.valMinAbs.natAbs) ≤ tail (t*i.val) + tail (t*(-i).val) := by
    by_cases z : i = 0
    · simp [z,tail]
    have : NeZero i := ⟨z⟩
    rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_neg_of_ne_zero]
    rcases le_total i.val (N-i.val) with a|a
    · rw [min_eq_left a]
      exact le_add_of_nonneg_right (tail_pos _).le
    rw [min_eq_right a]
    exact le_add_of_nonneg_left (tail_pos _).le
  have e : ∑ i : ZMod N, tail (t*(-i).val) = ∑ i : ZMod N, tail (t*i.val) :=
    Equiv.sum_comp (Equiv.neg (ZMod N)) (fun i => tail (t*i.val))
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => v i) h.le).trans
  rw [sum_add_distrib,e,mul_add]
  linarith only [cycle_tail h l N]

theorem phase_sum (hk : 0 < k) (q : k ≤ N) :
    ∑ i : ZMod N, tail ‖phase k i‖ ≤ 8*((N:ℝ)/k) := by
  have h : 0 < (k:ℝ)/N := by have := NeZero.pos N; positivity
  have r : (k:ℝ)/N ≤ 1 := (div_le_one (by have := NeZero.pos N; positivity)).mpr
    (by exact_mod_cast q)
  apply le_of_mul_le_mul_left _ h
  have a := centered_tail h r N
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => tail_anti (by positivity) (phase_floor k i)) h.le)
  have n := NeZero.pos N
  exact a.trans_eq (by field_simp)

theorem wave_sum (hk : 0 < k) (q : k ≤ N) :
    ∑ i : ZMod N, ∑ j : ZMod N, tail (fineWave k i j)^2 ≤ (8*((N:ℝ)/k))^2 := by
  apply le_trans _ (pow_le_pow_left₀
    (sum_nonneg fun _ _ => (tail_pos _).le) (phase_sum hk q) 2)
  rw [sq (∑ _, _)]
  simp only [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [tail,tail,tail,fineWave_sq,div_pow,one_pow,div_mul_div_comm,one_mul]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  nlinarith only [sq_nonneg (‖phase k i‖^2),sq_nonneg (‖phase k j‖^2),
    sq_nonneg ‖phase k i‖,sq_nonneg ‖phase k j‖,
    mul_nonneg (sq_nonneg ‖phase k i‖) (sq_nonneg ‖phase k j‖)]

end KSVacuum.Uneven.Slab.Elliptic
