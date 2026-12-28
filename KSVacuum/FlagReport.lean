import KSVacuum.RecordAverage

/-!
# Independent retries and a possibly incorrect threshold

A report stores the success probability and the joint probability of
success with a chosen measurement outcome. Only the final ratio uses
conditional probabilities. The two attempts share the sampled median.
-/

noncomputable section
namespace KSVacuum.Measurement

structure Report where
  pass : ℝ
  joint : ℝ
  nonneg : 0 ≤ joint
  valid : joint ≤ pass
  upper : pass ≤ 1

namespace Report
variable {α : Type*} [Fintype α] (r : Report) {b x ε : ℝ}

theorem pass_nonneg : 0 ≤ r.pass := r.nonneg.trans r.valid

def retry : Report where
  pass := r.pass + (1-r.pass)*r.pass
  joint := r.joint + (1-r.pass)*r.joint
  nonneg := add_nonneg r.nonneg (mul_nonneg (sub_nonneg.mpr r.upper) r.nonneg)
  valid := add_le_add r.valid (mul_le_mul_of_nonneg_left r.valid (sub_nonneg.mpr r.upper))
  upper := by nlinarith [sq_nonneg (1-r.pass)]

theorem retry_lower (h : 1/2 ≤ r.pass) : 3/4 ≤ r.retry.pass := by
  change _ ≤ r.pass + (1-r.pass)*r.pass
  nlinarith [r.upper]

theorem retry_error (h : |r.joint-x*r.pass| ≤ b) : |r.retry.joint-x*r.retry.pass| ≤ 2*b := by
  change |r.joint+(1-r.pass)*r.joint-x*(r.pass+(1-r.pass)*r.pass)| ≤ _
  rw [show r.joint+(1-r.pass)*r.joint-x*(r.pass+(1-r.pass)*r.pass) =
    (2-r.pass)*(r.joint-x*r.pass) by ring,abs_mul,abs_of_nonneg (by linarith [r.upper] : 0 ≤ 2-r.pass)]
  exact mul_le_mul (sub_le_self _ r.pass_nonneg) h (abs_nonneg _) (by norm_num)

def average (p : Law α) (f : α → Report) : Report where
  pass := p.mean (fun a => (f a).pass)
  joint := p.mean (fun a => (f a).joint)
  nonneg := p.le_mean (fun i => (f i).nonneg)
  valid := p.mean_mono (fun i => (f i).valid)
  upper := p.mean_le (fun i => (f i).upper)

theorem trivial_error (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |r.joint-x*r.pass| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [r.nonneg,r.valid,r.upper,mul_nonneg hx r.pass_nonneg,
    mul_le_of_le_one_left r.pass_nonneg hx']

def conditional := r.joint / r.pass

theorem final_report (p : Law α) {P : α → Prop} (f : α → Report)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hp : 1-ε/100 ≤ p.prob P)
    (h : ∀ i, P i → 1/2 ≤ (f i).pass ∧ |(f i).joint-x*(f i).pass| ≤ 4*(ε/50)) :
    let out := average p (fun i => (f i).retry)
    2/3 ≤ out.pass ∧ |out.conditional - x| ≤ ε/4 := by
  let out := average p (fun i => (f i).retry)
  have q : (1-ε/100)*(3/4) ≤ out.pass :=
    p.high_mean hp (by norm_num) (fun i => (f i).retry.pass_nonneg)
      (fun i hi => (f i).retry_lower (h i hi).1)
  have a : 7/10 ≤ out.pass := by linarith
  have b : |out.joint-x*out.pass| ≤ 2*(4*(ε/50))+ε/100 := by
    change |p.mean _ - x * p.mean _| ≤ _
    rw [← Law.scale]
    exact p.errors hp (by positivity) (fun i => (f i).retry.trivial_error hx hx')
      (fun i hi => (f i).retry_error (h i hi).2)
  have u : 0 < out.pass := by linarith
  change 2/3 ≤ out.pass ∧ |out.joint/out.pass-x| ≤ _
  rw [div_sub' u.ne',mul_comm out.pass x,abs_div,abs_of_pos u,div_le_iff₀ u]
  exact ⟨by linarith,by nlinarith [mul_le_mul_of_nonneg_left a he]⟩

end Report
end KSVacuum.Measurement
