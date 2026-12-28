import KSVacuum.SplitStep

/-!
# Telescoping contractions on a finite uniform mesh

An allowance for gate synthesis is charged once per complete step.
All norms refer to the operator on the input spin space.
-/

noncomputable section
namespace KSVacuum.Simulation
open Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n i : ℕ} {T M L ξ η : ℝ} {U H : ℝ → E →L[ℂ] E}

def clock (n i : ℕ) := (i:ℝ) / n

theorem clock_mem (hn : 0 < n) (hi : i ≤ n) : clock n i ∈ interval := by
  rw [clock]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

theorem clock_next (n i : ℕ) : clock n (i+1) - clock n i = 1 / (n:ℝ) := by
  simp [clock,← sub_div]

def chain (F : ℕ → E →L[ℂ] E) : ℕ → E →L[ℂ] E
  | 0 => 1
  | n+1 => F n * chain F n

theorem telescope {F V : ℕ → E →L[ℂ] E} {e : ℝ}
    (hi : V 0 = 1) (c : ∀ i < n, ‖F i‖ ≤ 1)
    (k : ∀ i < n, ‖F i * V i - V (i+1)‖ ≤ e) :
    ‖chain F n - V n‖ ≤ n*e := by
  suffices h : ∀ i ≤ n, ‖chain F i - V i‖ ≤ i*e from h _ le_rfl
  intro i h
  induction i with
  | zero => simp [chain,hi]
  | succ i ih =>
    rw [chain,Nat.cast_succ,add_mul,one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F i * V i) _).trans
    rw [← mul_sub]
    exact add_le_add ((prod_bound (c i h) (ih (by omega))).trans_eq (one_mul _)) (k i h)

def error (T M L ξ η : ℝ) (n : ℕ) :=
  T*ξ + (2*T^2*M^2 + T*L)/n + n*η

structure Gate (H : ℝ → E →L[ℂ] E) (F : ℕ → E →L[ℂ] E)
    (T M ξ η : ℝ) (n : ℕ) : Prop where
  contract : ∀ i < n, ‖F i‖ ≤ 1
  approx : ∀ i < n, ‖F i - linear (T/n) (H (clock n i))‖ ≤
    (T/n*M)^2 + T/n*ξ + η

variable [CompleteSpace E] {F : ℕ → E →L[ℂ] E}

theorem local_error (hn : 0 < n) (hT : 0 ≤ T) (u : UnitaryPath H T U)
    (b : Bounds H M L) (a : Gate H F T M ξ η n) (hi : i < n) :
    ‖F i * U (clock n i) - U (clock n (i+1))‖ ≤
      ((T/n*M)^2 + T/n*ξ + η) + (T*L + (T*M)^2)*(1/(n:ℝ))^2 := by
  have h₁ := clock_mem hn hi.le
  have h₂ := clock_mem hn hi
  have k : clock n i ≤ clock n (i+1) :=
    sub_nonneg.mp (by rw [clock_next]; positivity)
  have h := path_error u b hT h₁ h₂ k
  rw [clock_next,mul_one_div,norm_sub_rev] at h
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (linear (T/n) (H (clock n i)) * U (clock n i)) _).trans
  rw [← sub_mul]
  exact add_le_add ((prod_bound (a.approx i hi) (u.norm h₁)).trans_eq (mul_one _)) h

theorem ramp_error (hn : 0 < n) (hT : 0 ≤ T) (u : UnitaryPath H T U)
    (b : Bounds H M L) (a : Gate H F T M ξ η n) :
    ‖chain F n - U 1‖ ≤ error T M L ξ η n := by
  have k : U (clock n 0) = 1 := by simpa [clock] using u.initial
  have p := telescope (V := fun i => U (clock n i)) k a.contract
    (fun i hi => local_error hn hT u b a hi)
  rw [show clock n n = 1 from div_self (by positivity : (n:ℝ) ≠ 0)] at p
  exact p.trans_eq (by unfold error; field_simp; ring)

end KSVacuum.Simulation
