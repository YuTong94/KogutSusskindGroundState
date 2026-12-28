import KSVacuum.EllipticProducts

/-!
# Absolute row sums from a single phase-matched test function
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

def basis (z : Site N) : Nodes N := EuclideanSpace.single z 1

def entry (A : Nodes N →ₗ[ℂ] Nodes N) (z x : Site N) := A (basis x) z

def Rows (k : ℕ) (α C : ℝ) (A : Nodes N →ₗ[ℂ] Nodes N) :=
  ∀ z, ∑ x, exp (profile k α z x) * ‖entry A z x‖ ≤ C

theorem basis_inner (z : Site N) (v : Nodes N) :
    ⟪basis z,v⟫_ℂ = v z := by
  rw [basis,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem coe_sum {I : Type} (S : Finset I) (v : I → Nodes N) (z : Site N) :
    (∑ i ∈ S, v i) z = ∑ i ∈ S, v i z := by
  simp_rw [← basis_inner,inner_sum]

theorem expansion (v : Nodes N) : ∑ x, v x • basis x = v := by
  ext i
  rw [coe_sum,sum_eq_single i]
  · simp [basis,EuclideanSpace.single]
  · intro j _ h
    simp [basis,EuclideanSpace.single,h.symm]
  · simp

theorem action (A : Nodes N →ₗ[ℂ] Nodes N) (z : Site N) (v : Nodes N) :
    A v z = ∑ x, entry A z x * v x := by
  conv_lhs => rw [← expansion v,map_sum,coe_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,PiLp.smul_apply,smul_eq_mul,mul_comm]
  rfl

def aligning (x : ℂ) := conj x / (‖x‖:ℂ)

theorem aligning_norm (x : ℂ) : ‖aligning x‖ ≤ 1 := by
  rw [aligning,norm_div,Complex.norm_conj,Complex.norm_real,norm_norm]
  by_cases h : x = 0
  · simp [h]
  exact (div_self (norm_ne_zero_iff.mpr h)).le

theorem aligning_mul (x : ℂ) : x * aligning x = (‖x‖:ℂ) := by
  by_cases h : x = 0
  · simp [h]
  rw [aligning,← mul_div_assoc,Complex.mul_conj,← Complex.norm_mul_self_eq_normSq,
    Complex.ofReal_mul,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

theorem rows_of_test (h : ∀ (z : Site N) (v : Nodes N), Growth v k α 1 z → ‖A v z‖ ≤ C) :
    Rows k α C A := by
  intro z
  let v : Nodes N := WithLp.toLp 2 fun x =>
    (exp (profile k α z x):ℂ) * aligning (entry A z x)
  have g : Growth v k α 1 z := by
    intro x
    change ‖(exp _:ℂ)*aligning (entry A z x)‖ ≤ _
    rw [norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le,one_mul]
    exact mul_le_of_le_one_right (exp_pos _).le (aligning_norm _)
  have d := h z v g
  have e : A v z = ((∑ x, exp (profile k α z x) * ‖entry A z x‖:ℝ):ℂ) := by
    rw [action,Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    change entry A z x * ((exp (profile k α z x):ℂ) * aligning (entry A z x)) = _
    rw [mul_left_comm,aligning_mul,Complex.ofReal_mul]
  rw [e,Complex.norm_real,Real.norm_eq_abs] at d
  exact (le_abs_self _).trans d

theorem Rows.test (h : Rows k α C A) (hp : 0 ≤ H) (g : Growth v k α H z) :
    ‖A v z‖ ≤ C * H := by
  rw [action]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h z) hp)
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (g x) (norm_nonneg _)).trans_eq (by ring)

theorem Rows.comp (p : 0 ≤ α) (h : Rows k α C A) (u : Rows k α L D) (hp : 0 ≤ L) :
    Rows k α (C*L) (A.comp D) := by
  refine rows_of_test (fun z v g => h.test hp ?_)
  intro x
  have r := u.test (show (0:ℝ) ≤ 1*exp (profile k α z x) by positivity) (g.move zero_le_one p x)
  rwa [one_mul] at r

end KSVacuum.Uneven.Slab.Elliptic
