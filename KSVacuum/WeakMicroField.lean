import KSVacuum.WeakMicroModes

/-!
# Free-mode acceleration and energy in the physical angular units
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Axis LinearMap

variable {N M : ℕ} (hn : 0 < N) (r : Plan N M) {δ x c : ℝ}
  (a b : Mesh.Vector N)

theorem expanded_modes : Mesh.expand (basis hn r 0) (modes hn r δ a) =
    δ^2 • stiffnessMap hn r 0 (Mesh.expand (basis hn r 0) a) := by
  rw [Mesh.expand,Mesh.expand,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [modes,Mesh.length,map_smul,eigen hn r le_rfl,mul_pow,smul_smul]
  congr 1
  ring

theorem Y_acceleration :
    Y hn r x (modes hn r (c/N) a) = c^2 • force (Y hn r x a) := by
  have hn' : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have q : (c/N)^2 * (N:ℝ)^2 = c^2 := by rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hn')]
  rw [Y,Y,expanded_modes,smul_comm,map_smul,map_smul,field_stiffness,
    smul_comm (Real.sqrt x),smul_smul,q,map_smul,map_smul]

theorem Y_kinetic (hx : 0 < x) :
    totalMass N (Y hn r x a) = x * ∑ i, a i ^ 2 := by
  rw [Y,field_norm,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt hx.le,
    ← real_inner_self_eq_norm_sq,Mesh.expand_inner]
  simp only [sq]

theorem Y_magnetic (hx : 0 < x) :
    c^2 * Hodge.mass N (curl (Y hn r x a)) =
      x * ∑ i, (Mesh.length hn r (c/N) i)^2 * (a i)^2 := by
  have hn' : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h := diagonal hn r (le_refl (0:ℝ)) (√x • Mesh.expand (basis hn r 0) a)
  simp only [stiffness,zero_mul,add_zero] at h
  rw [Y,show c^2 = (c/N)^2 * (N:ℝ)^2 by field_simp,mul_assoc,h,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have ip := real_inner_smul_left (Mesh.expand (basis hn r 0) a) (basis hn r 0 i) (√x)
  rw [Mesh.expand_coeff] at ip
  rw [Mesh.length,ip,mul_pow (√x),sq_sqrt hx.le]
  ring

theorem Y_power (hx : 0 < x) (t : ℝ) :
    totalMass N (Y hn r x (velocity hn r a b (c/N) t)) +
      c^2 * Hodge.mass N (curl (Y hn r x (path hn r a b (c/N) t))) =
        x * modeSum hn r a b (c/N) t := by
  rw [Y_kinetic hn r _ hx,Y_magnetic hn r _ hx,← mul_add,← sum_add_distrib]
  rfl

end KSVacuum.Weak.Gaussian.Micro
