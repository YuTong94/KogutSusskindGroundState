import KSVacuum.UnitaryPath
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A second-order estimate for one frozen step, §7.3

Use the actual propagator equation. The velocity bound for H here
is the full operator norm bound, including the kinetic derivative.
-/

noncomputable section
open Set
namespace KSVacuum.Simulation
open Adiabatic

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f : ℝ → B} {C x y : ℝ}

theorem increment_bound (a : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ v, HasDerivWithinAt f v (Icc x y) t ∧ ‖v‖ ≤ C) :
    ‖f y - f x‖ ≤ C*(y-x) := by
  rcases a.eq_or_lt with rfl|lt
  · simp
  have e : DifferentiableOn ℝ f (Icc x y) :=
    fun t ht => (h t ht).choose_spec.1.differentiableWithinAt
  have k : ∀ t ∈ Icc x y, ‖derivWithin f (Icc x y) t‖ ≤ C := by
    intro t ht
    obtain ⟨D,p,l⟩ := h t ht
    rw [p.derivWithin (uniqueDiffOn_Icc lt _ ht)]
    exact l
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr a)] using
    (convex_Icc x y).norm_image_sub_le_of_norm_derivWithin_le e k
      (left_mem_Icc.mpr a) (right_mem_Icc.mpr a)

theorem linear_error (a : x ≤ y) (v : B)
    (h : ∀ t ∈ Icc x y, ∃ w, HasDerivAt f w t ∧ ‖w-v‖ ≤ C*(y-x)) :
    ‖f y - f x - (y-x) • v‖ ≤ C*(y-x)^2 := by
  have k := increment_bound (f := fun s => f s - (s-x) • v) (C := C*(y-x)) a
    (fun t ht => by
      obtain ⟨w,d,l⟩ := h t ht
      have p := d.fun_sub (((hasDerivAt_id' t).sub_const x).smul_const v)
      rw [one_smul] at p
      exact ⟨_,p.hasDerivWithinAt,l⟩)
  rw [sub_self,zero_smul,sub_zero,sub_right_comm,mul_assoc,← sq] at k
  exact k

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H U : ℝ → E →L[ℂ] E} {T M L : ℝ}

structure Bounds (H : ℝ → E →L[ℂ] E) (M L : ℝ) : Prop where
  norm : ∀ t ∈ interval, ‖H t‖ ≤ M
  speed : ∀ t ∈ interval, ∃ D, HasDerivWithinAt H D interval t ∧ ‖D‖ ≤ L

omit [CompleteSpace E] in
theorem Bounds.change (h : Bounds H M L) (a : x ∈ interval) (b : y ∈ interval)
    (k : x ≤ y) : ‖H y-H x‖ ≤ L*(y-x) := by
  have e : Icc x y ⊆ interval := Icc_subset_Icc a.1 b.2
  apply increment_bound k
  intro t ht
  obtain ⟨D,p,q⟩ := h.speed t (e ht)
  exact ⟨D,p.mono e,q⟩

theorem phase_norm (h : 0 ≤ T) : ‖-Adiabatic.phase T‖ = T := by
  rw [norm_neg,Adiabatic.phase,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg h]

theorem path_change (u : UnitaryPath H T U) (h : Bounds H M L) (hT : 0 ≤ T)
    (a : x ∈ interval) (b : y ∈ interval) (k : x ≤ y) :
    ‖U y - U x‖ ≤ (T*M)*(y-x) := by
  apply increment_bound k
  intro t ht
  have p : t ∈ interval := Icc_subset_Icc a.1 b.2 ht
  refine ⟨_,(u.equation t p).hasDerivWithinAt,?_⟩
  rw [norm_smul,phase_norm hT]
  exact mul_le_mul_of_nonneg_left ((prod_bound (h.norm t p) (u.norm p)).trans_eq (mul_one _)) hT

def linear (h : ℝ) (A : E →L[ℂ] E) := 1 + (-Adiabatic.phase h) • A

theorem phase_scale (d T : ℝ) :
    (d:ℂ) * (-Adiabatic.phase T) = -Adiabatic.phase (T*d) := by
  simp only [Adiabatic.phase,Complex.ofReal_mul]
  ring

theorem path_error (u : UnitaryPath H T U) (h : Bounds H M L) (hT : 0 ≤ T)
    (a : x ∈ interval) (b : y ∈ interval) (k : x ≤ y) :
    ‖U y - linear (T*(y-x)) (H x) * U x‖ ≤ (T*L + (T*M)^2)*(y-x)^2 := by
  have e : U y - linear (T*(y-x)) (H x) * U x =
      U y - U x - (y-x) • ((-Adiabatic.phase T) • (H x * U x)) := by
    rw [linear,add_mul,one_mul,smul_mul_assoc,sub_add_eq_sub_sub,← Complex.coe_smul,
      smul_smul,phase_scale]
  rw [e]
  apply linear_error k
  intro t ht
  have p : t ∈ interval := Icc_subset_Icc a.1 b.2 ht
  refine ⟨_,u.equation t p,?_⟩
  rw [← smul_sub,norm_smul,phase_norm hT]
  have eq : H t * U t - H x * U x = (H t-H x)*U t + H x*(U t-U x) := by
    rw [sub_mul,mul_sub,sub_add_sub_cancel]
  have hm := (norm_nonneg _).trans (h.norm x a)
  obtain ⟨D,_,hl⟩ := h.speed x a
  have l := (norm_nonneg _).trans hl
  rw [eq]
  calc
    _ ≤ T * (L*(t-x)*1 + M*((T*M)*(t-x))) := by
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (prod_bound (h.change a p ht.1) (u.norm p))
          (prod_bound (h.norm x a) (path_change u h hT a p ht.1)))) hT
    _ = (T*L + (T*M)^2)*(t-x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) (by positivity)

end KSVacuum.Simulation
