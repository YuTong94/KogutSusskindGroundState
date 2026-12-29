import KSVacuum.ExponentialDensityCube

/-!
# The midpoint of the Hopf cube has a unique preimage
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

open Set Real
open scoped Haar unitInterval
variable (p : Parameters) (x y : Color)

def r := √(1/2 : ℝ)

theorem r_square : r^2 = 1/2 := sq_sqrt (by norm_num)

theorem r_pos : 0 < r := by unfold r; positivity

def ambient (x : Color) : Q :=
  ⟨√(x 0) * cos (2*π*x 1),√(x 0) * sin (2*π*x 1),
    √(1-x 0) * cos (2*π*x 2),√(1-x 0) * sin (2*π*x 2)⟩

def mid : Parameters := fun _ => ⟨1/2,by constructor <;> norm_num⟩

theorem ambient_sample : ambient (project p) = (sample p : Q) := rfl

@[simp] theorem project_mid : project mid = center := rfl

theorem ambient_center : ambient center = ⟨-r,0,-r,0⟩ := by
  simp only [ambient,center,show 2*π*(1/2) = π by ring,show (1:ℝ)-1/2 = 1/2 by norm_num]
  simp [r]

theorem phase_unique (t : I) (h : cos (2*π*(t:ℝ)) = -1) : (t:ℝ) = 1/2 := by
  obtain ⟨z,e⟩ := Real.cos_eq_neg_one_iff.mp h
  have a : (t:ℝ) = 1/2 + z := by
    apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
    linarith
  have b := t.property
  have q : (-1:ℝ) < z ∧ (z:ℝ) < 1 := by constructor <;> linarith [b.1,b.2]
  have l : (-1:ℤ) < z ∧ z < 1 := by exact_mod_cast q
  simp [a,show z = 0 by omega]

theorem sample_unique (h : sample p = sample mid) : p = mid := by
  have e := congrArg Haar.reprQ h
  change ambient (project p) = ambient center at e
  rw [ambient_center] at e
  have a := congrArg (fun q : Q => q.re) e
  have b := congrArg (fun q : Q => q.imI) e
  have c := congrArg (fun q : Q => q.imJ) e
  simp only [ambient,project] at a b c
  have u : (p 0:ℝ) = 1/2 := by
    rw [← sq_sqrt (p 0).property.1]
    have w := sin_sq_add_cos_sq (2*π*(p 1:ℝ))
    nlinarith only [congrArg (· ^ 2) a,congrArg (· ^ 2) b,r_square,
      congrArg (√(p 0:ℝ)^2 * ·) w]
  rw [u] at a c
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at c
  have v (t : I) (g : r * cos (2*π*(t:ℝ)) = -r) : (t:ℝ) = 1/2 :=
    phase_unique t (mul_left_cancel₀ r_pos.ne' (g.trans (by ring)))
  funext i
  apply Subtype.ext
  fin_cases i
  · exact u
  · exact v _ a
  exact v _ c

end KSVacuum.Atlas.ExponentialDensity
