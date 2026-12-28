import KSVacuum.ChosenFilter

/-!
# A rational clock scale independent of the spectrum
-/

noncomputable section
namespace KSVacuum.Physical.Poly
open Measurement Simulation
attribute [local instance] Physical.complete
set_option maxRecDepth 8000

variable {N m n S p : ℕ} {hn : 0 < N} {hm : 1 < m} {x g ε : ℝ}

structure Enclosure (x : ℝ) where
  lo : ℚ
  hi : ℚ
  pos : 0 < (lo : ℝ)
  lower : (lo : ℝ) < x
  upper : x < (hi : ℝ)

theorem enclosure (hx : 0 < x) : Nonempty (Enclosure x) := by
  obtain ⟨l,hl,r⟩ := exists_rat_btwn hx
  obtain ⟨u,hu,_⟩ := exists_rat_btwn (show x < x+1 by linarith)
  exact ⟨l,u,hl,r,hu⟩

def Enclosure.bound (e : Enclosure x) (N n : ℕ) : ℚ :=
  1 + e.hi * N^2 * (n:ℚ) * (n+2)/4 + 8*(N:ℚ)^4/e.lo

theorem Enclosure.upper_bound (e : Enclosure x) (N n : ℕ) :
    bandwidth N n x ≤ (e.bound N n:ℝ) := by
  have hx := e.pos.trans e.lower
  unfold bandwidth ceiling Test.weight Enclosure.bound
  push_cast
  refine add_le_add (add_le_add le_rfl ?_) (div_le_div_of_nonneg_left (by positivity)
    e.pos e.lower.le)
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right e.upper.le (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  exact le_of_eq (by ring)

def Endpoint.enlarged (f : Endpoint hn hm x g ε n) (e : Enclosure x) :
    Spectrum (Fin (Module.finrank ℂ (band hn .full n))) (compressed (embed hn .full n) hm x 0)
      (Variational.first (energy (embed hn .full n) hm x 0)) (g/2) (e.bound N n) :=
  { f.spectrum with bounds := fun i =>
    ⟨(f.spectrum.bounds i).1,(f.spectrum.bounds i).2.trans (e.upper_bound N n)⟩ }

def blank (hn : 0 < N) (n : ℕ) : band hn .full n :=
  ⟨one N,of_cut (Test.one_mem N n),smooth_of_mem hn (of_cut (Test.one_mem N n))⟩

theorem blank_unit (hn : 0 < N) (n : ℕ) : ‖blank hn n‖ = 1 := one_unit N

end KSVacuum.Physical.Poly
