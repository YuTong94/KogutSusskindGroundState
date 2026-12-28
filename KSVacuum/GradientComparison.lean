import KSVacuum.WellPotential
import KSVacuum.IMS

/-!
# Kinetic and potential comparisons on the same chart

After conjugating by the square root of the density and dilating, the
derivative changes by a term proportional to the wave amplitude. The
metric bound is imposed before adding the potential.
-/

noncomputable section
open Real
namespace KSVacuum.Well

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {s C d r K : ℝ} {U A : Links}
  {E : Type*} [NormedAddCommGroup E] {g h : E}

theorem gradient_error (hd : 0 ≤ d) (hd' : d ≤ 1) (hr : 0 ≤ r)
    (hh : ‖h-g‖ ≤ d*r) (hk : |K - ‖h‖^2| ≤ d*‖h‖^2) :
    |K - ‖g‖^2| ≤ 4*d*(‖g‖^2+r^2) := by
  have hn := (abs_norm_sub_norm_le h g).trans hh
  have hu : ‖h‖ ≤ ‖g‖ + r := by
    linarith [(abs_le.mp hn).2,mul_le_of_le_one_left hr hd']
  have ht : ‖h‖^2 ≤ 2*(‖g‖^2+r^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg (‖g‖-r)]
  have hm' : r*(‖h‖ + ‖g‖) ≤ 2*(‖g‖^2+r^2) := by
    nlinarith [mul_le_mul_of_nonneg_left hu hr,sq_nonneg (‖g‖-r)]
  have he : |‖h‖^2 - ‖g‖^2| ≤ 2*d*(‖g‖^2+r^2) := by
    rw [show ‖h‖^2 - ‖g‖^2 = (‖h‖-‖g‖)*(‖h‖+‖g‖) by ring,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_right hn (show 0 ≤ ‖h‖ + ‖g‖ by positivity)).trans
      (by linarith [mul_le_mul_of_nonneg_left hm' hd])
  exact (abs_sub_le K (‖h‖^2) (‖g‖^2)).trans (by
    linarith [mul_le_mul_of_nonneg_left ht hd])

structure Interior (hm : 1 < m) (hn : 0 < N) (s d : ℝ) (E : Type*)
    [NormedAddCommGroup E] where
  A : Links
  U : Links
  coordinate : Coordinate hn U A
  unitary : Unitary U
  radius : sqrt (Hodge.totalMass N A) ≤ 2*s
  r : ℝ
  pos : 0 ≤ r
  g : E
  h : E
  K : ℝ
  density : ‖h-g‖ ≤ d*r
  metric : |K - ‖h‖^2| ≤ d*‖h‖^2

namespace Interior
variable (u : Interior hm hn s d E)

def physical := u.K/2 + P hm N s u.U * u.r^2

def gaussian := ‖u.g‖^2/2 + G hm N s u.A * u.r^2

theorem nonneg : 0 ≤ u.gaussian := by
  have := G_nonneg hm N s u.A
  unfold gaussian
  positivity

theorem error (hm' : 36 ≤ m) (hs : 0 < s) (hC : 30000 ≤ C)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hd₀ : delta C N s ≤ d) :
    |u.physical-u.gaussian| ≤ 4*d*(u.gaussian+u.r^2) := by
  have hk := gradient_error hd hd' u.pos u.density u.metric
  have hV := G_nonneg hm N s u.A
  have hp := (inside hm hm' hs hC u.coordinate u.unitary u.radius).trans
    (mul_le_mul_of_nonneg_right hd₀ hV)
  have hv := mul_le_mul_of_nonneg_right hp (sq_nonneg u.r)
  rw [physical,gaussian,add_sub_add_comm,← sub_div,← sub_mul]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_of_nonneg (sq_nonneg u.r)]
  linarith only [hk,hv,show 0 ≤ d*u.r^2 by positivity,
    show 0 ≤ d*G hm N s u.A*u.r^2 by positivity]

end Interior
end KSVacuum.Well
