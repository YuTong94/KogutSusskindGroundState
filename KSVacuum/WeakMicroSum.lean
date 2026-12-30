import KSVacuum.WeakMicroPower

/-!
# Summed slab energy in terms of the transfer action and a based Gaussian
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Physical Physical.MicroEuler PW.Micro Haar.Forest.Rect.TreeChart

variable {N M : ℕ} (hn : 0 < N) (r : Plan N M) {x c : ℝ}
  (a b : Mesh.Vector N) (g : Gauge hn)
variable [NeZero N]

def node (v : Sites N) : SpatialSite N N := (v.1.val,v.2.val)

omit [NeZero N] in
theorem point_node (v : Sites N) : point (node v) = liftSite v := by
  simp [node,point,liftSite,ZMod.val_natCast_of_lt v.1.isLt,ZMod.val_natCast_of_lt v.2.isLt]

def slabPower (x c : ℝ) (t : ℝ) :=
  ∑ v : Sites N, ∑ i, colourPower hn r x c a b g i (node v) t

theorem slab_power (hx : 0 < x) (hc : 0 < c) (t : ℝ) :
    slabPower hn r a b g x c t =
      c⁻¹ * (totalMass N (drift hn g) + x * modeSum hn r a b (c/N) t) := by
  simp only [slabPower,colourPower_sum,point_node,sum_add_distrib,← mul_sum]
  change c⁻¹ * totalMass N (tangent hn r x c a b g t) +
    c * Hodge.mass N (curl (Y hn r x (path hn r a b (c/N) t))) = _
  rw [tangent_mass,← Y_power hn r a b hx (c := c)]
  field_simp
  ring

theorem slab_integral (hx : 0 < x) (hc : 0 < c) :
    (∫ t in (0:ℝ)..1, slabPower hn r a b g x c t) / 2 / (x/N) =
      Mesh.action hn r (c/N) 0 a b + totalMass N (drift hn g) / (2*(c*(x/N))) := by
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have s : Continuous (fun t => x * modeSum hn r a b (c/N) t) :=
    continuous_const.mul (modeSum_cont hn r a b)
  simp_rw [slab_power hn r a b g hx hc]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const
    (s.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    modeSum_integral hn r a b (div_pos hc hn'),sub_zero,one_smul]
  field_simp
  ring

theorem slab_exchange :
    (∑ v : Sites N, ∑ i,
      (∫ t in (0:ℝ)..1, colourPower hn r x c a b g i (node v) t) / 2) =
      (∫ t in (0:ℝ)..1, slabPower hn r a b g x c t) / 2 := by
  unfold slabPower
  rw [intervalIntegral.integral_finsetSum
    (f := fun v t => ∑ i, colourPower hn r x c a b g i (node v) t)
    (fun v _ => (continuous_finsetSum _ fun i _ =>
      colourPower_cont hn r x c a b g i (node v)).intervalIntegrable _ _),sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [intervalIntegral.integral_finsetSum
    (f := fun i => colourPower hn r x c a b g i (node v))
    (fun i _ => (colourPower_cont ..).intervalIntegrable _ _),sum_div]

end KSVacuum.Weak.Gaussian.Micro
