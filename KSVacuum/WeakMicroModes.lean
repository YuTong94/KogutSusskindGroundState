import KSVacuum.WeakMicroArc
import KSVacuum.WeakMicroForce

/-!
# The integrated energy in normal coordinates equals the exact Mehler action
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Axis LinearMap

variable {N M : ℕ} (hn : 0 < N) (r : Plan N M) {δ x c : ℝ}
  (a b : Mesh.Vector N)

def path (δ t : ℝ) : Mesh.Vector N := fun i => arc (Mesh.length hn r δ i) (a i) (b i) t

def velocity (δ t : ℝ) : Mesh.Vector N := fun i => speed (Mesh.length hn r δ i) (a i) (b i) t

def modes (δ : ℝ) (y : Mesh.Vector N) : Mesh.Vector N :=
  fun i => (Mesh.length hn r δ i)^2 * y i

def modeSum (δ t : ℝ) :=
  ∑ i, powerMode (Mesh.length hn r δ i) (a i) (b i) t

theorem path_zero : path hn r a b δ 0 = a := funext fun _ => arc_zero ..

theorem path_one : path hn r a b δ 1 = b := funext fun _ => arc_one ..

theorem path_rate (t : ℝ) :
    HasDerivAt (path hn r a b δ) (velocity hn r a b δ t) t :=
  hasDerivAt_pi.mpr fun _ => arc_rate ..

theorem velocity_rate (t : ℝ) :
    HasDerivAt (velocity hn r a b δ) (modes hn r δ (path hn r a b δ t)) t :=
  hasDerivAt_pi.mpr fun _ => speed_rate ..

theorem modeSum_cont : Continuous (modeSum hn r a b δ) :=
  continuous_finsetSum _ fun _ _ => powerMode_cont ..

theorem single_mode (hd : 0 < δ) (i : Index N) :
    (∫ t in (0:ℝ)..1, powerMode (Mesh.length hn r δ i) (a i) (b i) t) =
      2*δ * ((cosh (Mesh.length hn r δ i)*(a i/Mesh.radius hn r δ i)^2 +
        cosh (Mesh.length hn r δ i)*(b i/Mesh.radius hn r δ i)^2)/2 -
        (a i/Mesh.radius hn r δ i)*(b i/Mesh.radius hn r δ i)) := by
  have e : 0 < Mesh.ratio (Mesh.length hn r δ i) :=
    zero_lt_one.trans_le (Mesh.ratio_ge (Mesh.length_ge hn r hd i))
  rw [powerMode_integral,div_pow,div_pow,div_mul_div_comm,← sq,Mesh.radius_sq hn r hd]
  field_simp

theorem modeSum_integral (hd : 0 < δ) :
    (∫ t in (0:ℝ)..1, modeSum hn r a b δ t) = 2*δ * Mesh.action hn r δ 0 a b := by
  unfold modeSum
  rw [intervalIntegral.integral_finsetSum (f := fun i => powerMode (Mesh.length hn r δ i)
    (a i) (b i)) (fun _ _ =>
    (powerMode_cont ..).intervalIntegrable _ _)]
  simp only [single_mode hn r a b hd,← mul_sum,sum_sub_distrib,← sum_div,sum_add_distrib,
    Mesh.action,Mesh.term,Mesh.mixed,zero_mul,add_zero]

end KSVacuum.Weak.Gaussian.Micro
