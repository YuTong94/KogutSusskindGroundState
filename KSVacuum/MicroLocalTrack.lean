import KSVacuum.MicroLocalPicard

/-!
# The scaled characteristic remains inside any prescribed larger domain for small time
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}

theorem Box.sharp (b : Box r k x) (h : Level k) (s : Small r) :
    ‖motion r x‖ ≤ k*r/4 + ratio r*r := by
  have v := b.admissible h s
  have d := (motion_bound s v).le
  have t := s.pos
  have j : ‖x.1‖+r ≤ outer := by linarith only [v.1,s.unit]
  have w : ‖force x.2.2 (position x.1 (motion r x)) (motion r x)‖ ≤
      forcePrice outer * r^2 := by
    apply path_bound (by have := forcePrice_nonneg; positivity)
    intro e
    exact (force_pair x.2.2 v.2.2.le t j d d e).left
  have g : iteration x (motion r x) = motion r x := (iteration_inside s v).spec.2
  calc
    ‖motion r x‖ = ‖iteration x (motion r x)‖ := congrArg norm g.symm
    _ ≤ _ := by
      unfold iteration update
      refine (velocity_norm x.1 x.2.1 _).trans ?_
      unfold ratio
      linarith only [b.gap,w]

theorem Box.track_mem (b : Box r k x) (h : Level k) (s : Small r) (w : k < l)
    (z : ratio r ≤ (l-k)/4) (t : I) : Box r l (track r x t) := by
  rw [track_apply]
  constructor
  · exact (b.mono s w.le).left
  · refine (position_close x.1 (motion r x) t).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) t.2.2).trans ((b.sharp h s).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right z s.pos.le]
  change ‖((t:ℝ):ℂ)^2 • x.2.2‖ ≤ _
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ t.2.1 t.2.2)).trans
    (b.mono s w.le).face

end KSVacuum.Physical.MicroEuler.Locality
