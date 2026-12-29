import KSVacuum.MicroEulerPairing

/-!
# Continuous polynomial form of the rescaled action
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

def kinetic (w : RealPath N M) : C(I,ℝ) :=
  ∑ e, squareTrack (coordinate e w)

def potential (p : RealPath N M) : C(I,ℝ) :=
  2 • ∑ x, squareTrack (squarePath x p)

theorem kinetic_apply (w : RealPath N M) (t : I) : kinetic w t = mass (w t) := by
  simp only [kinetic,_root_.sum_apply,squareTrack_apply]
  rfl

theorem potential_apply (p : RealPath N M) (t : I) :
    potential p t = ambientPotential (p t) := by
  rw [potential,two_smul,_root_.add_apply,ambientPotential,two_mul]
  simp only [_root_.sum_apply,squarePath_apply]

theorem kinetic_smooth : ContDiff ℝ ω (@kinetic N M _ _) := by
  unfold kinetic
  exact ContDiff.sum fun e _ =>
    squareTrack_smooth.comp (coordinate (N := N) (M := M) e).contDiff

theorem potential_smooth : ContDiff ℝ ω (@potential N M _ _) := by
  unfold potential
  rw [show (fun p : RealPath N M => 2 • ∑ x, squareTrack (squarePath x p)) =
      fun p => (∑ x, squareTrack (squarePath x p)) + ∑ x, squareTrack (squarePath x p)
    from funext fun _ => two_smul ..]
  have c : ContDiff ℝ ω (fun p : RealPath N M => ∑ x, squareTrack (squarePath x p)) :=
    ContDiff.sum fun x _ => squareTrack_smooth.comp (squarePath_smooth x)
  exact c.add c

theorem action_total (m : ℝ) (p w : RealPath N M) :
    action m p (extend w) = 2 * total (kinetic w) + m * total (potential p) := by
  let g : C(I,ℝ) := (2:ℝ) • kinetic w + m • potential p
  have d : action m p (extend w) = total g := by
    rw [action,total_apply]
    have c (t : ℝ) : lagrangian m (extend p t) (extend w t) = extend g t := by
      unfold extend g
      rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
        kinetic_apply,potential_apply,smul_eq_mul,smul_eq_mul]
      rfl
    simp only [c]
  rw [d]
  simp only [g,map_add,map_smul,smul_eq_mul]

theorem action_affine (m n : ℝ) (p w : RealPath N M) :
    action m p (extend w) - action n p (extend w) = (m-n)*total (potential p) := by
  rw [action_total,action_total]
  ring

end KSVacuum.Physical.MicroEuler
