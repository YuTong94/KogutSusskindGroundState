import KSVacuum.WeakMaxwellPeriodicUpper
import KSVacuum.WeakMaxwellContinuity
import KSVacuum.WeakMaxwellDensity

/-!
# Closed matching and bounded attaining lifts on an arbitrary twisted time circle
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}
variable {r : ℕ} {u v : Uneven.AxisMap r} {E : Responses u v c} {C : ℝ}
variable {P : Mesh k N M T n m l}
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
open Linearized
variable (s : PeriodicStep P D E C)
attribute [local irreducible] Twisted.read total bill
include s

theorem PeriodicStep.lower_twist (Ω : GroupQ) (A : Edge N M T → ℍ)
    (sk : Linearized.Skew A) : total E Ω (read P Ω A) ≤ k * total D Ω A := by
  obtain ⟨_,_,_,a,h⟩ := s.child.1
  obtain ⟨_,_,_,b,p⟩ := s.parent.1
  refine twist_dense (P := fun g => total E g (read P g A) ≤ k * total D g A) ?_
    (fun g q _ hq => s.closed_lower (Ω := g) (q := q) hq A sk) Ω
  have i : Continuous (fun g : GroupQ => (g,A)) := continuous_id'.prodMk continuous_const
  have u : Continuous (fun g : GroupQ => total D g A) :=
    (total_cont (N := N) (M := M) (T := T) a h).comp i
  have v : Continuous (fun g : GroupQ => (g,read P g A)) :=
    continuous_id'.prodMk ((read_cont P).comp i)
  have w : Continuous (fun g : GroupQ => total E g (read P g A)) :=
    (total_cont (N := n) (M := m) (T := l) b p).comp v
  exact isClosed_le w ((continuous_const (y := (k:ℝ))).mul u)

theorem PeriodicStep.closed (Y : Edge n m l → ℍ) :
    IsClosed {t : GroupQ × (Edge N M T → ℍ) | Attained P D E C t.1 Y t.2} := by
  obtain ⟨_,_,_,a,h⟩ := s.child.1
  obtain ⟨_,_,_,b,p⟩ := s.parent.1
  simp only [Attained,Linearized.Skew,Mesh.gather,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun e =>
    isClosed_eq (Quaternion.continuous_re.comp ((continuous_apply e).comp continuous_snd))
      continuous_const) ?_
  refine IsClosed.inter (isClosed_eq (read_cont P) continuous_const)
    (IsClosed.inter (isClosed_le continuous_snd.norm continuous_const) ?_)
  exact isClosed_iInter fun x => isClosed_eq
    (continuous_const.mul (continuous_finsetSum _ fun i _ => bill_cont (N := N) (M := M) (T := T) a h i))
    ((bill_cont (N := n) (M := m) (T := l) b p x).comp (continuous_fst.prodMk continuous_const))

theorem PeriodicStep.attained (Ω : GroupQ) (Y : Edge n m l → ℍ) (sk : Linearized.Skew Y) :
    ∃ A, Attained P D E C Ω Y A := by
  let S := {t : GroupQ × (Edge N M T → ℍ) | Attained P D E C t.1 Y t.2}
  have c : IsCompact S := (isCompact_univ.prod
    (isCompact_closedBall (0 : Edge N M T → ℍ) (C*‖Y‖))).of_isClosed_subset (s.closed Y)
      (fun t e => ⟨Set.mem_univ _,mem_closedBall_zero_iff.mpr e.2.2.1⟩)
  have e : Ω ∈ Prod.fst '' S := by
    refine twist_dense (P := fun g => g ∈ Prod.fst '' S)
      (c.image continuous_fst).isClosed ?_ Ω
    intro g q i h
    obtain ⟨A,a⟩ := s.closed_attained h Y sk
    exact ⟨(g,A),a,rfl⟩
  obtain ⟨⟨g,A⟩,a,rfl⟩ := e
  exact ⟨A,a⟩

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
