import KSVacuum.EllipticPeriodicCopies

/-!
# The sum of square image weights has a uniform cyclic decay rate
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)

omit [NeZero N] [NeZero T] [NeZero M] in
theorem copy_lift (v : Rect T L L) (y : Site L) (b : y ∈ copies h q) :
    ∃ d, translated (project h q v) d = representative (v.1,v.2+y) := by
  apply (translate_iff T N M _ _).mp
  rw [representative_eq,← project_grid h q,representative_eq,project_copy h q y b]

theorem copy_weight (hk : 0 < k) (a : k ≤ N) (b : k ≤ M) (u : 0 < α)
    (v : Rect T L L) :
    ∑ y ∈ copies h q, exp (-α * cyclic k (v.1,v.2+y)) ≤
      budget α * exp (-(α/2) * cyclic k (project h q v)) := by
  classical
  choose! d e using copy_lift h q v
  have i : Set.InjOn d (copies h q) := by
    intro x hx y hy t
    have r := e x hx
    rw [t,e y hy] at r
    have s := congrArg (Energy.quotient T L L) r
    rw [representative_eq,representative_eq] at s
    exact add_left_cancel (congrArg Prod.snd s.symm)
  rw [mul_comm]
  refine (sum_le_sum (fun y hy => ?_)).trans
    (show ∑ y ∈ copies h q, exp (-(α/2)*cyclic k (project h q v)) * packet α (d y) ≤ _
      from ?_)
  · have t := packet_le u hk a b (project h q v) (d y)
    rw [e y hy] at t
    exact t
  rw [← mul_sum,← sum_image (f := packet α) i]
  exact mul_le_mul_of_nonneg_left ((packet_sum u).summable.sum_le_tsum _
    (fun _ _ => (exp_pos _).le)) (exp_pos _).le

theorem image_weight (hk : 0 < k) (a : k ≤ N) (b : k ≤ M) (u : 0 < α)
    (d : Fin T) (x : Site L) :
    ∑ y ∈ copies h q, exp (-(α * separation k (0,0) (x+y) d)) ≤
      budget α * exp (-(α/2) * cyclic k (clock d,projection h q x)) := by
  have w := copy_weight h q hk a b u (clock d,x)
  change _ ≤ budget α * exp (-(α/2) * cyclic k (project h q (clock d,x)))
  simpa only [cyclic_origin,neg_mul,separation] using w

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
