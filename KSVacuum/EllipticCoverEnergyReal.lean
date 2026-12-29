import KSVacuum.EllipticCoverEnergyFlowSeriesAssignment

/-!
# Real-valued data stay real under the walk, the inverse masses and the boundary operator
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G : Type} [AddCommGroup G] (e : Frame G) (k : ℕ) {c : ℝ}
    {u v : Signal G 2} {X Y : VectorField G 2} (hc : 0 < c)

def RealSignal {G : Type} (u : Signal G 2) : Prop := ∀ z, (u z).im = 0

namespace RealSignal

omit [AddCommGroup G] in
theorem add (a : RealSignal u) (b : RealSignal v) : RealSignal (u+v) :=
  fun z => by simp [a z,b z]

omit [AddCommGroup G] in
theorem sub (a : RealSignal u) (b : RealSignal v) : RealSignal (u-v) :=
  fun z => by simp [a z,b z]

omit [AddCommGroup G] in
theorem neg (a : RealSignal u) : RealSignal (-u) :=
  fun z => by simp [a z]

omit [AddCommGroup G] in
theorem mul {r : ℂ} (a : RealSignal u) (b : r.im = 0) : RealSignal (r • u) :=
  fun z => by simp [Complex.mul_im,a z,b]

theorem shift (a : RealSignal u) (s : G) : RealSignal (move s u) := fun _ => a _

theorem diff (a : RealSignal u) (s : G) : RealSignal (grad k s u) :=
  ((a.shift s).sub a).mul (by simp)

omit [AddCommGroup G] in
theorem series {F : ℕ → Signal G 2} (s : HasSum F u) (b : ∀ n, RealSignal (F n)) :
    RealSignal u := by
  intro z
  have p := (lp.evalCLM ℂ (fun _ : G => ℂ) 2 z).hasSum s
  have w : HasSum (fun n => (F n z).im) (u z).im := Complex.imCLM.hasSum p
  simpa only [fun n => b n z,tsum_zero] using w.tsum_eq.symm

theorem step (a : RealSignal u) (n : ℕ) : RealSignal (hops e n u) := by
  induction n with
  | zero => rwa [hops_zero]
  | succ n w =>
    rw [hops_succ,hop_apply]
    exact (((w.shift _).add (w.shift _)).add ((w.shift _).add (w.shift _))).mul (by simp)

theorem resolved (a : RealSignal u) (p : 0 < c) : RealSignal (invMass e k c u) :=
  series (invMass_sum e k p u) fun n => (a.step e n).mul (by simp)

theorem panel_real (a : RealSignal u) (p : 0 < c) : RealSignal (panel e k c u) := by
  refine series (panel_sum e k p u) fun n => ?_
  have w := ((a.shift (-e.time)).add (a.shift e.time)).resolved e k (Slab.mass_pos p n)
  exact (((a.resolved e k (Slab.mass_pos p n)).mul (by simp)).mul (by simp)).add (w.mul (by simp))

end RealSignal

theorem operator_real (hc : 0 < c) (r : ∀ i, RealSignal (X i)) :
    ∀ i, RealSignal (operator e k c X i) := by
  have p : RealSignal (electricX e k X) :=
    (((r 0).shift _).sub (r 0)).sub ((r 2).diff k _)
  have q : RealSignal (electricY e k X) :=
    (((r 1).shift _).sub (r 1)).sub ((r 2).diff k _)
  have b : RealSignal (magnetic e k X) := ((r 1).diff k _).sub ((r 0).diff k _)
  have t := b.panel_real e k hc
  intro i
  rw [operator,Pi.smul_apply]
  apply RealSignal.mul _ (by simp)
  fin_cases i
  · exact ((p.shift _).sub p).sub (t.diff k _)
  · exact ((q.shift _).sub q).add (t.diff k _)
  exact ((p.diff k _).add (q.diff k _)).neg

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
